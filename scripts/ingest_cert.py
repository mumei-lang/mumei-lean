"""Generate Lean theorem sources from a mumei ``.proof-cert.json``.

This script is the *ingest* side of the mumei ↔ mumei-lean bridge.
It accepts either:

* a per-module ``ProofCertificate`` JSON
  (``mumei-lang/mumei`` ``mumei-core/src/proof_cert.rs::ProofCertificate``),
* a ``ProofBundle`` JSON
  (``proof_cert.rs::ProofBundle``, distributed as
  ``std-proof-bundle.json`` via SI-5 Phase 3-C),
* or an ``EscalationBundle`` JSON emitted by ``mumei --emit escalation-bundle``.

For every ``AtomCertificate`` whose ``z3_check_result`` is ``"unknown"`` or
whose escalation metadata marks it as a Lean candidate, it emits a Lean
source file under ``--out`` (default ``generated/``)
containing one ``theorem`` per atom of the form::

    theorem <atom_name>_correct
        (x y result : Int) : <requires> → <ensures> := by
      mumei_arith

The generated files are intentionally not committed to the repository
(see ``.gitignore``); ``scripts/bridge.py`` regenerates them on
demand.

Usage::

    python scripts/ingest_cert.py path/to/.proof-cert.json
    python scripts/ingest_cert.py path/to/std-proof-bundle.json --bundle
    python scripts/ingest_cert.py cert.json --out generated --module-prefix Mumei

Returns a non-zero exit code only on hard errors (unreadable input).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, List, Optional

try:
    # When invoked as ``python -m scripts.ingest_cert`` or via pytest.
    from .proofcert import Z3CheckResult
    from .expr_translator import (
        BRIDGE_LEMMA_HASH,
        BUILTIN_NAME_BINDER_TYPES,
        OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL,
        OBLIGATION_CLASS_SMART_CONTRACT_CEI,
        OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
        LEAN_ONLY_KEYWORDS,
        TRANSLATOR_VERSION,
        TranslationResult,
        atom_array_names,
        builtin_name_binder_conflicts,
        builtin_name_binders_lowered,
        contains_identifier,
        declared_lean_type,
        infer_body_result_type,
        mark_builtin_name_binder_conflict,
        normalize_access_control_translator_ir,
        normalize_body_source,
        normalize_cei_translator_ir,
        normalize_guard_trace_translator_ir,
        render_access_control_theorem,
        render_cei_theorem,
        render_guard_trace_theorem,
        translate_body,
        translate_contract,
    )
    from .external_proof import (
        ExternalProof,
        apply_external_proofs,
        load_external_proofs,
    )
    from .evidence_generation import (
        current_evidence_integer_encoding,
        ensure_evidence_generation_consumable,
    )
    from .known_witnesses import KNOWN_LEAN_WITNESSES
except ImportError:  # pragma: no cover - direct ``python scripts/ingest_cert.py``
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from proofcert import Z3CheckResult  # type: ignore
    from expr_translator import (  # type: ignore
        BRIDGE_LEMMA_HASH,
        BUILTIN_NAME_BINDER_TYPES,
        OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL,
        OBLIGATION_CLASS_SMART_CONTRACT_CEI,
        OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
        LEAN_ONLY_KEYWORDS,
        TRANSLATOR_VERSION,
        TranslationResult,
        atom_array_names,
        builtin_name_binder_conflicts,
        builtin_name_binders_lowered,
        contains_identifier,
        declared_lean_type,
        infer_body_result_type,
        mark_builtin_name_binder_conflict,
        normalize_access_control_translator_ir,
        normalize_body_source,
        normalize_cei_translator_ir,
        normalize_guard_trace_translator_ir,
        render_access_control_theorem,
        render_cei_theorem,
        render_guard_trace_theorem,
        translate_body,
        translate_contract,
    )
    from external_proof import (  # type: ignore
        ExternalProof,
        apply_external_proofs,
        load_external_proofs,
    )
    from evidence_generation import (  # type: ignore
        current_evidence_integer_encoding,
        ensure_evidence_generation_consumable,
    )
    from known_witnesses import KNOWN_LEAN_WITNESSES  # type: ignore


def _translate_expr(
    source: str, array_names: Optional[frozenset] = None
) -> TranslationResult:
    """Translate a mumei expression into a Lean proposition fragment."""
    return translate_contract(source, array_names)


# ---------------------------------------------------------------------------
# Certificate-input hygiene
#
# Every field of a ``.proof-cert.json`` is *untrusted input*: the certificate
# may be hand-edited or produced by an arbitrary caller before reaching the
# bridge.  Strings below flow into generated Lean source, so each is either
# validated against the syntax the emitter itself can produce (identifiers,
# types) or escaped for the comment context it lands in.  Anything that fails
# validation is dropped — the affected binder/theorem then simply fails to
# elaborate, which leaves the atom unverified (fail-closed).
# ---------------------------------------------------------------------------

_LEAN_IDENT_FULL_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

# Grammar for the (small) Lean type language this emitter can produce:
#   ty    := app ("→" ty)?          -- ``→`` is right-associative
#   app   := atom atom*             -- e.g. ``List Int``
#   atom  := IDENT | "(" ty ")"
_LEAN_TYPE_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*|\(|\)|→")


def _is_safe_lean_ident(value: object) -> bool:
    """True iff ``value`` is a single plain Lean identifier."""
    return isinstance(value, str) and bool(_LEAN_IDENT_FULL_RE.fullmatch(value))


def _is_safe_lean_type(source: object) -> bool:
    """True iff ``source`` parses fully under the emitted-type grammar.

    Rejects anything containing characters outside identifier/parens/arrow
    tokens (``:``, ``:=``, ``-/`` and friends), which is what makes verbatim
    interpolation of certificate ``lean_type`` fields safe.
    """
    if not isinstance(source, str) or not source.strip():
        return False
    tokens = _LEAN_TYPE_TOKEN_RE.findall(source)
    # Token coverage check: removing the tokens must leave only whitespace.
    residual = _LEAN_TYPE_TOKEN_RE.sub("", source)
    if residual.strip() or not tokens:
        return False

    def parse_atom(pos: int) -> int:
        tok = tokens[pos]
        if tok == "(":
            pos = parse_ty(pos + 1)
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError("unbalanced parens")
            return pos + 1
        if tok in (")", "→"):
            raise ValueError("unexpected token")
        return pos + 1

    def _atom_start(tok: str) -> bool:
        return tok == "(" or bool(_LEAN_IDENT_FULL_RE.fullmatch(tok))

    def parse_app(pos: int) -> int:
        pos = parse_atom(pos)
        while pos < len(tokens) and _atom_start(tokens[pos]):
            pos = parse_atom(pos)
        return pos

    def parse_ty(pos: int) -> int:
        pos = parse_app(pos)
        if pos < len(tokens) and tokens[pos] == "→":
            pos = parse_ty(pos + 1)
        return pos

    try:
        return parse_ty(0) == len(tokens)
    except (ValueError, IndexError):
        return False


def _comment_safe(value: object) -> str:
    """Make ``value`` safe to embed in a Lean ``--``/``/-- -/`` comment.

    Strips CR/LF (which would end a line comment) and the ``/-`` / ``-/``
    sequences that could prematurely close or re-open a block comment.
    """
    text = str(value)
    text = text.replace("-/", "-").replace("/-", "/")
    return "".join(ch if ch not in "\r\n\x00" else " " for ch in text)


@dataclass
class IngestedAtom:
    module_key: str
    """Logical module identifier, e.g. ``std/core`` for bundle entries
    or the certificate ``file`` field stripped of its extension."""

    name: str
    """Atom name from the ``AtomCertificate``."""

    requires_translation: TranslationResult
    ensures_translation: TranslationResult

    raw_requires: str
    raw_ensures: str
    body_summary: str
    body_expr: str
    body_translation: Optional[TranslationResult]

    z3_check_result: str
    z3_result_class: str
    status: str
    escalation_reason: str
    unknown_obligation_domain: str
    logic_fragment_tag: str
    logic_fragment_tags: List[str]
    proof_hash: str
    translator_version: str
    bridge_lemma_hash: str
    binder_mapping: dict[str, str]
    manual_lemma_reason: Optional[str]
    translator_ir: dict
    content_hash: str = ""
    encoding: str = "int"
    """SMT encoding of the obligation (``int`` or ``bv64``), disclosed by the
    escalation export schema. ``bv64`` candidates carry fixed-width wrapping
    semantics and must be rendered over ``BitVec 64`` — never ``Int``."""

    evidence_integer_encoding: str | None = None
    """Exact-v1 evidence-generation integer encoding, or ``None`` for
    unknown-generation evidence. This is never defaulted from legacy absence."""

    auto_tactic: Optional[str] = None
    """Tactic adopted by the automatic tactic search (spec §12).

    Set by ``scripts/tactic_search.py`` once a candidate has closed the
    rendered goal in a probe build. It replaces the generic
    ``mumei_arith`` / ``mumei_arith_deep`` fallback in the emitted proof;
    promotion still requires the real ``lake build`` to succeed."""

    external_proof: Optional[ExternalProof] = None
    """Caller-supplied tactic script / witness lemma (spec §13).

    Replaces the generic tactic body exactly like ``auto_tactic``; the
    statement stays translator-owned and promotion still requires the real
    ``lake build`` plus the ``export_cert`` contract gates."""

    external_proof_rejection: Optional[str] = None
    """Why a supplied external proof was refused before rendering."""

    @property
    def proof_body_override(self) -> Optional[str]:
        """Tactic text that replaces the generic fallback, if any."""
        if self.external_proof is not None:
            return self.external_proof.render_body()
        if self.auto_tactic is not None:
            return f"  {self.auto_tactic}"
        return None

    @property
    def has_custom_bridge_proof(self) -> bool:
        """True when a dedicated bridge-lemma generator handles this atom.

        Custom bridge proofs bypass the body-semantics / contract-only
        rendering entirely, so ``is_partial_translation`` should return
        ``False`` even when the body or ensures translation is partial.
        """
        if "insertion_sort_ascending" in self.name:
            ensures = self.raw_ensures.strip()
            if "arr[i] <= arr[i + 1]" in ensures or "arr[i] <= arr[i+1]" in ensures:
                return True
        if isinstance(self.translator_ir, dict):
            if self.translator_ir.get("obligation_class") in (
                OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
                OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL,
                OBLIGATION_CLASS_SMART_CONTRACT_CEI,
            ):
                return True
            if self.translator_ir.get("bridge_pattern") in (
                "forall_exists_swap",
                "int_nonnegative_induction",
            ):
                return True
            guard_trace = self.translator_ir.get("guard_trace")
            if isinstance(guard_trace, dict) and isinstance(guard_trace.get("ops"), list):
                return True
            access_control = self.translator_ir.get("access_control")
            if isinstance(access_control, dict) and isinstance(
                access_control.get("ops"), list
            ):
                return True
            cei = self.translator_ir.get("cei")
            if isinstance(cei, dict) and isinstance(cei.get("ops"), list):
                return True
        return False

    @property
    def is_partial_translation(self) -> bool:
        if getattr(self, "encoding", "int") == "bv64":
            return False
        if self.has_custom_bridge_proof:
            return False
        body_partial = (
            self.body_translation.is_partial if self.body_translation else False
        )
        return (
            self.requires_translation.is_partial
            or self.ensures_translation.is_partial
            or body_partial
            or (
                self.manual_lemma_reason is not None
                and self.proof_body_override is None
            )
        )

    @property
    def has_faithful_statement(self) -> bool:
        """True when the rendered statement is a faithful translation.

        ``manual_lemma_reason`` alone does not make a statement unfaithful:
        it marks an obligation the template catalog cannot discharge. Only a
        partial ``requires`` / ``ensures`` / body translation does.
        """
        if getattr(self, "encoding", "int") == "bv64":
            # BV(64) candidates bypass Int translation; faithfulness is
            # decided by the dedicated BitVec renderer at render time.
            return True
        body_partial = (
            self.body_translation.is_partial if self.body_translation else False
        )
        return not (
            self.requires_translation.is_partial
            or self.ensures_translation.is_partial
            or body_partial
        )


def _classify_input(payload: Any) -> str:
    """Heuristically detect ``"certificate"`` vs ``"bundle"`` JSON.

    The ``ProofBundle`` envelope always has a ``modules`` field, an escalation
    bundle has ``candidates``, and a ``ProofCertificate`` always has ``atoms``.
    """
    if not isinstance(payload, dict):
        raise ValueError(
            "input JSON root must be an object (certificate or bundle)"
        )
    if "modules" in payload and isinstance(payload["modules"], dict):
        return "bundle"
    if "candidates" in payload and isinstance(payload["candidates"], list):
        return "escalation_bundle"
    if "atoms" in payload and isinstance(payload["atoms"], list):
        return "certificate"
    raise ValueError(
        "input JSON does not look like a mumei ProofCertificate, ProofBundle, "
        "or EscalationBundle: missing 'atoms', 'modules', and 'candidates'"
    )


def _module_key_from_certificate(cert: dict) -> str:
    """Best-effort module key for a per-module certificate.

    Strips a ``.mm`` suffix and any leading ``./`` from ``cert["file"]``.
    """
    file = str(cert.get("file", "") or "atom_module")
    if file.endswith(".mm"):
        file = file[:-3]
    if file.startswith("./"):
        file = file[2:]
    return file or "atom_module"


def _iter_certificates(payload: Any) -> Iterable[tuple]:
    """Yield ``(module_key, certificate_dict)`` pairs."""
    kind = _classify_input(payload)
    if kind == "certificate":
        yield _module_key_from_certificate(payload), payload
        return
    if kind == "escalation_bundle":
        yield _module_key_from_certificate(payload), {"atoms": payload["candidates"]}
        return
    # bundle
    for key, cert in payload["modules"].items():
        yield str(key), cert


def _infer_unknown_obligation_domain(
    *,
    module_key: str,
    atom_name: str,
    tags: List[str],
    requires: str,
    ensures: str,
) -> str:
    haystack = " ".join(
        [module_key, atom_name, requires, ensures, *tags]
    ).lower()
    if any(
        marker in haystack
        for marker in (
            "smart_contract",
            "smart-contract",
            "vault",
            "withdraw",
            "reentrancy",
            "sc_",
        )
    ):
        return "smart_contract"
    if any(
        marker in haystack
        for marker in (
            "rtgs",
            "settlement",
            "settled",
            "validated",
            "balance_conservation",
        )
    ):
        return "rtgs"
    return ""


def _attach_domain_to_translator_ir(
    translator_ir: dict,
    unknown_obligation_domain: str,
) -> None:
    if not unknown_obligation_domain:
        return
    translator_ir["unknown_obligation_domain"] = unknown_obligation_domain
    rules = translator_ir.setdefault("lowering_rules", [])
    if not isinstance(rules, list):
        rules = []
        translator_ir["lowering_rules"] = rules
    if isinstance(translator_ir.get("guard_trace"), dict) or translator_ir.get(
        "obligation_class"
    ) == OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE:
        rule = "smart_contract_guard_trace_lowering"
    elif isinstance(translator_ir.get("access_control"), dict) or translator_ir.get(
        "obligation_class"
    ) == OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL:
        rule = "smart_contract_access_control_lowering"
    elif isinstance(translator_ir.get("cei"), dict) or translator_ir.get(
        "obligation_class"
    ) == OBLIGATION_CLASS_SMART_CONTRACT_CEI:
        rule = "smart_contract_cei_lowering"
    elif unknown_obligation_domain == "smart_contract":
        rule = "smart_contract_lowering"
    else:
        rule = "rtgs_settlement_lowering"
    if rule not in rules:
        rules.append(rule)


def _is_unknown_candidate_dict(atom: dict) -> bool:
    z3_check_result = atom.get("z3_check_result")
    return (
        z3_check_result == Z3CheckResult.UNKNOWN.value
        or atom.get("z3_result_class") == "unknown"
        or z3_check_result == "spurious_candidate"
        or (atom.get("escalation_reason", "") or "") == "spurious_candidate"
    )


def is_dual_check_candidate(atom: dict) -> bool:
    # Escalation bundles mark exported atoms ``escalation_candidate`` rather
    # than ``verified``: the bundle schema uses the status field to say the
    # atom was *exported for escalation*, while ``z3_check_result == unsat``
    # still certifies the solver proved it. Both spellings mean "Z3-verified
    # atom eligible for independent dual checking" — without the bundle
    # spelling, spurious-candidate cross-validation exports (the primary
    # dual-check input in practice) never reach the lane.
    return (
        atom.get("z3_check_result") == Z3CheckResult.UNSAT.value
        and atom.get("status") in {"verified", "escalation_candidate"}
        and not _is_unknown_candidate_dict(atom)
    )


def collect_unknown_atoms(
    payload: Any,
    include_z3_unsat: bool = False,
    *,
    require_current_evidence_generation: bool = False,
) -> List[IngestedAtom]:
    """Walk a certificate / bundle and return Lean escalation candidates.

    The ingestion/recheck attempt itself is not evidence promotion, so legacy
    absence remains usable unless the caller requests the semantic-sensitive
    gate. Present-but-uninterpretable metadata is always rejected before any
    certificate field is translated.
    """
    ensure_evidence_generation_consumable(
        payload,
        require_metadata=require_current_evidence_generation,
        input_name="Lean candidate ingestion",
    )
    atoms: List[IngestedAtom] = []
    for module_key, cert in _iter_certificates(payload):
        for atom in cert.get("atoms", []):
            if not isinstance(atom, dict):
                continue
            z3_check_result = atom.get("z3_check_result")
            escalation_reason = atom.get("escalation_reason", "") or ""
            is_candidate = _is_unknown_candidate_dict(atom) or (
                include_z3_unsat and is_dual_check_candidate(atom)
            )
            if not is_candidate:
                continue
            requires = atom.get("requires", "") or ""
            ensures = atom.get("ensures", "") or ""
            body_expr = atom.get("body_expr", "") or ""
            body_summary = atom.get("body_summary", "") or ""
            tags = atom.get("logic_fragment_tags", [])
            if not isinstance(tags, list):
                tags = []
            tags = [str(tag) for tag in tags]
            logic_fragment_tag = str(atom.get("logic_fragment_tag", "") or "")
            if logic_fragment_tag and not tags:
                tags.append(logic_fragment_tag)
            unknown_obligation_domain = str(
                atom.get("unknown_obligation_domain", "") or ""
            )
            if unknown_obligation_domain not in {"smart_contract", "rtgs"}:
                unknown_obligation_domain = _infer_unknown_obligation_domain(
                    module_key=module_key,
                    atom_name=str(atom.get("name", "atom")),
                    tags=tags,
                    requires=requires,
                    ensures=ensures,
                )
            if unknown_obligation_domain and unknown_obligation_domain not in tags:
                tags.append(unknown_obligation_domain)
            escalation_reason = str(atom.get("escalation_reason", "") or "")
            if not escalation_reason and unknown_obligation_domain:
                escalation_reason = (
                    "sc"
                    if unknown_obligation_domain == "smart_contract"
                    else "rtgs"
                )
            # Quantifier hypotheses: mumei extracts ``forall``/``exists``
            # conjuncts out of ``requires`` into ``forall_constraints`` and
            # renders the text ``true``, so restore them before translation
            # — a loop step VC needs e.g. ``arr[i] >= 0`` elementwise.
            forall_text = "".join(
                f" && {q.get('q_type', 'forall')}({q.get('var')}, "
                f"{q.get('start')}, {q.get('end')}, {q.get('condition')})"
                for q in atom.get("forall_constraints") or []
                if isinstance(q, dict)
            )
            requires = requires + forall_text
            # Array-ness is atom-level: a name indexed in one clause is
            # typed ``List Int`` everywhere, so ``len(x)`` in any clause
            # must emit ``((x.length : Int))``. Declared array types from
            # the certificate's ``translator_ir`` binders are authoritative
            # on top of the usage scan — a list parameter that is never
            # indexed still needs ``len(x)`` lowered to ``.length``.
            shared_array_names = atom_array_names(
                requires, ensures, str(body_expr)
            ) | _declared_array_names(atom.get("translator_ir") or {})
            if str(atom.get("encoding") or "int") == "bv64":
                # BV(64) candidates carry fixed-width wrapping semantics and
                # are rendered by the dedicated BitVec translator; running the
                # Int translation here would only produce misleading partial
                # markers for bitwise operators the Int lane cannot represent.
                requires_translation = None
                ensures_translation = None
                body_translation = None
            else:
                requires_translation = _translate_expr(
                    requires, shared_array_names
                )
                ensures_translation = _translate_expr(
                    ensures, shared_array_names
                )
                body_translation = (
                    translate_body(
                        str(body_expr), array_names=shared_array_names
                    )
                    if str(body_expr).strip()
                    else None
                )
            binder_conflicts = builtin_name_binder_conflicts(
                requires, ensures, str(body_expr)
            )
            for translation in (
                requires_translation,
                ensures_translation,
                body_translation,
            ):
                if translation is not None:
                    mark_builtin_name_binder_conflict(translation, binder_conflicts)
            translator_ir = _translator_ir_payload(
                atom,
                requires_translation,
                ensures_translation,
                body_translation,
            )
            _attach_domain_to_translator_ir(
                translator_ir,
                unknown_obligation_domain,
            )
            manual_reason = atom.get("manual_lemma_reason")
            if not manual_reason:
                manual_reason = _first_manual_reason(
                    requires_translation,
                    ensures_translation,
                    body_translation,
                )
            atoms.append(
                IngestedAtom(
                    module_key=module_key,
                    name=str(atom.get("name", "atom")),
                    requires_translation=requires_translation,
                    ensures_translation=ensures_translation,
                    raw_requires=requires,
                    raw_ensures=ensures,
                    body_summary=str(body_summary),
                    body_expr=str(body_expr),
                    body_translation=body_translation,
                    z3_check_result=str(atom.get("z3_check_result", "unknown")),
                    z3_result_class=str(
                        atom.get(
                            "z3_result_class",
                            atom.get("z3_check_result", "unknown"),
                        )
                    ),
                    status=str(atom.get("status", "unknown")),
                    escalation_reason=escalation_reason,
                    unknown_obligation_domain=unknown_obligation_domain,
                    logic_fragment_tag=logic_fragment_tag,
                    logic_fragment_tags=tags,
                    proof_hash=str(atom.get("proof_hash", "")),
                    content_hash=str(atom.get("content_hash", "")),
                    # Absent identifiers stay empty so the stale-translator
                    # gate in bridge.py marks them stale instead of adopting
                    # the current constants (mumei-side parity).
                    translator_version=str(atom.get("translator_version") or ""),
                    bridge_lemma_hash=str(atom.get("bridge_lemma_hash") or ""),
                    binder_mapping=_string_dict(atom.get("binder_mapping", {})),
                    manual_lemma_reason=(str(manual_reason) if manual_reason else None),
                    translator_ir=translator_ir,
                    encoding=str(atom.get("encoding") or "int"),
                    evidence_integer_encoding=current_evidence_integer_encoding(atom),
                )
            )
    return atoms


def _string_dict(value: object) -> dict[str, str]:
    if not isinstance(value, dict):
        return {}
    return {str(k): str(v) for k, v in value.items()}


def _translator_ir_payload(atom: dict, *fallbacks: Optional[TranslationResult]) -> dict:
    raw_ir = atom.get("translator_ir")
    if isinstance(raw_ir, dict):
        result = normalize_guard_trace_translator_ir(dict(raw_ir))
        result = normalize_access_control_translator_ir(result)
        result = normalize_cei_translator_ir(result)
        result.setdefault("binders", [])
        if isinstance(result["binders"], list):
            # Older Mumei builds emit Lean keywords such as ``from`` unescaped.
            result["binders"] = [
                {**binder, "lean_name": f"{binder['lean_name']}_binder"}
                if isinstance(binder, dict)
                and binder.get("lean_name") in LEAN_ONLY_KEYWORDS
                else binder
                for binder in result["binders"]
            ]
        result.setdefault("lowering_rules", [])
        result.setdefault("semantic_gap_notes", [])
        result.setdefault("proof_trace_hints", [])
        result.setdefault("requires_bridge_lemmas", [])
        if "theorem_goal" not in result:
            result["theorem_goal"] = ""
        if "provenance_span" not in result:
            result["provenance_span"] = {"file": "", "line": 0, "col": 0, "len": 0}

        # Names the current translation lowered under
        # ``builtin_name_binder_lowering`` are ``Int`` by construction; a
        # certificate binder for such a name must not keep a stale type.
        lowered_names: set[str] = set()
        for fallback in fallbacks:
            lowered_names |= builtin_name_binders_lowered(fallback)
        mumei_type, lean_type = BUILTIN_NAME_BINDER_TYPES
        supplied_names: set[str] = set()
        for binder in result.get("binders", []):
            if not isinstance(binder, dict):
                continue
            name = str(binder.get("mumei_name", ""))
            supplied_names.add(name)
            if name in lowered_names:
                binder["mumei_type"] = mumei_type
                binder["lean_type"] = lean_type

        seen_binders = {
            (
                str(binder.get("mumei_name", "")),
                str(binder.get("lean_name", "")),
            )
            for binder in result.get("binders", [])
            if isinstance(binder, dict)
        }
        for fallback in fallbacks:
            if fallback is None or fallback.translator_ir is None:
                continue
            payload = fallback.translator_ir.to_dict()
            if not result.get("theorem_goal"):
                result["theorem_goal"] = str(payload.get("theorem_goal") or "")
            for binder in payload.get("binders", []):
                if not isinstance(binder, dict):
                    continue
                name = str(binder.get("mumei_name", ""))
                key = (name, str(binder.get("lean_name", "")))
                if key in seen_binders:
                    continue
                if name in lowered_names and name in supplied_names:
                    # The certificate already binds this name (normalised
                    # above); a second binder under another lean_name would
                    # split one parameter in two.
                    continue
                seen_binders.add(key)
                result["binders"].append(binder)
            for list_field in (
                "lowering_rules",
                "semantic_gap_notes",
                "proof_trace_hints",
                "requires_bridge_lemmas",
            ):
                target = result.setdefault(list_field, [])
                if not isinstance(target, list):
                    target = []
                    result[list_field] = target
                for item in payload.get(list_field, []):
                    item_text = str(item)
                    if item_text not in target:
                        target.append(item_text)
            fallback_reason = str(payload.get("manual_lemma_reason") or "")
            if fallback_reason and not result.get("manual_lemma_reason"):
                result["manual_lemma_reason"] = fallback_reason
            if "builtin_name_binder_conflict:" in fallback_reason:
                existing = str(result.get("manual_lemma_reason") or "")
                merged = [r for r in existing.split(";") if r]
                merged.extend(r for r in fallback_reason.split(";") if r and r not in merged)
                result["manual_lemma_reason"] = ";".join(merged)
                result["sort"] = "manual_lemma_required"
        return result
    binders: List[dict] = []
    lowering_rules: List[str] = []
    manual_reason: Optional[str] = None
    theorem_goal = ""
    seen_binders: set[tuple[str, str]] = set()
    for fallback in fallbacks:
        if fallback is None or fallback.translator_ir is None:
            continue
        payload = fallback.translator_ir.to_dict()
        theorem_goal = str(payload.get("theorem_goal") or theorem_goal)
        for binder in payload.get("binders", []):
            if not isinstance(binder, dict):
                continue
            key = (str(binder.get("mumei_name", "")), str(binder.get("lean_name", "")))
            if key in seen_binders:
                continue
            seen_binders.add(key)
            binders.append(binder)
        for rule in payload.get("lowering_rules", []):
            rule_text = str(rule)
            if rule_text not in lowering_rules:
                lowering_rules.append(rule_text)
        if payload.get("manual_lemma_reason"):
            manual_reason = str(payload.get("manual_lemma_reason"))
    result = {
        "sort": "manual_lemma_required" if manual_reason else "contract_obligation",
        "binders": binders,
        "theorem_goal": theorem_goal,
        "provenance_span": {"file": "", "line": 0, "col": 0, "len": 0},
        "lowering_rules": lowering_rules,
    }
    if manual_reason:
        result["manual_lemma_reason"] = manual_reason
    return result


def _first_manual_reason(*translations: Optional[TranslationResult]) -> Optional[str]:
    for translation in translations:
        if translation is not None and translation.manual_lemma_reason:
            return translation.manual_lemma_reason
    return None


_MODULE_PREFIX_SEGMENT_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def _validate_module_prefix(prefix: str) -> str:
    """Require ``prefix`` to be a dotted sequence of Lean-safe segments.

    The prefix becomes the leading namespace *and* the leading directory
    of the emitted path, so anything else (``/``, ``..``, empty segments)
    would let it escape ``--out-dir``/``generated`` when joined into a
    file path downstream.
    """
    segments = prefix.split(".")
    if (
        not segments
        or any(not _MODULE_PREFIX_SEGMENT_RE.fullmatch(seg) for seg in segments)
    ):
        raise ValueError(
            "invalid --module-prefix "
            f"{prefix!r}: expected dotted Lean identifiers like 'Generated'"
        )
    return prefix


def _module_to_lean_namespace(module_key: str, prefix: str) -> str:
    """Map ``std/core`` → ``Generated.Std.Core`` (or ``<prefix>.Std.Core``).

    Lean module name segments must start with an upper-case letter and
    contain only ``[A-Za-z0-9_]``; we sanitise accordingly.
    """
    prefix = _validate_module_prefix(prefix)
    parts = [p for p in module_key.replace("\\", "/").split("/") if p]
    sanitised: List[str] = []
    for part in parts:
        clean = "".join(c if c.isalnum() or c == "_" else "_" for c in part)
        if not clean:
            clean = "M"
        if clean[0].isdigit():
            clean = "M" + clean
        sanitised.append(clean[:1].upper() + clean[1:])
    return ".".join([prefix] + sanitised) if sanitised else prefix


def _module_to_path(module_key: str, prefix: str) -> Path:
    namespace = _module_to_lean_namespace(module_key, prefix)
    rel = Path(*namespace.split("."))
    return rel.with_suffix(".lean")


def module_to_path(module_key: str, prefix: str) -> Path:
    """Public wrapper around :func:`_module_to_path`.

    Returns the relative ``Generated/<...>.lean`` path that
    :func:`write_modules` would emit for the given ``module_key`` and
    ``prefix``. Exposed so the bridge can attribute build-log
    diagnostics back to the originating payload by file path.
    """
    return _module_to_path(module_key, prefix)


def _atom_result_name(atom_name: str) -> str:
    # atom_name is certificate-supplied; reduce each segment to identifier
    # characters so the emitted ``def`` name cannot carry injected syntax.
    parts = [
        "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in p)
        for p in atom_name.split("_")
    ]
    parts = [p for p in parts if p and not p[0].isdigit()]
    if not parts:
        return "atomResult"
    return parts[0] + "".join(part[:1].upper() + part[1:] for part in parts[1:]) + "Result"


def _lean_theorem_name(atom_name: str) -> str:
    clean = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in atom_name)
    clean = clean.strip("_")
    if not clean:
        clean = "atom"
    if clean[0].isdigit():
        clean = f"_{clean}"
    return f"{clean}_correct"


def _finite_field_zero_eq_proof(
    atom: IngestedAtom,
    result_name: str,
    binder_mapping: dict[str, str],
) -> Optional[str]:
    body_expr = atom.body_expr.strip()
    braced_body = re.fullmatch(r"\{\s*(.*?)\s*\}", body_expr, re.DOTALL)
    if braced_body is not None:
        body_expr = braced_body.group(1).strip()
    body_match = re.fullmatch(
        r"ff_zero\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)",
        body_expr,
    )
    if body_match is None:
        return None
    p_name = body_match.group(1)
    zero_eq = re.fullmatch(
        rf"ff_eq\s*\(\s*result\s*,\s*0\s*,\s*{re.escape(p_name)}\s*\)",
        atom.raw_ensures.strip(),
    )
    if zero_eq is None:
        return None
    mapped_p = binder_mapping.get(p_name, p_name)
    return (
        "  rw [h_body]\n"
        f"  unfold {result_name}\n"
        "  intro _hp\n"
        "  simpa [MumeiLean.Algebra.mumei_ff_zero] using "
        f"MumeiLean.Algebra.ff_eq_refl 0 {mapped_p}"
    )


_FF_COMMUTATIVE_LEMMAS = {
    "ff_add": "MumeiLean.Algebra.ff_add_comm_eq",
    "ff_mul": "MumeiLean.Algebra.ff_mul_comm_eq",
}


def _finite_field_commutativity_proof(
    atom: IngestedAtom,
    result_name: str,
    binder_mapping: dict[str, str],
) -> Optional[str]:
    """Generate the finite-field commutativity proof (spec section 5.14).

    Matches atoms whose body is ``ff_add(x, y, p)`` / ``ff_mul(x, y, p)`` and
    whose ``ensures`` is ``ff_eq(result, ff_add(y, x, p), p)`` with the operands
    swapped, and discharges them with the matching ``*_comm_eq`` bridge lemma,
    which is itself proven by the ``mumei_field`` cascade.
    """
    body_expr = atom.body_expr.strip()
    braced_body = re.fullmatch(r"\{\s*(.*?)\s*\}", body_expr, re.DOTALL)
    if braced_body is not None:
        body_expr = braced_body.group(1).strip()
    ident = r"[A-Za-z_][A-Za-z0-9_]*"
    body_match = re.fullmatch(
        rf"(ff_add|ff_mul)\s*\(\s*({ident})\s*,\s*({ident})\s*,\s*({ident})\s*\)",
        body_expr,
    )
    if body_match is None:
        return None
    op, left, right, modulus = body_match.groups()
    ensures_match = re.fullmatch(
        rf"ff_eq\s*\(\s*result\s*,\s*{op}\s*\(\s*{re.escape(right)}\s*,"
        rf"\s*{re.escape(left)}\s*,\s*{re.escape(modulus)}\s*\)\s*,"
        rf"\s*{re.escape(modulus)}\s*\)",
        atom.raw_ensures.strip(),
    )
    if ensures_match is None:
        return None
    args = " ".join(
        binder_mapping.get(name, name) for name in (left, right, modulus)
    )
    return (
        "  rw [h_body]\n"
        f"  unfold {result_name}\n"
        "  intro _hp\n"
        f"  exact {_FF_COMMUTATIVE_LEMMAS[op]} {args}"
    )


_FF_ASSOCIATIVE_LEMMAS = {
    "ff_add": "MumeiLean.Algebra.ff_add_assoc_mod",
    "ff_mul": "MumeiLean.Algebra.ff_mul_assoc_mod",
}


def _finite_field_associativity_proof(
    atom: IngestedAtom,
    result_name: str,
    binder_mapping: dict[str, str],
) -> Optional[str]:
    """Generate the finite-field associativity proof (spec section 5.15).

    Selected by the explicit ``translator_ir.bridge_pattern ==
    "finite_field_associativity"`` marker. Matches a left-nested body such as
    ``ff_mul(ff_mul(a, b, p), c, p)`` against a right-nested ``ensures``
    ``ff_eq(result, ff_mul(a, ff_mul(b, c, p), p), p)`` and rewrites with the
    matching ``*_assoc_mod`` bridge lemma before closing by ``ff_eq``
    reflexivity.
    """
    if _bridge_pattern(atom) != "finite_field_associativity":
        return None
    body_expr = atom.body_expr.strip()
    braced_body = re.fullmatch(r"\{\s*(.*?)\s*\}", body_expr, re.DOTALL)
    if braced_body is not None:
        body_expr = braced_body.group(1).strip()
    ident = r"[A-Za-z_][A-Za-z0-9_]*"
    body_match = re.fullmatch(
        rf"(ff_add|ff_mul)\s*\(\s*\1\s*\(\s*({ident})\s*,\s*({ident})\s*,"
        rf"\s*({ident})\s*\)\s*,\s*({ident})\s*,\s*\4\s*\)",
        body_expr,
    )
    if body_match is None:
        return None
    op, left, mid, modulus, right = body_match.groups()
    ensures_match = re.fullmatch(
        rf"ff_eq\s*\(\s*result\s*,\s*{op}\s*\(\s*{re.escape(left)}\s*,"
        rf"\s*{op}\s*\(\s*{re.escape(mid)}\s*,\s*{re.escape(right)}\s*,"
        rf"\s*{re.escape(modulus)}\s*\)\s*,\s*{re.escape(modulus)}\s*\)\s*,"
        rf"\s*{re.escape(modulus)}\s*\)",
        atom.raw_ensures.strip(),
    )
    if ensures_match is None:
        return None
    mapped_modulus = binder_mapping.get(modulus, modulus)
    return (
        "  rw [h_body]\n"
        f"  unfold {result_name}\n"
        "  intro _hp\n"
        f"  rw [{_FF_ASSOCIATIVE_LEMMAS[op]}]\n"
        f"  exact MumeiLean.Algebra.ff_eq_refl _ {mapped_modulus}"
    )


def _sort_ascending_proof(atom: IngestedAtom) -> Optional[str]:
    """Detect the insertion sort ascending atom and generate a bridge-lemma proof.

    Matches atoms whose name ends with ``insertion_sort_ascending`` and whose
    ``ensures`` includes a ``forall(..., arr[i] <= arr[i + 1])`` quantifier.
    Delegates the proof to ``MumeiLean.Sort.insertion_sort_ascending_bridge``.

    See LEAN_TRANSLATOR_SPEC.md section 5.11.
    """
    if "insertion_sort_ascending" not in atom.name:
        return None
    ensures = atom.raw_ensures.strip()
    # The emitted theorem is a fixed sortedness statement; require the
    # contract itself to carry the quantified ordering obligation so an
    # unrelated atom cannot ride this path just by name.
    if "forall(" not in ensures.replace(" ", ""):
        return None
    if "arr[i] <= arr[i + 1]" not in ensures and "arr[i] <= arr[i+1]" not in ensures:
        return None

    return (
        _theorem_preamble(atom)
        + f"theorem {_lean_theorem_name(atom.name)} (n : Int) (arr : List Int)\n"
        f"    (h_req : n ≥ 0) :\n"
        f"    let sorted := List.insertionSort (· ≤ ·) arr\n"
        f"    sorted.length = arr.length ∧ List.Sorted (· ≤ ·) sorted := by\n"
        f"  exact MumeiLean.Sort.insertion_sort_ascending_bridge arr\n"
    )


def _bridge_pattern(atom: IngestedAtom) -> Optional[str]:
    """Return the dedicated bridge-pattern marker on an atom, if any.

    PR3 adds two live generated theorem paths whose proof shape is fixed and
    delegated to a backing lemma (rather than discharged by the generic
    body-semantics automation).  They are selected by an explicit
    ``translator_ir.bridge_pattern`` marker so name/ensures matching cannot
    accidentally route a different atom through them.
    """
    if not isinstance(atom.translator_ir, dict):
        return None
    pattern = atom.translator_ir.get("bridge_pattern")
    return str(pattern) if isinstance(pattern, str) and pattern else None


def _forall_exists_swap_proof(atom: IngestedAtom) -> Optional[str]:
    """Generate the quantifier-alternation (∀∃) bridge theorem.

    Delegates to ``MumeiLean.Quantifiers.forall_exists_swap_of_finite`` with an
    explicit identity choice witness, so the trigger-sensitive ∀∃ obligation Z3
    reports as ``spurious_candidate`` is closed in Lean without ``sorry``.

    See LEAN_TRANSLATOR_SPEC.md section 5.12.
    """
    if _bridge_pattern(atom) != "forall_exists_swap":
        return None
    # The emitted theorem proves a concrete ∀∃ swap; gate on the raw
    # contract actually containing a forall/exists alternation so the
    # marker alone cannot promote an unrelated obligation.
    combined = atom.raw_requires + "\n" + atom.raw_ensures
    if "forall(" not in combined or "exists(" not in combined:
        return None
    mapping = _lean_binder_mapping(atom)
    bound = mapping.get("n", "n")
    arr = mapping.get("arr", "arr")
    return (
        _theorem_preamble(atom)
        + f"theorem {_lean_theorem_name(atom.name)} ({bound} : Int) "
        f"({arr} : Int → Int) (h_req : {bound} ≥ 0) :\n"
        f"    ∃ f : Int → Int, ∀ i : Int, {arr} (f i) ≤ {arr} i := by\n"
        f"  exact MumeiLean.Quantifiers.forall_exists_swap_of_finite\n"
        f"    (fun i j => {arr} j ≤ {arr} i)\n"
        f"    (fun i => ⟨i, le_refl _⟩)\n"
        f"    ⟨fun i => i, fun i => le_refl _⟩\n"
    )


def _int_nonnegative_induction_proof(atom: IngestedAtom) -> Optional[str]:
    """Generate the natural-number induction bridge theorem.

    Delegates to ``MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern``
    so the recursive nonnegativity obligation Z3 leaves ``unknown`` is closed by
    induction on the natural-number cast.

    The emitted goal is the **universally quantified** statement
    ``∀ k : Int, 0 ≤ k → 0 ≤ k * (k + 1)`` so the proven theorem matches the
    atom's ``forall(k, 0, n, k * (k + 1) >= 0)`` obligation instead of a single
    instance at ``n`` (which would be strictly weaker than the contract).

    See LEAN_TRANSLATOR_SPEC.md section 5.13.
    """
    if _bridge_pattern(atom) != "int_nonnegative_induction":
        return None
    # The emitted goal is the universally quantified nonnegativity
    # statement; the raw contract must actually be a ``forall`` over a
    # nonnegativity-shaped obligation before this path applies.
    if "forall(" not in atom.raw_ensures:
        return None
    mapping = _lean_binder_mapping(atom)
    bound = mapping.get("n", "n")
    return (
        _theorem_preamble(atom)
        + f"theorem {_lean_theorem_name(atom.name)} ({bound} : Int) "
        f"(h_req : {bound} ≥ 0) :\n"
        f"    ∀ k : Int, 0 ≤ k → 0 ≤ k * (k + 1) := by\n"
        f"  refine MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern\n"
        f"    (fun k => 0 ≤ k * (k + 1)) ?h0 ?hstep\n"
        f"  · norm_num\n"
        f"  · intro k ih\n"
        f"    have hk : (0 : Int) ≤ (k : Int) := Int.ofNat_nonneg k\n"
        f"    nlinarith [ih, hk]\n"
    )


_LEAN_IDENTIFIER_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _lean_binder_mapping(atom: IngestedAtom) -> dict[str, str]:
    mapping = dict(atom.binder_mapping)
    raw_binders = (
        atom.translator_ir.get("binders", [])
        if isinstance(atom.translator_ir, dict)
        else []
    )
    if isinstance(raw_binders, list):
        for raw in raw_binders:
            if not isinstance(raw, dict):
                continue
            mumei_name = str(raw.get("mumei_name") or "")
            lean_name = str(raw.get("lean_name") or "")
            if mumei_name and lean_name:
                mapping.setdefault(mumei_name, lean_name)
    # Mapping values are substituted verbatim into rendered Lean
    # expressions; anything that is not a plain identifier could inject
    # arbitrary syntax, so unsafe pairs are dropped (fail-closed).
    # Older Mumei builds map Lean keywords such as ``from`` to themselves.
    mapping = {
        source: f"{target}_binder" if target in LEAN_ONLY_KEYWORDS else target
        for source, target in mapping.items()
    }
    return {
        source: target
        for source, target in mapping.items()
        if _is_safe_lean_ident(source) and _is_safe_lean_ident(target)
    }


def _apply_identifier_mapping(source: str, mapping: dict[str, str]) -> str:
    if not mapping:
        return source
    rendered: List[str] = []
    index = 0
    while index < len(source):
        if source[index] == '"':
            start = index
            index += 1
            while index < len(source):
                if source[index] == "\\":
                    index += 2
                    continue
                if source[index] == '"':
                    index += 1
                    break
                index += 1
            rendered.append(source[start:index])
            continue
        match = _LEAN_IDENTIFIER_RE.match(source, index)
        if match:
            ident = match.group(0)
            rendered.append(mapping.get(ident, ident))
            index = match.end()
            continue
        rendered.append(source[index])
        index += 1
    return "".join(rendered)


def _map_identifier_list(
    identifiers: List[str],
    mapping: dict[str, str],
) -> List[str]:
    mapped: List[str] = []
    for ident in identifiers:
        lean_ident = mapping.get(ident, ident)
        if lean_ident not in mapped:
            mapped.append(lean_ident)
    return mapped


def _declared_array_names(translator_ir: dict) -> set[str]:
    """Parameter names the certificate's ``translator_ir`` declares as
    array-typed (``[t]`` / ``array<t>`` / ``List Int``). Declared types are
    authoritative over the usage scan: a parameter indexed nowhere (e.g. a
    list only referenced by ``len(x)``) is still ``List Int`` in the source
    contract, so ``len(x)`` must emit ``((x.length : Int))`` and the binder
    must carry ``List Int`` — otherwise the theorem signature disagrees
    with the declared contract shape."""
    names: set[str] = set()
    binders = (
        translator_ir.get("binders", [])
        if isinstance(translator_ir, dict)
        else []
    )
    if not isinstance(binders, list):
        return names
    for binder in binders:
        if not isinstance(binder, dict):
            continue
        # Quantifier-bound / witness binders are ∀-introduced inside the
        # goal, not theorem parameters — their names must not widen the
        # shared array-name set.
        role = str(binder.get("role") or "param")
        if role in {"quantifier", "refinement_witness"}:
            continue
        name = str(binder.get("mumei_name") or "")
        mumei_type = str(binder.get("mumei_type") or "")
        lean_type = str(binder.get("lean_type") or "")
        if not name:
            continue
        if (
            lean_type == "List Int"
            or (mumei_type.startswith("[") and mumei_type.endswith("]"))
            or mumei_type.startswith("array<")
        ):
            names.add(name)
    return names


def _declared_bool_binders(translator_ir: dict) -> dict[str, str]:
    """Role by name of the binders the certificate declares ``bool``.

    The expression lowering renders ``true``/``false`` and comparisons as
    ``Prop``, so a ``bool`` binder must be a ``Prop`` for ``b = False`` and
    ``if b then`` to elaborate.
    """
    binders = (
        translator_ir.get("binders", [])
        if isinstance(translator_ir, dict)
        else []
    )
    if not isinstance(binders, list):
        return {}
    return {
        str(b.get("mumei_name")): str(b.get("role") or "free")
        for b in binders
        if isinstance(b, dict)
        and str(b.get("mumei_type") or "").strip() == "bool"
        and b.get("mumei_name")
    }


def _declared_result_lean_type(translator_ir: dict) -> Optional[str]:
    """Lean type the certificate's ``translator_ir`` declares for the
    atom's return value (the ``role: "result"`` binder).

    Declared types are authoritative — the same convention as
    ``_declared_array_names``: a ``[t]``/``array<t>`` return means the
    loop-VC post conjunct quantifies ``result`` at ``List …`` rather than
    the scalar ``Int`` default, so ``len(result)`` / ``result[i]`` forms
    in ``ensures`` elaborate. Returns ``None`` when no usable result
    binder is present; the caller then keeps the ``Int`` default.
    """
    binders = (
        translator_ir.get("binders", [])
        if isinstance(translator_ir, dict)
        else []
    )
    if not isinstance(binders, list):
        return None
    for binder in binders:
        if not isinstance(binder, dict):
            continue
        if str(binder.get("role") or "") != "result":
            continue
        lean_type = str(binder.get("lean_type") or "")
        if _is_safe_lean_type(lean_type):
            return lean_type
        mapped = declared_lean_type(str(binder.get("mumei_type") or ""))
        if mapped is not None and _is_safe_lean_type(mapped):
            return mapped
    return None


def _decl_parts_from_translator_ir(
    translator_ir: dict,
    binder_mapping: Optional[dict[str, str]] = None,
    skip_roles: Optional[set[str]] = None,
) -> List[str]:
    raw_binders = (
        translator_ir.get("binders", [])
        if isinstance(translator_ir, dict)
        else []
    )
    if not isinstance(raw_binders, list):
        return []
    binder_mapping = binder_mapping or {}
    grouped: dict[str, List[str]] = {}
    seen: set[str] = set()
    for raw in raw_binders:
        if not isinstance(raw, dict):
            continue
        role = str(raw.get("role") or "free")
        if role in {"quantifier", "refinement_witness"} or (
            skip_roles and role in skip_roles
        ):
            continue
        mumei_name = str(raw.get("mumei_name") or "")
        lean_name = str(
            binder_mapping.get(mumei_name)
            or raw.get("lean_name")
            or raw.get("mumei_name")
            or ""
        )
        lean_type = str(raw.get("lean_type") or "Int")
        if (
            not lean_name
            or lean_name in seen
            or not _is_safe_lean_ident(lean_name)
            or not _is_safe_lean_type(lean_type)
        ):
            # Certificate-supplied binder text that is not valid Lean
            # identifier/type syntax is dropped rather than interpolated:
            # a skipped binder makes the goal fail to elaborate, which
            # keeps the atom unverified instead of fabricating a proof.
            continue
        seen.add(lean_name)
        grouped.setdefault(lean_type, []).append(lean_name)
    return [
        f"({' '.join(names)} : {lean_type})"
        for lean_type, names in grouped.items()
    ]


def _decl_part_names(parts: List[str]) -> List[str]:
    names: List[str] = []
    for part in parts:
        binders, _, _ = part.strip("()").partition(" : ")
        names.extend(binders.split())
    return names


def _decl_parts_for_identifiers(
    identifiers: List[str],
    array_identifiers: List[str],
    string_identifiers: List[str],
    predicate_identifiers: Optional[List[str]] = None,
    predicate_arities: Optional[dict[str, int]] = None,
    prop_identifiers: Optional[List[str]] = None,
) -> List[str]:
    predicate_identifiers = predicate_identifiers or []
    predicate_arities = predicate_arities or {}
    prop_identifiers = prop_identifiers or []
    scalar = [
        ident for ident in identifiers
        if (
            ident not in array_identifiers
            and ident not in string_identifiers
            and ident not in predicate_identifiers
            and ident not in prop_identifiers
        )
    ]
    parts: List[str] = []
    if scalar:
        parts.append(f"({' '.join(scalar)} : Int)")
    props = [ident for ident in prop_identifiers if ident in identifiers]
    if props:
        parts.append(f"({' '.join(props)} : Prop)")
    for pred in predicate_identifiers:
        if pred in identifiers:
            arity = max(1, predicate_arities.get(pred, 1))
            pred_type = " → ".join(["Int"] * arity + ["Prop"])
            parts.append(f"({pred} : {pred_type})")
    for ident in array_identifiers:
        if ident in identifiers:
            parts.append(f"({ident} : List Int)")
    strings = [ident for ident in string_identifiers if ident in identifiers]
    if strings:
        parts.append(f"({' '.join(strings)} : String)")
    return parts


def _body_result_type(source: str, translation: TranslationResult) -> str:
    return infer_body_result_type(source, translation)


def _translator_ir_metadata(atom: IngestedAtom) -> List[str]:
    metadata = [
        f"source_atom={_comment_safe(atom.name)}",
        f"proof_hash={_comment_safe(atom.proof_hash)}",
        f"translator_version={_comment_safe(atom.translator_version)}",
        f"bridge_lemma_hash={_comment_safe(atom.bridge_lemma_hash)}",
    ]
    sort = atom.translator_ir.get("sort") if isinstance(atom.translator_ir, dict) else None
    if sort:
        metadata.append(f"translator_ir_sort={_comment_safe(sort)}")
    if atom.unknown_obligation_domain:
        metadata.append(
            f"unknown_obligation_domain={_comment_safe(atom.unknown_obligation_domain)}"
        )
    span = atom.translator_ir.get("provenance_span") if isinstance(atom.translator_ir, dict) else None
    if isinstance(span, dict) and span.get("file"):
        metadata.append(
            "source_span="
            f"{_comment_safe(span.get('file'))}:{_comment_safe(span.get('line', 0))}:{_comment_safe(span.get('col', 0))}"
        )
    if atom.manual_lemma_reason:
        metadata.append(f"manual_lemma_reason={_comment_safe(atom.manual_lemma_reason)}")
    return metadata


def _theorem_preamble(atom: IngestedAtom) -> str:
    metadata = [f"z3_check_result={_comment_safe(atom.z3_check_result)}"]
    if atom.z3_result_class:
        metadata.append(f"z3_result_class={_comment_safe(atom.z3_result_class)}")
    metadata.extend(_translator_ir_metadata(atom))
    if atom.escalation_reason:
        metadata.append(f"escalation_reason={_comment_safe(atom.escalation_reason)}")
    if atom.logic_fragment_tags:
        metadata.append(
            "logic_fragments="
            + ",".join(_comment_safe(tag) for tag in atom.logic_fragment_tags)
        )

    traceability_comments: List[str] = []
    if atom.escalation_reason:
        traceability_comments.append(
            f"-- mumei_escalation_reason: {_comment_safe(atom.escalation_reason)}"
        )
    if atom.logic_fragment_tags:
        traceability_comments.append(
            "-- mumei_logic_fragment_tags: "
            + ",".join(_comment_safe(tag) for tag in atom.logic_fragment_tags)
        )
    if atom.z3_result_class:
        traceability_comments.append(
            f"-- mumei_z3_result_class: {_comment_safe(atom.z3_result_class)}"
        )
    traceability_block = "\n".join(traceability_comments)
    if traceability_block:
        traceability_block += "\n"

    return (
        traceability_block
        + f"/-- Auto-generated from mumei atom `{_comment_safe(atom.name)}` "
        f"({' ; '.join(metadata)}). -/\n"
    )


@dataclass(frozen=True)
class RenderedTheorem:
    source: str
    kernel_statement: Optional[str] = None


def render_theorem_with_statement(atom: IngestedAtom) -> RenderedTheorem:
    """Render a Lean ``theorem`` declaration and its optional ``kernel_statement``."""
    if atom.encoding == "bv64":
        from bv64_translator import render_bv64_theorem

        rendered = render_bv64_theorem(atom, provenance_prefix=_theorem_preamble(atom))
        if rendered is not None:
            return RenderedTheorem(source=rendered)
        # Outside the supported scalar slice: emit nothing rather than a
        # mis-encoded Int theorem. The atom stays un-escalated, which is
        # conservative and honest — a wrong-encoding theorem would either
        # fail elaboration (noise) or, worse, state a different obligation.
        return RenderedTheorem(source="")
    if isinstance(atom.translator_ir, dict):
        guard_trace = atom.translator_ir.get("guard_trace")
        if (
            atom.translator_ir.get("obligation_class")
            == OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE
            and isinstance(guard_trace, dict)
        ):
            return RenderedTheorem(
                source=render_guard_trace_theorem(
                    atom.name,
                    guard_trace,
                    provenance_prefix=_theorem_preamble(atom),
                )
            )
        access_control = atom.translator_ir.get("access_control")
        if (
            atom.translator_ir.get("obligation_class")
            == OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL
            and isinstance(access_control, dict)
        ):
            return RenderedTheorem(
                source=render_access_control_theorem(
                    atom.name,
                    access_control,
                    provenance_prefix=_theorem_preamble(atom),
                )
            )
        cei = atom.translator_ir.get("cei")
        if (
            atom.translator_ir.get("obligation_class")
            == OBLIGATION_CLASS_SMART_CONTRACT_CEI
            and isinstance(cei, dict)
        ):
            return RenderedTheorem(
                source=render_cei_theorem(
                    atom.name,
                    cei,
                    provenance_prefix=_theorem_preamble(atom),
                )
            )
    sort_proof = _sort_ascending_proof(atom)
    if sort_proof is not None:
        return RenderedTheorem(source=sort_proof)
    swap_proof = _forall_exists_swap_proof(atom)
    if swap_proof is not None:
        return RenderedTheorem(source=swap_proof)
    induction_proof = _int_nonnegative_induction_proof(atom)
    if induction_proof is not None:
        return RenderedTheorem(source=induction_proof)

    req = atom.requires_translation
    ens = atom.ensures_translation
    body_tr = atom.body_translation
    binder_mapping = _lean_binder_mapping(atom)

    # Collect identifiers we need to quantify over.
    idents: List[str] = []
    for tr in (req, ens, body_tr):
        if tr is None:
            continue
        for ident in tr.identifiers:
            if ident not in idents:
                idents.append(ident)
    # The token-level translator strips ``result`` out of identifiers
    # via _RESERVED_IDENTS, so we re-add it explicitly when present.
    # Use the tokenizer rather than a substring / whitespace-split test
    # so identifiers like ``results`` or ``no_result`` do not falsely
    # trigger a spurious ``result : Int`` parameter.
    has_result = contains_identifier(
        atom.raw_requires, "result"
    ) or contains_identifier(atom.raw_ensures, "result")

    # Identifiers used in ``arr[i]`` position must be typed as ``List Int``
    # so that ``arr.get! i`` type-checks. Identifiers passed to string
    # predicates are typed as ``String``; the rest are scalar ``Int``.
    # Without this split, generated theorems try to call ``.get!`` on a
    # scalar, which is a Lean type error.
    array_idents: List[str] = []
    for tr in (req, ens, body_tr):
        if tr is None:
            continue
        for ident in tr.array_identifiers:
            if ident not in array_idents:
                array_idents.append(ident)
    # Declared array types are authoritative over the usage scan: a
    # parameter that is never indexed still carries ``List Int`` when the
    # certificate's ``translator_ir`` declares it ``[t]``/``array<t>``.
    for declared in _declared_array_names(atom.translator_ir):
        if declared not in array_idents:
            array_idents.append(declared)
    string_idents: List[str] = []
    for tr in (req, ens, body_tr):
        if tr is None:
            continue
        for ident in tr.string_identifiers:
            if ident not in string_idents:
                string_idents.append(ident)
    predicate_idents: List[str] = []
    predicate_arities: dict[str, int] = {}
    for tr in (req, ens, body_tr):
        if tr is None:
            continue
        for ident in tr.predicate_identifiers:
            if ident not in predicate_idents:
                predicate_idents.append(ident)
            predicate_arities[ident] = max(
                predicate_arities.get(ident, 1),
                tr.predicate_arities.get(ident, 1),
            )

    result_name = _atom_result_name(atom.name)
    use_body_semantics = (
        has_result
        and body_tr is not None
        and not body_tr.is_partial
        and bool(body_tr.lean_expr.strip())
        and not contains_identifier(atom.body_expr, "result")
    )
    if not use_body_semantics:
        known_delegate = _render_known_witness_delegate(atom)
        if known_delegate is not None:
            return RenderedTheorem(source=known_delegate)
    # ``task_group:any`` lowers to a ``List Int`` of candidate values; the
    # observed ``result`` is still an ``Int`` picked from that list, so the
    # list type feeds the emitted ``def`` while ``result`` stays scalar and
    # ``h_body`` is a membership hypothesis.
    is_any_group = (
        use_body_semantics
        and body_tr is not None
        and body_tr.translator_ir is not None
        and "task_group_any_lowering"
        in (body_tr.translator_ir.lowering_rules or [])
    )
    # A ``while … invariant: …`` body lowers to the loop's verification
    # conditions (spec §4.8): the theorem goal becomes
    # ``requires → base ∧ step ∧ decreases ∧ post`` instead of a
    # ``result = <def>`` body-semantics statement. Carried loop vars are
    # universally quantified inside the conjuncts and ``result`` is bound
    # inside the post conjunct, so neither becomes a theorem parameter.
    loop_vc = getattr(body_tr, "loop_vc", None) if use_body_semantics else None
    is_loop_vc = (
        loop_vc is not None
        and body_tr is not None
        and body_tr.translator_ir is not None
        and "while_loop_invariant_lowering"
        in (body_tr.translator_ir.lowering_rules or [])
    )
    result_type_override = (
        _body_result_type(atom.body_expr, body_tr)
        if use_body_semantics and not is_any_group and not is_loop_vc
        else None
    )
    bool_binders = _declared_bool_binders(atom.translator_ir)
    if result_type_override is not None and bool_binders.get("result") == "result":
        result_type_override = "Prop"
    prop_idents = [
        name for name, role in bool_binders.items()
        if role != "result" and name not in array_idents
    ]

    scalar_params: List[str] = [
        i for i in idents
        if (
            i not in array_idents
            and i not in string_idents
            and i not in predicate_idents
            and i not in prop_idents
            and i != "result"
        )
    ]
    result_binder = binder_mapping.get("result", "result")
    if (
        has_result
        and result_type_override is None
        and not is_loop_vc
        and "result" not in scalar_params
        and "result" not in array_idents
    ):
        scalar_params.append("result")

    decl_parts = (
        []
        if result_type_override is not None
        else _decl_parts_from_translator_ir(
            atom.translator_ir,
            binder_mapping,
            # A loop-VC theorem quantifies ``result`` inside the post
            # conjunct instead of binding it in the signature.
            skip_roles={"result"} if is_loop_vc else None,
        )
    )
    if not decl_parts:
        decl_parts = []
        if scalar_params:
            mapped_scalar_params = _map_identifier_list(
                scalar_params,
                binder_mapping,
            )
            decl_parts.append(
                "(" + " ".join(mapped_scalar_params) + " : Int)"
            )
        mapped_props = _map_identifier_list(
            [i for i in idents if i in prop_idents], binder_mapping
        )
        if mapped_props:
            decl_parts.append("(" + " ".join(mapped_props) + " : Prop)")
        for pred in predicate_idents:
            if pred != "result":
                arity = max(1, predicate_arities.get(pred, 1))
                pred_type = " → ".join(["Int"] * arity + ["Prop"])
                decl_parts.append(
                    f"({binder_mapping.get(pred, pred)} : {pred_type})"
                )
        for arr in array_idents:
            if arr != "result":
                decl_parts.append(f"({binder_mapping.get(arr, arr)} : List Int)")
        non_result_strings = [s for s in string_idents if s != "result"]
        if non_result_strings:
            mapped_strings = _map_identifier_list(
                non_result_strings,
                binder_mapping,
            )
            decl_parts.append(
                "(" + " ".join(mapped_strings) + " : String)"
            )
        if result_type_override is not None:
            decl_parts.append(f"({result_binder} : {result_type_override})")
    params_decl = " ".join(decl_parts)

    requires_lean = _apply_identifier_mapping(req.lean_expr, binder_mapping)
    ensures_lean = _apply_identifier_mapping(ens.lean_expr, binder_mapping)

    def_params = [i for i in idents if i != "result"]
    def_decl = ""
    h_body_param = ""
    prop_def = False
    if use_body_semantics and not is_loop_vc:
        body_type = (
            "List Int" if is_any_group else (result_type_override or "Int")
        )
        mapped_def_params = _map_identifier_list(def_params, binder_mapping)
        # The def's parameters span every clause (idents is the union of
        # requires/ensures/body free names), so their types must come from
        # the atom-level merges — an identifier array-typed only in
        # ``requires`` would otherwise be declared ``Int`` here while the
        # theorem binds it ``List Int``, making ``h_body`` ill-typed.
        mapped_predicate_arities = {
            binder_mapping.get(name, name): arity
            for name, arity in predicate_arities.items()
        }
        def_param_parts = _decl_parts_for_identifiers(
            mapped_def_params,
            _map_identifier_list(array_idents, binder_mapping),
            _map_identifier_list(string_idents, binder_mapping),
            _map_identifier_list(predicate_idents, binder_mapping),
            mapped_predicate_arities,
            _map_identifier_list(prop_idents, binder_mapping),
        )
        def_params_decl = f" {' '.join(def_param_parts)}" if def_param_parts else ""
        mapped_body_expr = _apply_identifier_mapping(
            body_tr.lean_expr,
            binder_mapping,
        )
        # ``if b then`` on a ``Prop`` binder needs classical decidability.
        prop_def = any(i in prop_idents for i in def_params)
        def_decl = (
            ("open Classical in\nnoncomputable " if prop_def else "")
            + f"def {result_name}{def_params_decl} : {body_type} :=\n"
            f"  {mapped_body_expr}\n\n"
        )
        # Apply the def in the order its binders are declared: the
        # declaration groups binders by type, which can differ from the
        # atom's parameter order.
        call_args = _decl_part_names(def_param_parts)
        result_args = f" {' '.join(call_args)}" if call_args else ""
        membership = "∈" if is_any_group else "="
        h_body_param = (
            f" (h_body : {result_binder} {membership} {result_name}{result_args})"
        )

    # Default tactic body: try ``mumei_arith`` (mathlib4-backed
    # ``omega`` / ``linarith`` / ``norm_num`` / ``simp`` cascade). Any
    # obligation this cannot close is left as a Lean build failure so
    # ``scripts/export_cert.py`` can attribute it to the owning atom.
    finite_field_body = (
        _finite_field_zero_eq_proof(atom, result_name, binder_mapping)
        or _finite_field_commutativity_proof(atom, result_name, binder_mapping)
        or _finite_field_associativity_proof(atom, result_name, binder_mapping)
        if use_body_semantics
        else None
    )
    if atom.external_proof is not None:
        body = atom.external_proof.render_body()
    elif finite_field_body is not None:
        body = finite_field_body
    elif use_body_semantics:
        tactic = atom.auto_tactic or "mumei_arith_deep"
        if is_loop_vc:
            # ``h_body`` does not exist — the goal itself is the loop's
            # verification-condition conjunction.
            body = f"  {tactic}"
        elif is_any_group:
            # ``h_body : result ∈ [e₁, …, eₙ]`` — split into one goal per
            # candidate (``fin_cases`` substitutes ``result := eᵢ``), each
            # closed by the arithmetic cascade under ``requires``.
            body = f"  fin_cases h_body <;>\n    {tactic}"
        else:
            body = f"  rw [h_body]\n  unfold {result_name}\n  {tactic}"
            if any(i in prop_idents for i in idents):
                # ``b = False`` hypotheses only reach an ``if b`` through simp.
                body += "\n  all_goals simp_all"
    else:
        body = f"  {atom.auto_tactic or 'mumei_arith'}"
    notes: List[str] = []
    if atom.external_proof is not None:
        notes.append(
            f"  {EXTERNAL_PROOF_NOTE_PREFIX}{_comment_safe(atom.external_proof.source)} "
            f"sha256={_comment_safe(atom.external_proof.script_sha256)}"
        )
    elif atom.auto_tactic is not None:
        notes.append(
            f"  -- tactic_search_adopted: {_comment_safe(atom.auto_tactic)}"
        )
    if req.is_partial or ens.is_partial or (
        atom.manual_lemma_reason and atom.proof_body_override is None
    ):
        notes.append(
            "  -- manual_lemma_required: "
            f"{_comment_safe(atom.manual_lemma_reason or req.manual_lemma_reason or ens.manual_lemma_reason)}"
        )
    if body_tr is not None and not use_body_semantics:
        notes.append("  -- body semantics unsupported; using contract-only fallback")
    if req.is_trivial:
        notes.append("  -- requires is trivially true")

    note_block = "\n".join(notes)
    if note_block:
        note_block += "\n"

    goal_lean = ensures_lean
    if is_loop_vc:
        # Spec §4.8: the goal is the loop's verification-condition
        # conjunction — invariant at entry, preserved per iteration, the
        # ``decreases`` measure descending, and the exit state discharging
        # ``ensures``. Mirrors the mumei verifier's own loop checks.
        carried = [binder_mapping.get(name, name) for name in loop_vc.carried_vars]
        binder_list = " ".join(carried)
        inv = _apply_identifier_mapping(loop_vc.invariant, binder_mapping)
        inv_base = _apply_identifier_mapping(
            loop_vc.invariant_base, binder_mapping
        )
        inv_after = _apply_identifier_mapping(
            loop_vc.invariant_after, binder_mapping
        )
        cond = _apply_identifier_mapping(loop_vc.cond, binder_mapping)
        tail = _apply_identifier_mapping(loop_vc.tail, binder_mapping)
        conjuncts = [
            f"({inv_base})",
            f"(∀ {binder_list} : Int, ({inv} ∧ {cond}) → ({inv_after}))",
        ]
        if loop_vc.decreases is not None:
            dec = _apply_identifier_mapping(loop_vc.decreases, binder_mapping)
            dec_after = _apply_identifier_mapping(
                loop_vc.decreases_after or "", binder_mapping
            )
            conjuncts.append(
                f"(∀ {binder_list} : Int, ({inv} ∧ {cond}) → "
                f"(0 ≤ {dec} ∧ {dec_after} < {dec}))"
            )
        # The post conjunct binds ``result`` at the atom's *declared*
        # return type (``role: "result"`` binder in ``translator_ir``):
        # a ``[t]``/``array<t>`` return needs ``List …`` here so
        # ``len(result)`` / ``result[i]`` ensures forms elaborate. The
        # ``array_idents`` partition (which also covers declared array
        # names whose element type does not map) is the only other
        # reachable source — ``result`` is reserved, so the usage scan
        # never marks it — and the scalar ``Int`` default stays last
        # (spec §4.8).
        result_lean_type = (
            _declared_result_lean_type(atom.translator_ir)
            or ("List Int" if "result" in array_idents else None)
            or "Int"
        )
        conjuncts.append(
            f"(∀ {binder_list} : Int, ({inv} ∧ ¬ ({cond})) → "
            f"∀ ({result_binder} : {result_lean_type}), "
            f"{result_binder} = ({tail}) → ({ensures_lean}))"
        )
        goal_lean = " ∧\n      ".join(conjuncts)

    theorem_header = (
        f"theorem {_lean_theorem_name(atom.name)} {params_decl}{h_body_param} :\n"
        f"    ({requires_lean}) → ({goal_lean})"
    )
    decl = (
        def_decl +
        _theorem_preamble(atom) +
        f"{theorem_header} := by\n"
        f"{note_block}{body}\n"
    )
    emit_kernel_statement = (
        atom.encoding == "int"
        and atom.external_proof is None
        and finite_field_body is None
        and not is_loop_vc
        and not is_any_group
        and not prop_def
    )
    kernel_statement = (
        f"{def_decl}{theorem_header}" if emit_kernel_statement else None
    )
    return RenderedTheorem(source=decl, kernel_statement=kernel_statement)


def render_theorem(atom: IngestedAtom) -> str:
    """Render a single Lean ``theorem`` declaration for ``atom``."""
    return render_theorem_with_statement(atom).source


def _render_known_witness_delegate(atom: IngestedAtom) -> Optional[str]:
    witness = KNOWN_LEAN_WITNESSES.get(atom.name)
    if witness is None or atom.module_key != witness["module_key"]:
        return None
    metadata = [
        f"z3_check_result={_comment_safe(atom.z3_check_result)}",
        "known_witness_used=true",
    ]
    metadata.extend(_translator_ir_metadata(atom))
    if atom.name == "abs_saturating":
        return (
            f"/-- Auto-generated from mumei atom `{_comment_safe(atom.name)}` "
            f"({' ; '.join(metadata)}). -/\n"
            "theorem abs_saturating_correct (x result : Int)\n"
            "    (h_body : result = MumeiLean.StdMathAbs.absSaturatingResult x) :\n"
            "    (True) → (result ≥ 0) := by\n"
            "  intro _h_req\n"
            "  exact MumeiLean.StdMathAbs.abs_saturating_correct x result h_body\n"
        )
    return None


EXTERNAL_PROOF_NOTE_PREFIX = "-- external_proof: source="


def external_proof_rendered(atom: IngestedAtom) -> bool:
    """True iff the theorem rendered for ``atom`` carries its external proof
    body (spec §13). Dedicated renderers (custom bridge proofs, known-witness
    delegates) ignore ``proof_body_override``; a proof attached to such an
    atom never reaches Lean and must not count as used."""
    if atom.external_proof is None:
        return False
    marker = (
        f"{EXTERNAL_PROOF_NOTE_PREFIX}{atom.external_proof.source} "
        f"sha256={atom.external_proof.script_sha256}"
    )
    return marker in render_theorem(atom)


def uses_generic_fallback_tactic(atom: IngestedAtom) -> bool:
    """True when ``atom``'s proof body is only the generic tactic cascade.

    Atoms handled by a bridge-lemma template (spec §5.11-§5.15) or by a known
    witness delegate render a dedicated proof; the remaining ones fall back to
    ``mumei_arith`` / ``mumei_arith_deep`` and are the automatic tactic search's
    ``build_failure`` stage candidates (spec §12.1).
    """
    if atom.has_custom_bridge_proof:
        return False
    lines = [line for line in render_theorem(atom).splitlines() if line.strip()]
    if not lines:
        return False
    return lines[-1].strip() in {"mumei_arith", "mumei_arith_deep"}


def render_module(
    module_key: str,
    prefix: str,
    atoms: List[IngestedAtom],
    *,
    kernel_statements: Optional[dict[tuple[str, str], str]] = None,
) -> str:
    """Render the full Lean source for a module's worth of atoms."""
    namespace = _module_to_lean_namespace(module_key, prefix)
    import_lines = ["import MumeiLean"]
    open_lines = ["open MumeiLean"]
    if any(
        isinstance(atom.translator_ir, dict)
        and atom.translator_ir.get("obligation_class")
        in (
            OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
            OBLIGATION_CLASS_SMART_CONTRACT_ACCESS_CONTROL,
            OBLIGATION_CLASS_SMART_CONTRACT_CEI,
        )
        for atom in atoms
    ):
        import_lines.append("import MumeiLean.SmartContract")
        open_lines.append("open MumeiLean.SmartContract")
    header = (
        "\n".join(import_lines)
        + "\n\n"
        "/-!\n"
        f"# {namespace}\n\n"
        f"Auto-generated by `scripts/ingest_cert.py` for mumei module "
        f"`{_comment_safe(module_key)}`.\n\n"
        "Do **not** edit this file by hand: it is regenerated on every\n"
        "`bridge.py` invocation. Atoms whose `z3_check_result` is\n"
        "`unknown` in the source `.proof-cert.json` are emitted here as\n"
        "Lean theorem statements that must be discharged by automation;\n"
        "unclosed goals are reported as build failures.\n"
        "-/\n\n"
        f"namespace {namespace}\n\n"
        + "\n".join(open_lines)
        + "\n\n"
    )
    rendered: List[str] = []
    for atom in atoms:
        try:
            rendered_theorem = render_theorem_with_statement(atom)
            rendered.append(rendered_theorem.source)
            if kernel_statements is not None:
                key = (atom.module_key, atom.name)
                if rendered_theorem.kernel_statement is not None:
                    kernel_statements[key] = rendered_theorem.kernel_statement
                else:
                    kernel_statements.pop(key, None)
        except ValueError as exc:
            if kernel_statements is not None:
                kernel_statements.pop((atom.module_key, atom.name), None)
            # A renderer refusing certificate-supplied content (e.g. an
            # ops entry that is not a Lean constructor identifier) must
            # not sink the rest of the module: emit no theorem so the
            # atom is simply never promoted to ``lean_verified``.
            rendered.append(
                f"-- omitted atom `{_comment_safe(atom.name)}`: "
                f"{_comment_safe(exc)}\n"
            )
    body = "\n".join(rendered)
    footer = f"\nend {namespace}\n"
    return header + body + footer


def write_modules(
    atoms: List[IngestedAtom],
    out_dir: Path,
    module_prefix: str,
    *,
    kernel_statements: Optional[dict[tuple[str, str], str]] = None,
) -> List[Path]:
    """Group ``atoms`` by ``module_key`` and write one Lean file each.

    Returns the list of files written.
    """
    by_module: dict[str, List[IngestedAtom]] = {}
    for atom in atoms:
        by_module.setdefault(atom.module_key, []).append(atom)

    written: List[Path] = []
    for module_key, group in sorted(by_module.items()):
        rel = _module_to_path(module_key, module_prefix)
        target = out_dir / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(
            render_module(
                module_key,
                module_prefix,
                group,
                kernel_statements=kernel_statements,
            )
        )
        written.append(target)
    return written


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Translate a mumei .proof-cert.json into Lean theorem sources.",
    )
    parser.add_argument(
        "input",
        type=Path,
        help="Path to a mumei ProofCertificate (.proof-cert.json), "
        "ProofBundle (std-proof-bundle.json), or escalation bundle.",
    )
    parser.add_argument(
        "--bundle",
        action="store_true",
        help="Force interpreting the input as a ProofBundle "
        "(otherwise auto-detected).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("generated"),
        help="Output directory for generated Lean sources "
        "(default: generated/).",
    )
    parser.add_argument(
        "--module-prefix",
        default="Generated",
        help="Top-level Lean module prefix for emitted files "
        "(default: Generated).",
    )
    parser.add_argument(
        "--print-summary",
        action="store_true",
        help="Print a one-line summary instead of the list of written files.",
    )
    parser.add_argument(
        "--external-proofs",
        type=Path,
        default=None,
        metavar="PATH",
        help="JSON file of caller-supplied tactic scripts / witness lemmas "
        "injected as proof bodies (docs/LEAN_TRANSLATOR_SPEC.md §13).",
    )
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if not args.input.exists():
        print(f"error: input file does not exist: {args.input}", file=sys.stderr)
        return 2

    payload = json.loads(args.input.read_text())
    if args.bundle and "modules" not in payload:
        print("error: --bundle was specified but input has no 'modules' field",
              file=sys.stderr)
        return 2

    try:
        atoms = collect_unknown_atoms(payload)
    except ValueError as exc:
        print(f"error: cannot consume certificate: {exc}", file=sys.stderr)
        return 2
    if args.external_proofs is not None:
        external_proofs = load_external_proofs(args.external_proofs)
        applied = apply_external_proofs(
            atoms, external_proofs, renders_override=external_proof_rendered
        )
        for name, reason in sorted(applied.rejections.items()):
            print(f"warning: external proof for {name} rejected: {reason}", file=sys.stderr)
        for proof in applied.unmatched(external_proofs):
            print(
                f"warning: external proof for {proof.atom} matched no collected atom",
                file=sys.stderr,
            )
    written = write_modules(atoms, args.out, args.module_prefix)

    if args.print_summary:
        print(
            f"ingest: {len(atoms)} unknown atoms across "
            f"{len(written)} module(s) written to {args.out}"
        )
    else:
        for path in written:
            print(path)
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
