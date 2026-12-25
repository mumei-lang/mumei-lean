"""Emit a mumei-compatible ``.lean-cert.json`` from a Lean build run.

This script is the *export* side of the mumei ↔ mumei-lean bridge. It
consumes:

* a copy of the original mumei ``.proof-cert.json`` (so we can preserve
  ``content_hash``, ``proof_hash``, ``dependencies``, ``effects``,
  ``requires``, and ``ensures`` for every atom), and
* the textual output of ``lake build`` plus the list of theorem names
  emitted by ``ingest_cert.py``.

It produces a JSON file matching the mumei ``ProofCertificate`` schema
(see ``mumei-lang/mumei`` ``mumei-core/src/proof_cert.rs``) where:

* atoms whose Lean theorem proved cleanly get ``z3_check_result =
  "lean_verified"`` and ``status = "verified"``;
* atoms that still fail get the original mumei record passed through
  unchanged;
* a top-level ``lean_version`` field is added alongside the existing
  ``mumei_version`` to record the Lean toolchain used.

The mumei resolver (``resolver.rs::verify_import_certificate``)
currently treats anything other than ``"unsat"`` as unproven, so the
new ``"lean_verified"`` value is forward-compatible: future mumei
versions can opt in to recognising it without breaking older ones.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Tuple

try:
    from .proofcert import Z3CheckResult, VerificationStatus
    from .evidence_generation import ensure_evidence_generation_consumable
    from .ingest_cert import _is_unknown_candidate_dict, is_dual_check_candidate
    from .known_witnesses import (
        KNOWN_LEAN_WITNESSES,
        known_atom_from_generated_theorem,
        known_witness_proof_path,
    )
except ImportError:  # pragma: no cover - direct ``python scripts/export_cert.py``
    from proofcert import Z3CheckResult, VerificationStatus  # type: ignore
    from evidence_generation import (  # type: ignore
        ensure_evidence_generation_consumable,
    )
    from ingest_cert import (  # type: ignore
        _is_unknown_candidate_dict,
        is_dual_check_candidate,
    )
    from known_witnesses import (  # type: ignore
        KNOWN_LEAN_WITNESSES,
        known_atom_from_generated_theorem,
        known_witness_proof_path,
    )

LEAN_CERT_SCHEMA_VERSION = "1.0-lean"
LEAN_VERIFIED = "lean_verified"
TRANSLATOR_VERSION = "mumei-lean-translator-ir-v2"
BRIDGE_LEMMA_HASH = "849a80d4e0bbf5ffaa418b0bb2252d8adaee550d84f707ebacb251883de56136"
MANUAL_LEMMA_REQUIRED = "manual_lemma_required"

# Lake's ``sorry`` warning lines look like::
#   warning: declaration uses 'sorry'
# preceded by a header line that names the file/decl. We treat *any*
# such warning as a hard failure for the corresponding theorem.
_SORRY_RE = re.compile(r"declaration uses 'sorry'")
# Lake compile-error diagnostics look like::
#   Generated/Foo.lean:42:7: error: <message>
# Any ``error:`` diagnostic in a generated theorem is treated as a
# failure for that theorem (the proof did not type-check).
_ERROR_RE = re.compile(r":\s*error:\s")
# Current Lake prints the location *after* the severity::
#   error: ./././generated/Generated/Foo.lean:42:7: <message>
# Summary lines such as ``error: build failed`` / ``error: Lean exited
# with code 1`` carry no location and are deliberately not matched (they
# are covered by the non-zero exit code handling in ``bridge.py``).
_LAKE_ERROR_RE = re.compile(r"(?:^|\s)error:\s+[^\s:]+\.lean:\d+:\d+:")
# Lake prefixes every diagnostic line with the originating source
# file, e.g. ``Generated/Std/Math.lean:12:0: warning: ...``.
_FILE_PREFIX_RE = re.compile(r"(?:^|\s)([^\s:]+\.lean):(\d+):(\d+):")
# Body-semantics ``def <atom>Result`` blocks emitted by
# ``ingest_cert.render_theorem`` precede their owning ``theorem``. When
# Lean reports an error inside the ``def`` (e.g. a type mismatch in the
# translated body), the backward walk needs to recognise it so the
# failure can be attributed to the originating atom rather than
# triggering the unattributable-failure fallback.
_DEF_RESULT_RE = re.compile(r"\bdef\s+([A-Za-z_][A-Za-z0-9_]*)Result\b")


def _is_failure_diagnostic(line: str) -> bool:
    return bool(
        _SORRY_RE.search(line)
        or _ERROR_RE.search(line)
        or _LAKE_ERROR_RE.search(line)
    )


def _camel_to_snake(name: str) -> str:
    """Convert ``absSaturatingAuto`` back to ``abs_saturating_auto``.

    Mirrors ``ingest_cert._atom_result_name``'s snake_case → camelCase
    transform so we can attribute errors emitted inside a generated
    ``def <atom>Result`` block to the originating atom name.
    """
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


def _diagnostic_location(line: str) -> Tuple[Optional[str], Optional[int]]:
    match = _FILE_PREFIX_RE.search(line)
    if match is None:
        return None, None
    return match.group(1), int(match.group(2))


def _name_from_attribution(raw_name: str, from_def: bool) -> str:
    generated_atom = known_atom_from_generated_theorem(raw_name)
    if generated_atom is not None:
        return generated_atom
    raw_name = raw_name.rsplit(".", 1)[-1]
    if from_def:
        return _camel_to_snake(raw_name)
    if raw_name.endswith("_correct"):
        return raw_name[: -len("_correct")]
    return raw_name


def _attribution_in_text(lines: List[str], start_idx: int) -> Optional[str]:
    for j in range(start_idx, max(-1, start_idx - 40), -1):
        theorem = re.search(
            r"theorem\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)",
            lines[j],
        )
        if theorem:
            return _name_from_attribution(theorem.group(1), from_def=False)
        result_def = _DEF_RESULT_RE.search(lines[j])
        if result_def:
            return _name_from_attribution(result_def.group(1), from_def=True)
    return None


def _source_path_candidates(
    file_path: str,
    source_root: Optional[Path],
) -> List[Path]:
    raw = Path(file_path)
    candidates: List[Path] = []
    if source_root is not None and not raw.is_absolute():
        candidates.append(source_root / raw)
    candidates.append(raw)
    normalised = Path(file_path.replace("./", ""))
    if normalised != raw:
        if source_root is not None and not normalised.is_absolute():
            candidates.append(source_root / normalised)
        candidates.append(normalised)
    return candidates


def _source_attribution(
    file_path: Optional[str],
    line_no: Optional[int],
    source_root: Optional[Path],
) -> Optional[str]:
    if file_path is None or line_no is None:
        return None
    for candidate in _source_path_candidates(file_path, source_root):
        if not candidate.exists():
            continue
        source_lines = candidate.read_text().splitlines()
        if not source_lines:
            return None
        start_idx = min(max(line_no - 1, 0), len(source_lines) - 1)
        return _attribution_in_text(source_lines, start_idx)
    return None


def _diagnostic_attribution(
    lines: List[str],
    idx: int,
    source_root: Optional[Path],
) -> Tuple[Optional[str], Optional[str]]:
    file_path, line_no = _diagnostic_location(lines[idx])
    source_name = _source_attribution(file_path, line_no, source_root)
    if source_name is not None:
        return file_path, source_name

    log_name = _attribution_in_text(lines, idx)
    if log_name is not None:
        for j in range(idx, max(-1, idx - 40), -1):
            if file_path is None:
                file_path, _line_no = _diagnostic_location(lines[j])
            if file_path is not None:
                break
        return file_path, log_name
    return file_path, None


def _failed_theorem_attributions(
    build_output: str,
    source_root: Optional[Path] = None,
) -> List[Tuple[Optional[str], str]]:
    """Return ``(file_path, theorem_name)`` for every attributable failure.

    ``file_path`` is the Lake diagnostic file (relative to the repo
    root) when present, otherwise ``None``. ``theorem_name`` is the
    de-suffixed atom name (i.e. ``inc`` for ``theorem inc_correct``).
    Use this when callers need to disambiguate same-named atoms across
    multiple input certificates by their originating Lean source file.
    """
    failures: List[Tuple[Optional[str], str]] = []
    seen: set = set()
    lines = build_output.splitlines()
    for idx, line in enumerate(lines):
        if not _is_failure_diagnostic(line):
            continue
        file_path, attribution = _diagnostic_attribution(lines, idx, source_root)
        if attribution is None:
            continue
        key = (file_path, attribution)
        if key in seen:
            continue
        seen.add(key)
        failures.append(key)
    return failures


FAILURE_KIND_SORRY = "sorry"
FAILURE_KIND_UNSOLVED_GOALS = "unsolved_goals"
FAILURE_KIND_TYPE_MISMATCH = "type_mismatch"
FAILURE_KIND_IMPORT_ERROR = "import_error"
FAILURE_KIND_UNKNOWN_IDENTIFIER = "unknown_identifier"
FAILURE_KIND_OTHER = "other_error"

# Ordered: the first matching pattern wins. Messages are the text after
# ``error:`` / ``warning:`` on the diagnostic line only.
_FAILURE_KIND_PATTERNS: Tuple[Tuple[str, "re.Pattern[str]"], ...] = (
    (FAILURE_KIND_SORRY, _SORRY_RE),
    (FAILURE_KIND_UNSOLVED_GOALS, re.compile(r"\bunsolved goals\b")),
    (
        FAILURE_KIND_TYPE_MISMATCH,
        re.compile(
            r"\btype mismatch\b|\bapplication type mismatch\b|"
            r"\bfailed to synthesize\b|\bhas type\b.*\bbut is expected to have type\b"
        ),
    ),
    (
        FAILURE_KIND_IMPORT_ERROR,
        re.compile(
            r"\bunknown module prefix\b|\bunknown package\b|\bbad import\b|"
            r"\bobject file .* does not exist\b|\bcould not resolve import\b|"
            r"\bunknown module\b|\bimport .* failed\b|\bno such file or directory\b"
        ),
    ),
    (
        FAILURE_KIND_UNKNOWN_IDENTIFIER,
        re.compile(r"\bunknown (?:identifier|constant|tactic)\b"),
    ),
)
_DIAGNOSTIC_MESSAGE_RE = re.compile(
    r"\b(?:error|warning):\s*(?:[^\s:]+\.lean:\d+:\d+:\s*)?(?P<message>.*)$"
)


def classify_failure_kind(message: str) -> str:
    """Map one Lake diagnostic message onto a stable failure kind."""
    for kind, pattern in _FAILURE_KIND_PATTERNS:
        if pattern.search(message):
            return kind
    return FAILURE_KIND_OTHER


def _diagnostic_message(line: str) -> str:
    match = _DIAGNOSTIC_MESSAGE_RE.search(line)
    return (match.group("message") if match else line).strip()


def structured_build_failures(
    build_output: str,
    source_root: Optional[Path] = None,
) -> List[dict]:
    """Atom-level, deterministic view of every ``sorry`` / ``error:`` diagnostic.

    Each entry is ``{"atom", "file", "line", "column", "kind", "message"}``
    where ``atom`` is the de-suffixed atom name from the same attribution
    walk as :func:`_failed_theorem_attributions` (``None`` when the
    diagnostic is file-level, e.g. an ``import_error`` before the first
    theorem). ``kind`` is one of the ``FAILURE_KIND_*`` constants. Entries
    are de-duplicated and sorted by ``(file, line, column, atom, kind,
    message)`` so identical logs always yield identical JSON.
    """
    entries: List[dict] = []
    seen: set = set()
    lines = build_output.splitlines()
    for idx, line in enumerate(lines):
        if not _is_failure_diagnostic(line):
            continue
        file_path, line_no = _diagnostic_location(line)
        column: Optional[int] = None
        match = _FILE_PREFIX_RE.search(line)
        if match is not None:
            column = int(match.group(3))
        _attr_file, atom = _diagnostic_attribution(lines, idx, source_root)
        message = _diagnostic_message(line)
        entry = {
            "atom": atom,
            "file": file_path,
            "line": line_no,
            "column": column,
            "kind": classify_failure_kind(message),
            "message": message,
        }
        key = tuple(entry.values())
        if key in seen:
            continue
        seen.add(key)
        entries.append(entry)
    entries.sort(
        key=lambda e: (
            e["file"] or "",
            e["line"] if e["line"] is not None else -1,
            e["column"] if e["column"] is not None else -1,
            e["atom"] or "",
            e["kind"],
            e["message"],
        )
    )
    return entries


def build_failure_report(
    build_output: str,
    source_root: Optional[Path] = None,
) -> dict:
    """``{"schema": ..., "failures": [...], "unattributed": [...]}`` for a log.

    ``failures`` holds atom-attributed entries; ``unattributed`` holds the
    file-level ones (``atom`` is ``None``) that make the whole build
    unsafe to promote (see :func:`_has_unattributable_failures`).
    """
    entries = structured_build_failures(build_output, source_root)
    return {
        "schema": "mumei-lean-build-failures-v1",
        "failures": [e for e in entries if e["atom"] is not None],
        "unattributed": [e for e in entries if e["atom"] is None],
    }


def _failed_theorem_names(build_output: str) -> List[str]:
    """Extract theorem names that failed to prove cleanly.

    Two failure modes are recognised:

    * ``warning: declaration uses 'sorry'`` — the proof body still
      contains ``sorry``;
    * ``error: ...`` — the generated theorem did not type-check
      (e.g. because the contract translator emitted a partial /
      unsupported expression).

    For each failure line we walk backwards a few lines to find the
    most recent ``theorem <name>`` reference and attribute the failure
    to that atom. This keeps `lake build` exit-code information out of
    the picture: even when ``rc == 0`` (e.g. errors were demoted to
    warnings), any unproven theorem we can attribute is recorded.

    Multi-payload callers that need to disambiguate same-named atoms
    across different generated source files should use
    :func:`_failed_theorem_attributions` directly.
    """
    failures: List[str] = []
    for _file_path, name in _failed_theorem_attributions(build_output):
        if name not in failures:
            failures.append(name)
    return failures


def _has_unattributable_failures(
    build_output: str,
    source_root: Optional[Path] = None,
) -> bool:
    """Return True iff ``build_output`` contains an ``error:`` /
    ``sorry`` diagnostic that cannot be attributed to a specific
    theorem.

    File-level errors (e.g. a failing ``import MumeiLean`` at the top
    of a generated file) appear before any ``theorem`` declaration, so
    the attribution pass cannot pin them to an atom. Callers should
    treat *all* lifted atoms in the affected build as failed when this
    returns ``True`` to avoid silently marking them ``lean_verified``.
    """
    lines = build_output.splitlines()
    for idx, line in enumerate(lines):
        if not _is_failure_diagnostic(line):
            continue
        _file_path, attribution = _diagnostic_attribution(lines, idx, source_root)
        if attribution is None:
            return True
    return False


def _translator_contract_current(atom: dict) -> bool:
    # Absent identifiers are stale, matching the Rust-side
    # `lean_certificate_metadata_is_current` which compares the
    # (possibly empty) fields against the compiled-in constants.
    return (
        atom.get("translator_version") == TRANSLATOR_VERSION
        and atom.get("bridge_lemma_hash") == BRIDGE_LEMMA_HASH
    )


def _lean_result_contract_current(metadata: Optional[dict]) -> bool:
    if metadata is None:
        return True
    return (
        metadata.get("translator_version") == TRANSLATOR_VERSION
        and metadata.get("bridge_lemma_hash") == BRIDGE_LEMMA_HASH
    )


def _unknown_lean_candidate(atom: dict) -> bool:
    return _is_unknown_candidate_dict(atom)


def _dual_check_candidate(atom: dict) -> bool:
    return is_dual_check_candidate(atom)


def _dual_check_audit_passed(metadata: Optional[dict]) -> bool:
    return (
        isinstance(metadata, dict)
        and metadata.get("axiom_audit") == "passed"
        and isinstance(metadata.get("kernel_axioms"), list)
    )


def _dual_check_passed(
    translator_version: object,
    bridge_lemma_hash: object,
    metadata: Optional[dict],
) -> bool:
    return (
        isinstance(metadata, dict)
        and translator_version == TRANSLATOR_VERSION
        and bridge_lemma_hash == BRIDGE_LEMMA_HASH
        and _lean_result_contract_current(metadata)
        and metadata.get("status") == LEAN_VERIFIED
        and _dual_check_audit_passed(metadata)
    )


def _normalise_atom_names(names: Iterable[str]) -> set:
    out: set = set()
    for name in names:
        text = str(name).strip()
        if not text:
            continue
        out.add(_name_from_attribution(text, from_def=False))
    return out


def _apply_known_witness_metadata(name: str, metadata: dict) -> dict:
    witness = KNOWN_LEAN_WITNESSES.get(name)
    if witness is None:
        return metadata
    metadata.setdefault("known_witness_used", True)
    metadata.setdefault("lean_module", witness["module"])
    metadata.setdefault("lean_theorem_name", witness["theorem"])
    metadata.setdefault("theorem_name", witness["theorem"])
    metadata.setdefault("proof_path", known_witness_proof_path(name))
    return metadata


def _atom_proved(
    atom: dict,
    failed: Iterable[str],
    proved: Iterable[str],
    known_witness_override: Iterable[str] = (),
    metadata: Optional[dict] = None,
    dual_check: bool = False,
) -> bool:
    """Return True iff ``atom`` was successfully proved on the Lean side.

    ``proved`` lists atoms the caller knows to have been emitted as Lean
    theorems by ``ingest_cert.py``; an atom that was *not* emitted is
    left unchanged (returns False).
    """
    name = atom.get("name")
    known_witness = name in known_witness_override
    if not known_witness and name not in proved:
        return False
    if not _unknown_lean_candidate(atom) and not (
        dual_check and _dual_check_candidate(atom)
    ):
        return False
    if isinstance(metadata, dict) and not known_witness:
        status = str(metadata.get("status", ""))
        if metadata.get("manual_lemma_reason") or status in {
            MANUAL_LEMMA_REQUIRED,
            "partial_translation",
            "stale_translator",
        }:
            return False
    if not _translator_contract_current(atom):
        return False
    if not _lean_result_contract_current(metadata):
        return False
    if metadata is not None and "axiom_audit" in metadata and metadata["axiom_audit"] != "passed":
        return False
    if dual_check and not _dual_check_audit_passed(metadata):
        return False
    source_reason = atom.get("manual_lemma_reason")
    if source_reason and not known_witness:
        if not _manual_lemma_reason_superseded(str(source_reason), metadata):
            return False
    return known_witness or name not in failed


def _manual_lemma_reason_superseded(reason: str, metadata: Optional[dict]) -> bool:
    """True when verified bridge metadata records that ``reason`` (a faithful
    statement the template catalog could not discharge) was closed by an
    external proof (spec §13) or the tactic search (spec §12.4).

    Only an explicit ``supersedes_manual_lemma_reason`` equal to the source
    reason counts; a metadata entry that merely omits the reason does not.
    """
    if not isinstance(metadata, dict):
        return False
    if str(metadata.get("status", "")) != LEAN_VERIFIED:
        return False
    for key in ("external_proof", "tactic_search"):
        provenance = metadata.get(key)
        if isinstance(provenance, dict) and (
            provenance.get("supersedes_manual_lemma_reason") == reason
        ):
            return True
    return False


def _metadata_for_atom(
    atom: dict,
    status: str,
    atom_metadata: Optional[Dict[str, dict]],
) -> dict:
    name = str(atom.get("name", "atom"))
    metadata = dict((atom_metadata or {}).get(name, {}))
    metadata.setdefault("theorem_name", f"{name}_correct")
    metadata.setdefault("translator_version", TRANSLATOR_VERSION)
    metadata.setdefault("bridge_lemma_hash", BRIDGE_LEMMA_HASH)
    metadata.setdefault("proof_path", "")
    metadata.setdefault("diagnostics", [])
    if atom.get("z3_result_class"):
        metadata.setdefault("z3_result_class", atom.get("z3_result_class"))
    if atom.get("escalation_reason"):
        metadata.setdefault("escalation_reason", atom.get("escalation_reason"))
    if atom.get("logic_fragment_tags"):
        metadata.setdefault("logic_fragment_tags", atom.get("logic_fragment_tags"))
    if atom.get("unknown_obligation_domain"):
        metadata.setdefault(
            "unknown_obligation_domain",
            atom.get("unknown_obligation_domain"),
        )
    elif isinstance(metadata.get("logic_fragment_tags"), list):
        tags = {
            str(tag)
            for tag in metadata.get("logic_fragment_tags", [])
        }
        if "smart_contract" in tags:
            metadata.setdefault("unknown_obligation_domain", "smart_contract")
        elif "rtgs" in tags:
            metadata.setdefault("unknown_obligation_domain", "rtgs")
    if not metadata.get("escalation_reason"):
        if metadata.get("unknown_obligation_domain") == "smart_contract":
            metadata["escalation_reason"] = "sc"
        elif metadata.get("unknown_obligation_domain") == "rtgs":
            metadata["escalation_reason"] = "rtgs"
    if atom.get("manual_lemma_reason"):
        metadata.setdefault("manual_lemma_reason", atom.get("manual_lemma_reason"))
    metadata["status"] = status
    if status == LEAN_VERIFIED:
        metadata = _apply_known_witness_metadata(name, metadata)
    if metadata.get("known_witness_used") or metadata.get("kernel_statement") is None:
        metadata.pop("kernel_statement", None)
    return metadata


def _upgrade_atom_list(
    atoms: Iterable[dict],
    proved_set: set,
    failed_set: set,
    atom_metadata: Optional[Dict[str, dict]],
    known_witness_override: Optional[set] = None,
    dual_check: bool = False,
) -> Tuple[bool, bool]:
    mutated_any = False
    upgraded_any = False
    known_witness_override = known_witness_override or set()
    for atom in atoms:
        if not isinstance(atom, dict):
            continue
        name = atom.get("name")
        metadata = (atom_metadata or {}).get(str(name))
        dual_candidate = dual_check and _dual_check_candidate(atom)
        proved = _atom_proved(
            atom,
            failed_set,
            proved_set,
            known_witness_override,
            metadata,
            dual_check=dual_candidate,
        )
        if proved:
            if dual_candidate:
                atom["lean_dual_check"] = _metadata_for_atom(
                    atom,
                    LEAN_VERIFIED,
                    atom_metadata,
                )
                mutated_any = True
                continue
            atom["z3_check_result"] = LEAN_VERIFIED
            atom["status"] = VerificationStatus.VERIFIED.value
            atom["translator_version"] = TRANSLATOR_VERSION
            atom["bridge_lemma_hash"] = BRIDGE_LEMMA_HASH
            metadata = _metadata_for_atom(
                atom,
                LEAN_VERIFIED,
                atom_metadata,
            )
            atom["lean_metadata"] = metadata
            atom["lean_result_metadata"] = metadata
            if metadata.get("unknown_obligation_domain"):
                atom["unknown_obligation_domain"] = metadata[
                    "unknown_obligation_domain"
                ]
            if metadata.get("escalation_reason"):
                atom["escalation_reason"] = metadata["escalation_reason"]
            mutated_any = True
            upgraded_any = True
        elif dual_candidate or (
            metadata is not None and _unknown_lean_candidate(atom)
        ):
            status = str(
                metadata.get("status", MANUAL_LEMMA_REQUIRED)
                if metadata is not None
                else MANUAL_LEMMA_REQUIRED
            )
            if not _translator_contract_current(atom) or (
                metadata is not None
                and not _lean_result_contract_current(metadata)
            ):
                status = "stale_translator"
            elif dual_candidate and name in failed_set:
                status = "failed"
            elif (
                dual_candidate
                and status == MANUAL_LEMMA_REQUIRED
                and not atom.get("manual_lemma_reason")
            ):
                status = "failed"
            elif (
                dual_candidate
                and status == LEAN_VERIFIED
                and not _dual_check_audit_passed(metadata)
            ):
                status = "failed"
            metadata = _metadata_for_atom(
                atom,
                status,
                atom_metadata,
            )
            if dual_candidate:
                atom["lean_dual_check"] = metadata
                mutated_any = True
                continue
            atom["lean_metadata"] = metadata
            atom["lean_result_metadata"] = metadata
            if metadata.get("unknown_obligation_domain"):
                atom["unknown_obligation_domain"] = metadata[
                    "unknown_obligation_domain"
                ]
            if metadata.get("escalation_reason"):
                atom["escalation_reason"] = metadata["escalation_reason"]
    return mutated_any, upgraded_any


def _upgrade_single_certificate(
    cert: dict,
    proved_set: set,
    failed_set: set,
    atom_metadata: Optional[Dict[str, dict]] = None,
    known_witness_override: Optional[set] = None,
    dual_check: bool = False,
) -> bool:
    """Mutate a single per-module certificate in place.

    Returns ``True`` iff at least one atom was upgraded.
    """
    mutated_any, upgraded_any = _upgrade_atom_list(
        cert.get("atoms", []),
        proved_set,
        failed_set,
        atom_metadata,
        known_witness_override,
        dual_check,
    )

    if mutated_any:
        # The mumei certificate_hash is computed over the canonical
        # serialisation; once we mutate atoms it is no longer valid,
        # and the upstream resolver only checks per-atom content
        # hashes, so we drop it explicitly to avoid stale metadata.
        cert.pop("certificate_hash", None)
    if upgraded_any:
        # ``all_verified`` flips to true iff every atom is ``trusted``,
        # ``unsat`` or ``lean_verified``, and its spec is satisfiable
        # (or has no satisfiability result), with at least one atom present.
        atoms = cert.get("atoms", [])
        if atoms:
            cert["all_verified"] = all(
                (
                    a.get("status") == "trusted"
                    or a.get("z3_check_result") in {"unsat", LEAN_VERIFIED}
                )
                and (
                    not isinstance(a.get("spec_validation_result"), dict)
                    or a["spec_validation_result"].get("is_satisfiable", True)
                    is not False
                )
                for a in atoms
                if isinstance(a, dict)
            )
    return upgraded_any


def upgrade_certificate(
    cert: dict,
    proved_atoms: Iterable[str],
    failed_atoms: Iterable[str],
    lean_version: str,
    atom_metadata: Optional[Dict[str, dict]] = None,
    harness_contract: Optional[Dict[str, Any]] = None,
    known_witness_override: Optional[Iterable[str]] = None,
    dual_check: bool = False,
    *,
    lean_toolchain: str | None = "",
) -> dict:
    """Return a new certificate dict with successful Lean proofs marked.

    The input ``cert`` is *not* mutated. Atoms whose proof succeeded
    have their ``z3_check_result`` set to ``"lean_verified"`` and
    ``status`` set to ``"verified"``; everything else is preserved
    verbatim.

    Both per-module ``ProofCertificate`` and ``ProofBundle`` envelopes
    are accepted: bundles are detected by the presence of a ``modules``
    dict, and each nested certificate is upgraded independently.

    An empty toolchain retains the legacy field layout; None explicitly
    records that the producer did not verify a toolchain pin.

    Export is semantic-sensitive evidence production: the input certificate
    must carry exact ``mumei.evidence-generation/v1`` metadata for every atom.
    Legacy absence is unknown-generation evidence and is never promoted or
    copied into a new Lean evidence artifact as though it were default-mode
    evidence.
    """
    ensure_evidence_generation_consumable(
        cert,
        require_metadata=True,
        input_name="Lean certificate export",
    )
    proved_set = _normalise_atom_names(proved_atoms)
    failed_set = _normalise_atom_names(failed_atoms)
    known_witness_set = _normalise_atom_names(known_witness_override or [])
    out = json.loads(json.dumps(cert))  # deep copy via JSON round-trip

    if isinstance(out.get("modules"), dict):
        # ProofBundle: recurse into each per-module certificate.
        dual_atoms = [
            atom
            for nested in out["modules"].values()
            if isinstance(nested, dict)
            for atom in nested.get("atoms", [])
            if isinstance(atom, dict)
        ]
        for nested in out["modules"].values():
            if isinstance(nested, dict):
                _upgrade_single_certificate(
                    nested,
                    proved_set,
                    failed_set,
                    atom_metadata,
                    known_witness_set,
                    dual_check,
                )
        if dual_check:
            if any(_dual_check_candidate(atom) for atom in dual_atoms):
                out.pop("certificate_hash", None)
            out.setdefault("summary", {}).update(
                _dual_check_summary(dual_atoms)
            )
    elif isinstance(out.get("candidates"), list):
        mutated_any, upgraded_any = _upgrade_atom_list(
            out["candidates"],
            proved_set,
            failed_set,
            atom_metadata,
            known_witness_set,
            dual_check,
        )
        if upgraded_any:
            out.setdefault("summary", {})["lean_verified"] = sum(
                1
                for atom in out["candidates"]
                if isinstance(atom, dict)
                and atom.get("z3_check_result") == Z3CheckResult.LEAN_VERIFIED.value
            )
        if dual_check:
            if mutated_any:
                out.pop("certificate_hash", None)
            out.setdefault("summary", {}).update(
                _dual_check_summary(out["candidates"])
            )
    else:
        _upgrade_single_certificate(
            out,
            proved_set,
            failed_set,
            atom_metadata,
            known_witness_set,
            dual_check,
        )

    out["lean_version"] = lean_version
    if lean_toolchain != "":
        out["lean_toolchain"] = lean_toolchain
    else:
        out.pop("lean_toolchain", None)
    out["lean_cert_schema_version"] = LEAN_CERT_SCHEMA_VERSION
    if harness_contract is not None:
        # The vendored proof-cert schema (and mumei's ``ProofCertificate``
        # model) declare ``harness_contract`` as ``string|null``; emit the
        # contract as a canonical JSON string so emitted certificates
        # validate and parse on the mumei side.
        out["harness_contract"] = json.dumps(
            harness_contract, sort_keys=True
        )
    return out


def _dual_check_summary(atoms: Iterable[dict]) -> dict[str, int]:
    candidates = [
        atom for atom in atoms if isinstance(atom, dict) and _dual_check_candidate(atom)
    ]
    passed = sum(
        1
        for atom in candidates
        if _dual_check_passed(
            atom.get("translator_version"),
            atom.get("bridge_lemma_hash"),
            atom.get("lean_dual_check"),
        )
    )
    return {"dual_checked": len(candidates), "dual_check_passed": passed}


def _read_text_or_die(path: Path) -> str:
    if not path.exists():
        print(f"error: file does not exist: {path}", file=sys.stderr)
        raise SystemExit(2)
    return path.read_text()


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Emit a mumei-compatible .lean-cert.json from a lake build run."
        ),
    )
    parser.add_argument(
        "--input-cert",
        type=Path,
        required=True,
        help="Path to the original mumei .proof-cert.json this run is "
        "augmenting.",
    )
    parser.add_argument(
        "--build-log",
        type=Path,
        required=True,
        help="Path to a captured `lake build` stdout/stderr log.",
    )
    parser.add_argument(
        "--proved-atoms",
        type=Path,
        required=True,
        help="Path to a newline-delimited file of atom names that were "
        "emitted as Lean theorems by ingest_cert.py.",
    )
    parser.add_argument(
        "--lean-version",
        default="unknown",
        help="Lean toolchain version string to embed in the output.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        required=True,
        help="Where to write the resulting .lean-cert.json.",
    )
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    cert: Dict[str, Any] = json.loads(_read_text_or_die(args.input_cert))
    build_log = _read_text_or_die(args.build_log)
    proved = [
        line.strip() for line in args.proved_atoms.read_text().splitlines()
        if line.strip()
    ]
    failed = _failed_theorem_names(build_log)
    if not build_log.strip():
        # A ``lake build`` invocation — even a fully successful one —
        # always prints progress lines; an empty log means no build ran,
        # so nothing on the proved list can be trusted.
        print(
            "warning: build log is empty; no evidence `lake build` ran. "
            "Treating all listed atoms as failed.",
            file=sys.stderr,
        )
        failed = list({*failed, *proved})
    if _has_unattributable_failures(build_log):
        # File-level failures (e.g. a failing ``import``) cannot be
        # attributed to a specific theorem; fall back to marking every
        # lifted atom as failed so we never emit a false
        # ``lean_verified`` certification.
        print(
            "warning: build log contains failures that could not be "
            "attributed to a specific theorem; treating all lifted "
            "atoms as failed.",
            file=sys.stderr,
        )
        failed = list({*failed, *proved})

    try:
        upgraded = upgrade_certificate(
            cert=cert,
            proved_atoms=proved,
            failed_atoms=failed,
            lean_version=args.lean_version,
        )
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(upgraded, indent=2, ensure_ascii=False) + "\n")
    print(f"wrote {args.out} ({len(upgraded.get('atoms', []))} atoms; "
          f"{sum(1 for a in upgraded.get('atoms', []) if a.get('z3_check_result') == LEAN_VERIFIED)} "
          f"lean_verified, {len(failed)} failed)")
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
