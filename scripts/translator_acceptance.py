"""Replayable translator evidence and acceptance-surface evaluation.

This module fixes the Horizon-1 machine-readable boundary between four
independent facts that are easy to confuse:

* the Lean kernel accepted a generated theorem;
* the generated theorem is semantically the same obligation as the Mumei input;
* the translator and bridge-lemma inventory are current;
* an agent supplied proof text as a candidate.

None of these facts implies another one. In particular, this module never
infers production translator correctness from a successful ``lake build``.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Mapping, Optional

try:
    from .expr_translator import BRIDGE_LEMMA_HASH, TRANSLATOR_VERSION
    from .external_proof import AI_GENERATED_PROOF
    from .ingest_cert import IngestedAtom, _lean_theorem_name, module_to_path, render_theorem
    from .semantic_anchor import (
        ANCHOR_BOUNDARY,
        CANONICAL_HASH_ALGORITHM,
        CANONICAL_HASH_SCOPE,
        evaluate_anchor,
    )
except ImportError:  # pragma: no cover - direct ``python scripts/...`` use
    from expr_translator import BRIDGE_LEMMA_HASH, TRANSLATOR_VERSION  # type: ignore
    from external_proof import AI_GENERATED_PROOF  # type: ignore
    from ingest_cert import (  # type: ignore
        IngestedAtom,
        _lean_theorem_name,
        module_to_path,
        render_theorem,
    )
    from semantic_anchor import (  # type: ignore
        ANCHOR_BOUNDARY,
        CANONICAL_HASH_ALGORITHM,
        CANONICAL_HASH_SCOPE,
        evaluate_anchor,
    )

REPLAY_EVIDENCE_SCHEMA = "mumei-lean.translator-replay-evidence/v1"
ACCEPTANCE_REPORT_SCHEMA = "mumei-lean.translator-acceptance-report/v1"
BRIDGE_INVENTORY_SCHEMA = "mumei-lean.bridge-inventory/v1"
DIGEST_ALGORITHM = "sha256-canonical-json-v1"

REPLAY_BOUNDARY = (
    "translator input/output replay evidence only; kernel acceptance, semantic "
    "equivalence, translator freshness, axiom audit status, and proof origin are "
    "independent dimensions. This artifact never claims production translator "
    "correctness or semantic preservation unless explicit semantic evidence is present."
)

ACCEPTANCE_BOUNDARY = (
    "acceptance-surface classification only; certificate promotion is reported "
    "separately from production translator correctness. Agent-generated proof text "
    "is always candidate input until deterministic kernel, translator, replay, and "
    "axiom-audit gates pass; no semantic-equivalence claim is inferred from those gates."
)

INVENTORY_BOUNDARY = (
    "versioned bridge-inventory metadata for the bounded-integer arithmetic domain; "
    "kernel-checked helper lemmas do not establish production translator correctness, "
    "semantic preservation, soundness of unrelated fragments, or proof adequacy."
)

KERNEL_STATUSES = {"passed", "failed", "not_run", "error"}
AXIOM_AUDIT_STATUSES = {"passed", "rejected", "error", "not_run"}
SEMANTIC_EQUIVALENCE_STATUSES = {
    "established",
    "not_established",
    "outside_scope",
    "stale",
}
SEMANTIC_CORRESPONDENCE_STATUSES = {"established", "not_established", "outside_scope", "stale"}
CANONICAL_REFERENCE_KEYS = {
    "hash",
    "hash_algorithm",
    "hash_scope",
    "atom_content_hash",
    "surface",
    "warnings",
    "canonical",
}
ANCHOR_KEYS = {
    "fragment",
    "checker",
    "status",
    "canonical_contract_hash",
    "reference_proposition_sha256",
    "theorem_proposition_sha256",
    "bridge_inventory",
    "checks",
    "unsupported_features",
    "boundary",
}
PROOF_ORIGIN_KINDS = {
    "deterministic_bridge",
    "tactic_search",
    "agent_generated_candidate",
    "external_candidate",
    "manual",
    "unknown",
}

_EVIDENCE_TOP_KEYS = {"schema", "boundary", "translator", "pairs", "omitted"}
_TRANSLATOR_KEYS = {"translator_version", "bridge_lemma_hash", "bridge_inventories"}
_PAIR_KEYS = {
    "pair_id",
    "atom",
    "module_key",
    "input",
    "input_digest",
    "output",
    "output_digest",
    "proof_origin",
    "acceptance_inputs",
    "semantic_equivalence",
}
_OPTIONAL_PAIR_KEYS = {"canonical_contract", "semantic_anchor"}
_OPTIONAL_INPUT_KEYS = {"atom_content_hash"}
_INPUT_KEYS = {
    "atom",
    "module_key",
    "encoding",
    "z3_check_result",
    "z3_result_class",
    "status",
    "escalation_reason",
    "requires",
    "ensures",
    "body_expr",
    "logic_fragment_tags",
    "proof_hash",
}
_OUTPUT_KEYS = {
    "lean_module",
    "theorem_name",
    "theorem_source",
    "theorem_goal",
    "translator_version",
    "bridge_lemma_hash",
    "lowering_rules",
    "translator_ir",
    "binder_mapping",
}
_DIGEST_KEYS = {"algorithm", "value"}
_PROOF_ORIGIN_KEYS = {"kind", "source", "script_sha256", "attempts"}
_ACCEPTANCE_INPUT_KEYS = {
    "kernel",
    "axiom_audit",
    "manual_lemma_required",
    "partial_translation",
}
_STATUS_KEYS = {"status"}
_SEMANTIC_KEYS = {"status", "evidence"}
_INVENTORY_REFERENCE_KEYS = {"path", "inventory_id", "inventory_version", "sha256"}
_OMITTED_KEYS = {"atom", "module_key", "reason"}


def canonical_json_bytes(value: Any) -> bytes:
    """Canonical JSON bytes used for replay input/output digests."""
    return json.dumps(
        value,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def canonical_sha256(value: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(value)).hexdigest()


def strict_json_loads(text: str) -> Any:
    """Parse JSON while rejecting duplicate object keys and non-finite numbers."""
    def unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON object key: {key}")
            result[key] = value
        return result

    def reject_constant(value: str) -> Any:
        raise ValueError(f"non-finite JSON number: {value}")

    return json.loads(
        text,
        object_pairs_hook=unique_object,
        parse_constant=reject_constant,
    )


def sha256_file_bytes(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest_object(value: Any) -> dict[str, str]:
    return {"algorithm": DIGEST_ALGORITHM, "value": canonical_sha256(value)}


def _list_of_strings(value: Any) -> bool:
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def _string_dict(value: Any) -> bool:
    return isinstance(value, dict) and all(
        isinstance(key, str) and isinstance(item, str) for key, item in value.items()
    )


def _is_hex64(value: Any) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(ch in "0123456789abcdef" for ch in value)
    )


def _expect_exact_keys(
    value: Mapping[str, Any],
    expected: set[str],
    path: str,
    problems: list[str],
    *,
    optional: Optional[set[str]] = None,
) -> None:
    actual = set(value)
    optional = optional or set()
    missing = sorted(expected - actual)
    extra = sorted(actual - expected - optional)
    if missing:
        problems.append(f"{path}: missing keys {missing}")
    if extra:
        problems.append(f"{path}: unexpected keys {extra}")


def _validate_digest(value: Any, path: str, problems: list[str]) -> None:
    if not isinstance(value, dict):
        problems.append(f"{path}: expected object")
        return
    _expect_exact_keys(value, _DIGEST_KEYS, path, problems)
    if value.get("algorithm") != DIGEST_ALGORITHM:
        problems.append(f"{path}.algorithm: expected {DIGEST_ALGORITHM}")
    digest = value.get("value")
    if not _is_hex64(digest):
        problems.append(f"{path}.value: expected lowercase sha256 hex")


def _validate_status(value: Any, allowed: set[str], path: str, problems: list[str]) -> None:
    if not isinstance(value, dict):
        problems.append(f"{path}: expected object")
        return
    _expect_exact_keys(value, _STATUS_KEYS, path, problems)
    if value.get("status") not in allowed:
        problems.append(f"{path}.status: expected one of {sorted(allowed)}")


def validate_replay_evidence(payload: Any) -> list[str]:
    """Dependency-free structural validation for replay evidence.

    The JSON Schema in ``schema/translator-replay-evidence.schema.json`` is the
    machine-readable contract. This checker intentionally mirrors its required
    v1 shape so the acceptance CLI remains fail-closed even in environments
    without the optional ``jsonschema`` package.
    """
    problems: list[str] = []
    if not isinstance(payload, dict):
        return ["$: expected object"]
    _expect_exact_keys(payload, _EVIDENCE_TOP_KEYS, "$", problems)
    if payload.get("schema") != REPLAY_EVIDENCE_SCHEMA:
        problems.append(f"$.schema: expected {REPLAY_EVIDENCE_SCHEMA}")
    if not isinstance(payload.get("boundary"), str) or "never claims production translator correctness" not in payload.get("boundary", ""):
        problems.append("$.boundary: required production-correctness boundary is missing")

    translator = payload.get("translator")
    if not isinstance(translator, dict):
        problems.append("$.translator: expected object")
        translator = {}
    else:
        _expect_exact_keys(translator, _TRANSLATOR_KEYS, "$.translator", problems)
        if not isinstance(translator.get("translator_version"), str):
            problems.append("$.translator.translator_version: expected string")
        if not _is_hex64(translator.get("bridge_lemma_hash")):
            problems.append("$.translator.bridge_lemma_hash: expected lowercase sha256 hex")
        inventories = translator.get("bridge_inventories")
        if not isinstance(inventories, list):
            problems.append("$.translator.bridge_inventories: expected list")
        else:
            for index, inventory in enumerate(inventories):
                path = f"$.translator.bridge_inventories[{index}]"
                if not isinstance(inventory, dict):
                    problems.append(f"{path}: expected object")
                    continue
                _expect_exact_keys(inventory, _INVENTORY_REFERENCE_KEYS, path, problems)
                for key in ("path", "inventory_id", "inventory_version"):
                    if not isinstance(inventory.get(key), str) or not inventory.get(key):
                        problems.append(f"{path}.{key}: expected non-empty string")
                if not _is_hex64(inventory.get("sha256")):
                    problems.append(f"{path}.sha256: expected lowercase sha256 hex")

    pairs = payload.get("pairs")
    if not isinstance(pairs, list):
        problems.append("$.pairs: expected list")
        pairs = []
    omitted = payload.get("omitted")
    if not isinstance(omitted, list):
        problems.append("$.omitted: expected list")
    else:
        for index, item in enumerate(omitted):
            path = f"$.omitted[{index}]"
            if not isinstance(item, dict):
                problems.append(f"{path}: expected object")
                continue
            _expect_exact_keys(item, _OMITTED_KEYS, path, problems)
            for key in ("atom", "module_key", "reason"):
                if not isinstance(item.get(key), str) or not item.get(key):
                    problems.append(f"{path}.{key}: expected non-empty string")

    seen_pair_ids: set[str] = set()
    for index, pair in enumerate(pairs):
        path = f"$.pairs[{index}]"
        if not isinstance(pair, dict):
            problems.append(f"{path}: expected object")
            continue
        _expect_exact_keys(
            pair,
            _PAIR_KEYS,
            path,
            problems,
            optional=_OPTIONAL_PAIR_KEYS,
        )
        has_canonical = "canonical_contract" in pair
        has_anchor = "semantic_anchor" in pair
        if has_canonical != has_anchor:
            problems.append(f"{path}: canonical_contract and semantic_anchor must be present together")
        for key in ("pair_id", "atom", "module_key"):
            if not isinstance(pair.get(key), str) or not pair.get(key):
                problems.append(f"{path}.{key}: expected non-empty string")
        pair_id = pair.get("pair_id")
        if not _is_hex64(pair_id):
            problems.append(f"{path}.pair_id: expected lowercase sha256 hex")
        if isinstance(pair_id, str):
            if pair_id in seen_pair_ids:
                problems.append(f"{path}.pair_id: duplicate pair id")
            seen_pair_ids.add(pair_id)

        canonical_ref = pair.get("canonical_contract")
        if has_canonical:
            if not isinstance(canonical_ref, dict):
                problems.append(f"{path}.canonical_contract: expected object")
            else:
                _expect_exact_keys(
                    canonical_ref,
                    CANONICAL_REFERENCE_KEYS,
                    f"{path}.canonical_contract",
                    problems,
                )
                if canonical_ref.get("hash_algorithm") != CANONICAL_HASH_ALGORITHM:
                    problems.append(f"{path}.canonical_contract.hash_algorithm: expected {CANONICAL_HASH_ALGORITHM}")
                if canonical_ref.get("hash_scope") != CANONICAL_HASH_SCOPE:
                    problems.append(f"{path}.canonical_contract.hash_scope: expected {CANONICAL_HASH_SCOPE}")
                if not _is_hex64(canonical_ref.get("hash")):
                    problems.append(f"{path}.canonical_contract.hash: expected lowercase sha256 hex")
                if not _is_hex64(canonical_ref.get("atom_content_hash")):
                    problems.append(f"{path}.canonical_contract.atom_content_hash: expected lowercase sha256 hex")
                if not isinstance(canonical_ref.get("surface"), dict):
                    problems.append(f"{path}.canonical_contract.surface: expected object")
                if not isinstance(canonical_ref.get("warnings"), list):
                    problems.append(f"{path}.canonical_contract.warnings: expected list")
                if not isinstance(canonical_ref.get("canonical"), dict):
                    problems.append(f"{path}.canonical_contract.canonical: expected object")

        anchor = pair.get("semantic_anchor")
        if has_anchor:
            if not isinstance(anchor, dict):
                problems.append(f"{path}.semantic_anchor: expected object")
            else:
                _expect_exact_keys(anchor, ANCHOR_KEYS, f"{path}.semantic_anchor", problems)
                if anchor.get("fragment") != "bounded_integer_arithmetic/v1":
                    problems.append(f"{path}.semantic_anchor.fragment: expected bounded_integer_arithmetic/v1")
                if anchor.get("checker") != "semantic-anchor-checker/v1":
                    problems.append(f"{path}.semantic_anchor.checker: expected semantic-anchor-checker/v1")
                if anchor.get("status") not in SEMANTIC_CORRESPONDENCE_STATUSES:
                    problems.append(f"{path}.semantic_anchor.status: expected one of {sorted(SEMANTIC_CORRESPONDENCE_STATUSES)}")
                if ANCHOR_BOUNDARY not in str(anchor.get("boundary", "")):
                    problems.append(f"{path}.semantic_anchor.boundary: required pilot boundary is missing")
                for key in ("canonical_contract_hash", "reference_proposition_sha256", "theorem_proposition_sha256"):
                    if not _is_hex64(anchor.get(key)):
                        problems.append(f"{path}.semantic_anchor.{key}: expected lowercase sha256 hex")
                inventory = anchor.get("bridge_inventory")
                if not isinstance(inventory, dict):
                    problems.append(f"{path}.semantic_anchor.bridge_inventory: expected object")
                elif not isinstance(inventory.get("entries"), list):
                    problems.append(f"{path}.semantic_anchor.bridge_inventory.entries: expected list")
                checks = anchor.get("checks")
                if not isinstance(checks, list) or any(
                    not isinstance(check, dict)
                    or check.get("result") not in {"passed", "failed", "not_applicable"}
                    for check in checks
                ):
                    problems.append(f"{path}.semantic_anchor.checks: expected check objects")
                if not _list_of_strings(anchor.get("unsupported_features")):
                    problems.append(f"{path}.semantic_anchor.unsupported_features: expected list of strings")

        input_value = pair.get("input")
        if not isinstance(input_value, dict):
            problems.append(f"{path}.input: expected object")
        else:
            _expect_exact_keys(
                input_value,
                _INPUT_KEYS,
                f"{path}.input",
                problems,
                optional=_OPTIONAL_INPUT_KEYS,
            )
            if "atom_content_hash" in input_value and not _is_hex64(input_value.get("atom_content_hash")):
                problems.append(f"{path}.input.atom_content_hash: expected lowercase sha256 hex")
            for key in ("atom", "module_key", "encoding", "z3_check_result", "z3_result_class", "status", "escalation_reason", "requires", "ensures", "body_expr", "proof_hash"):
                if not isinstance(input_value.get(key), str):
                    problems.append(f"{path}.input.{key}: expected string")
            if not _list_of_strings(input_value.get("logic_fragment_tags")):
                problems.append(f"{path}.input.logic_fragment_tags: expected list of strings")

        output_value = pair.get("output")
        if not isinstance(output_value, dict):
            problems.append(f"{path}.output: expected object")
        else:
            _expect_exact_keys(output_value, _OUTPUT_KEYS, f"{path}.output", problems)
            for key in ("lean_module", "theorem_name", "theorem_source", "theorem_goal", "translator_version", "bridge_lemma_hash"):
                if not isinstance(output_value.get(key), str):
                    problems.append(f"{path}.output.{key}: expected string")
            if not _list_of_strings(output_value.get("lowering_rules")):
                problems.append(f"{path}.output.lowering_rules: expected list of strings")
            if not isinstance(output_value.get("translator_ir"), dict):
                problems.append(f"{path}.output.translator_ir: expected object")
            if not _string_dict(output_value.get("binder_mapping")):
                problems.append(f"{path}.output.binder_mapping: expected string-to-string object")

        _validate_digest(pair.get("input_digest"), f"{path}.input_digest", problems)
        _validate_digest(pair.get("output_digest"), f"{path}.output_digest", problems)

        origin = pair.get("proof_origin")
        if not isinstance(origin, dict):
            problems.append(f"{path}.proof_origin: expected object")
        else:
            if not set(origin).issubset(_PROOF_ORIGIN_KEYS):
                problems.append(f"{path}.proof_origin: unexpected keys {sorted(set(origin) - _PROOF_ORIGIN_KEYS)}")
            if origin.get("kind") not in PROOF_ORIGIN_KINDS:
                problems.append(f"{path}.proof_origin.kind: expected one of {sorted(PROOF_ORIGIN_KINDS)}")
            for key in ("source", "script_sha256"):
                if key in origin and not isinstance(origin.get(key), str):
                    problems.append(f"{path}.proof_origin.{key}: expected string when present")
            script_hash = origin.get("script_sha256")
            if script_hash is not None and not _is_hex64(script_hash):
                problems.append(f"{path}.proof_origin.script_sha256: expected lowercase sha256 hex")
            attempts = origin.get("attempts")
            if "attempts" in origin and (
                not isinstance(attempts, int)
                or isinstance(attempts, bool)
                or attempts < 0
            ):
                problems.append(f"{path}.proof_origin.attempts: expected non-negative integer")

        acceptance = pair.get("acceptance_inputs")
        if not isinstance(acceptance, dict):
            problems.append(f"{path}.acceptance_inputs: expected object")
        else:
            _expect_exact_keys(acceptance, _ACCEPTANCE_INPUT_KEYS, f"{path}.acceptance_inputs", problems)
            _validate_status(acceptance.get("kernel"), KERNEL_STATUSES, f"{path}.acceptance_inputs.kernel", problems)
            _validate_status(acceptance.get("axiom_audit"), AXIOM_AUDIT_STATUSES, f"{path}.acceptance_inputs.axiom_audit", problems)
            for key in ("manual_lemma_required", "partial_translation"):
                if not isinstance(acceptance.get(key), bool):
                    problems.append(f"{path}.acceptance_inputs.{key}: expected boolean")

        semantic = pair.get("semantic_equivalence")
        if not isinstance(semantic, dict):
            problems.append(f"{path}.semantic_equivalence: expected object")
        else:
            if not set(semantic).issubset(_SEMANTIC_KEYS):
                problems.append(f"{path}.semantic_equivalence: unexpected keys {sorted(set(semantic) - _SEMANTIC_KEYS)}")
            if semantic.get("status") not in SEMANTIC_EQUIVALENCE_STATUSES:
                problems.append(f"{path}.semantic_equivalence.status: expected one of {sorted(SEMANTIC_EQUIVALENCE_STATUSES)}")
            if "evidence" in semantic and not isinstance(semantic["evidence"], dict):
                problems.append(f"{path}.semantic_equivalence.evidence: expected object")
            elif semantic.get("status") == "established" and "evidence" not in semantic:
                problems.append(f"{path}.semantic_equivalence.evidence: required when status is established")
    return problems


def validate_canonical_contract_report(payload: Any) -> list[str]:
    """Validate the minimal versioned mumei canonical-report interface used here."""
    problems: list[str] = []
    if not isinstance(payload, dict):
        return ["$: expected object"]
    if payload.get("schema") != "mumei.canonical-contract-report/v1":
        problems.append("$.schema: expected mumei.canonical-contract-report/v1")
    atoms = payload.get("atoms")
    if not isinstance(atoms, list):
        problems.append("$.atoms: expected list")
        return problems
    seen: set[str] = set()
    for index, atom in enumerate(atoms):
        path = f"$.atoms[{index}]"
        if not isinstance(atom, dict):
            problems.append(f"{path}: expected object")
            continue
        name = atom.get("name")
        if not isinstance(name, str) or not name:
            problems.append(f"{path}.name: expected non-empty string")
        elif name in seen:
            problems.append(f"{path}.name: duplicate canonical atom name")
        else:
            seen.add(name)
        if not isinstance(atom.get("surface"), dict):
            problems.append(f"{path}.surface: expected object")
        if not isinstance(atom.get("canonical"), dict):
            problems.append(f"{path}.canonical: expected object")
        if not _is_hex64(atom.get("canonical_contract_hash")):
            problems.append(f"{path}.canonical_contract_hash: expected lowercase sha256 hex")
        if atom.get("canonical_contract_hash_algorithm") != CANONICAL_HASH_ALGORITHM:
            problems.append(f"{path}.canonical_contract_hash_algorithm: expected {CANONICAL_HASH_ALGORITHM}")
        if atom.get("canonical_contract_hash_scope") != CANONICAL_HASH_SCOPE:
            problems.append(f"{path}.canonical_contract_hash_scope: expected {CANONICAL_HASH_SCOPE}")
        if not _is_hex64(atom.get("atom_content_hash")):
            problems.append(f"{path}.atom_content_hash: expected lowercase sha256 hex")
        if not isinstance(atom.get("warnings"), list):
            problems.append(f"{path}.warnings: expected list")
    return problems


def canonical_contract_reference(entry: Mapping[str, Any]) -> dict[str, Any]:
    return {
        "hash": entry["canonical_contract_hash"],
        "hash_algorithm": entry["canonical_contract_hash_algorithm"],
        "hash_scope": entry["canonical_contract_hash_scope"],
        "atom_content_hash": entry["atom_content_hash"],
        "surface": entry["surface"],
        "warnings": entry["warnings"],
        "canonical": entry["canonical"],
    }


def canonical_input(atom: IngestedAtom) -> dict[str, Any]:
    """Canonical source-obligation input for one translator pair."""
    value = {
        "atom": atom.name,
        "module_key": atom.module_key,
        "encoding": str(getattr(atom, "encoding", "int") or "int"),
        "z3_check_result": atom.z3_check_result,
        "z3_result_class": atom.z3_result_class,
        "status": atom.status,
        "escalation_reason": atom.escalation_reason,
        "requires": atom.raw_requires,
        "ensures": atom.raw_ensures,
        "body_expr": atom.body_expr,
        "logic_fragment_tags": list(atom.logic_fragment_tags),
        "proof_hash": atom.proof_hash,
    }
    content_hash = getattr(atom, "content_hash", "")
    if _is_hex64(content_hash):
        value["atom_content_hash"] = content_hash
    return value


def canonical_output(atom: IngestedAtom, theorem_source: str, module_prefix: str) -> dict[str, Any]:
    """Canonical generated-theorem output for one translator pair."""
    rel = module_to_path(atom.module_key, module_prefix)
    lean_module = ".".join(rel.with_suffix("").parts)
    ir = atom.translator_ir if isinstance(atom.translator_ir, dict) else {}
    return {
        "lean_module": lean_module,
        "theorem_name": _lean_theorem_name(atom.name),
        "theorem_source": theorem_source,
        "theorem_goal": str(ir.get("theorem_goal", "")),
        "translator_version": atom.translator_version,
        "bridge_lemma_hash": atom.bridge_lemma_hash,
        "lowering_rules": [str(rule) for rule in ir.get("lowering_rules", [])],
        "translator_ir": ir,
        "binder_mapping": {str(k): str(v) for k, v in atom.binder_mapping.items()},
    }


def proof_origin_for_atom(atom: IngestedAtom) -> dict[str, Any]:
    if atom.external_proof is not None:
        kind = (
            "agent_generated_candidate"
            if atom.external_proof.source == AI_GENERATED_PROOF
            else "external_candidate"
        )
        payload: dict[str, Any] = {
            "kind": kind,
            "source": atom.external_proof.source,
            "script_sha256": atom.external_proof.script_sha256,
        }
        if atom.external_proof.attempts is not None:
            payload["attempts"] = atom.external_proof.attempts
        return payload
    if atom.auto_tactic is not None:
        return {"kind": "tactic_search", "source": "scripts/tactic_search.py"}
    return {"kind": "deterministic_bridge"}


def default_acceptance_inputs(atom: IngestedAtom) -> dict[str, Any]:
    return {
        "kernel": {"status": "not_run"},
        "axiom_audit": {"status": "not_run"},
        "manual_lemma_required": bool(
            atom.manual_lemma_reason and atom.proof_body_override is None
        ),
        "partial_translation": bool(atom.is_partial_translation),
    }


def inventory_reference(path: Path, repo_root: Optional[Path] = None) -> dict[str, str]:
    payload = strict_json_loads(path.read_text(encoding="utf-8"))
    try:
        display_path = path.relative_to(repo_root).as_posix() if repo_root else path.as_posix()
    except ValueError:
        display_path = path.as_posix()
    return {
        "path": display_path,
        "inventory_id": str(payload.get("inventory_id", "")),
        "inventory_version": str(payload.get("inventory_version", "")),
        "sha256": sha256_file_bytes(path),
    }


def build_replay_evidence(
    atoms: Iterable[IngestedAtom],
    module_prefix: str,
    *,
    acceptance_inputs: Optional[Mapping[tuple[str, str], Mapping[str, Any]]] = None,
    inventory_files: Optional[Iterable[Path]] = None,
    repo_root: Optional[Path] = None,
    canonical_contract_report: Optional[Mapping[str, Any]] = None,
) -> dict[str, Any]:
    """Build the minimal replayable input/output evidence artifact.

    When a canonical contract report is supplied, every rendered atom must be
    present in it and is checked by the bounded arithmetic anchor pilot. The
    canonical path is opt-in so Horizon-1 replay artifacts remain additive.
    """
    pairs: list[dict[str, Any]] = []
    omitted: list[dict[str, str]] = []
    acceptance_inputs = acceptance_inputs or {}
    canonical_atoms: dict[str, Mapping[str, Any]] = {}
    if canonical_contract_report is not None:
        problems = validate_canonical_contract_report(canonical_contract_report)
        if problems:
            raise ValueError("invalid canonical contract report: " + "; ".join(problems))
        canonical_atoms = {
            atom["name"]: atom for atom in canonical_contract_report.get("atoms", [])
        }
    inventory_payloads: list[Mapping[str, Any]] = []
    for inventory_path in inventory_files or []:
        try:
            inventory_payloads.append(strict_json_loads(inventory_path.read_text(encoding="utf-8")))
        except (OSError, json.JSONDecodeError, ValueError):
            inventory_payloads.append({})
    integer_inventory = next(
        (payload for payload in inventory_payloads if payload.get("inventory_id") == "integer_bounds"),
        {},
    )
    integer_inventory_entries = integer_inventory.get("entries", [])
    integer_inventory_sha256 = ""
    if inventory_files:
        inventory_references = [
            inventory_reference(path, repo_root) for path in sorted(inventory_files)
        ]
        integer_reference = next(
            (ref for ref in inventory_references if ref["inventory_id"] == "integer_bounds"),
            None,
        )
        if integer_reference is not None:
            integer_inventory_sha256 = integer_reference["sha256"]
    else:
        inventory_references = []
    for atom in atoms:
        try:
            theorem_source = render_theorem(atom)
        except ValueError as exc:
            omitted.append({
                "atom": atom.name,
                "module_key": atom.module_key,
                "reason": str(exc),
            })
            continue
        if not theorem_source.strip():
            omitted.append({
                "atom": atom.name,
                "module_key": atom.module_key,
                "reason": "renderer_returned_empty_theorem",
            })
            continue
        input_value = canonical_input(atom)
        output_value = canonical_output(atom, theorem_source, module_prefix)
        key = (atom.module_key, atom.name)
        acceptance = dict(default_acceptance_inputs(atom))
        supplied = acceptance_inputs.get(key)
        if supplied is not None:
            acceptance.update(supplied)
        input_digest = digest_object(input_value)
        pair = {
            "pair_id": input_digest["value"],
            "atom": atom.name,
            "module_key": atom.module_key,
            "input": input_value,
            "input_digest": input_digest,
            "output": output_value,
            "output_digest": digest_object(output_value),
            "proof_origin": proof_origin_for_atom(atom),
            "acceptance_inputs": acceptance,
            "semantic_equivalence": {"status": "not_established"},
        }
        if canonical_contract_report is not None:
            entry = canonical_atoms.get(atom.name)
            if entry is None:
                raise ValueError(f"canonical contract report does not disclose atom {atom.name}")
            pair["canonical_contract"] = canonical_contract_reference(entry)
            pair["semantic_anchor"] = evaluate_anchor(
                pair,
                inventory_entries=integer_inventory_entries,
                inventory_sha256=integer_inventory_sha256,
            )
        pairs.append(pair)
    inventories = inventory_references
    return {
        "schema": REPLAY_EVIDENCE_SCHEMA,
        "boundary": REPLAY_BOUNDARY,
        "translator": {
            "translator_version": TRANSLATOR_VERSION,
            "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
            "bridge_inventories": inventories,
        },
        "pairs": pairs,
        "omitted": omitted,
    }


def write_replay_evidence(
    path: Path,
    atoms: Iterable[IngestedAtom],
    module_prefix: str,
    *,
    acceptance_inputs: Optional[Mapping[tuple[str, str], Mapping[str, Any]]] = None,
    inventory_files: Optional[Iterable[Path]] = None,
    repo_root: Optional[Path] = None,
    canonical_contract_report: Optional[Mapping[str, Any]] = None,
) -> dict[str, Any]:
    payload = build_replay_evidence(
        atoms,
        module_prefix,
        acceptance_inputs=acceptance_inputs,
        inventory_files=inventory_files,
        repo_root=repo_root,
        canonical_contract_report=canonical_contract_report,
    )
    problems = validate_replay_evidence(payload)
    if problems:
        raise ValueError("invalid replay evidence: " + "; ".join(problems))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return payload


def _digest_matches(pair: Mapping[str, Any], field: str) -> bool:
    value = pair.get(field)
    digest = pair.get(f"{field}_digest")
    return (
        isinstance(digest, dict)
        and digest.get("algorithm") == DIGEST_ALGORITHM
        and digest.get("value") == canonical_sha256(value)
    )


@dataclass(frozen=True)
class IntegerInventory:
    entries: tuple[Mapping[str, Any], ...] = ()
    sha256: str | None = None
    current: bool = False


def read_integer_inventory(payload: Mapping[str, Any]) -> IntegerInventory:
    """Load the referenced integer inventory from this checkout for rechecking.

    The evidence artifact remains portable: verification compares the recorded
    byte digest before trusting the inventory metadata as checker input.
    """
    translator = payload.get("translator", {})
    references = translator.get("bridge_inventories", [])
    repo_root = Path(__file__).resolve().parents[1]
    for reference in references:
        if not isinstance(reference, dict):
            continue
        if reference.get("inventory_id") != "integer_bounds" or reference.get("inventory_version") != "v1":
            continue
        reference_path = Path(str(reference.get("path", "")))
        if reference_path.is_absolute() or ".." in reference_path.parts:
            return IntegerInventory()
        candidate = repo_root / reference_path
        try:
            if not candidate.resolve().is_relative_to(repo_root.resolve()):
                return IntegerInventory()
            raw = candidate.read_bytes()
        except (OSError, RuntimeError, ValueError):
            return IntegerInventory()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != reference.get("sha256"):
            return IntegerInventory(sha256=digest)
        try:
            inventory = strict_json_loads(raw.decode("utf-8"))
        except ValueError:
            return IntegerInventory(sha256=digest)
        entries = inventory.get("entries") if isinstance(inventory, dict) else None
        if not isinstance(entries, list) or not all(isinstance(entry, dict) for entry in entries):
            return IntegerInventory(sha256=digest)
        return IntegerInventory(tuple(entries), digest, True)
    return IntegerInventory()


def evaluate_replay_evidence(
    payload: Mapping[str, Any],
    *,
    expected_translator_version: str = TRANSLATOR_VERSION,
    expected_bridge_lemma_hash: str = BRIDGE_LEMMA_HASH,
    evidence_sha256: Optional[str] = None,
    integer_inventory: IntegerInventory | None = None,
) -> dict[str, Any]:
    """Classify one replay-evidence artifact on the acceptance surface."""
    translator = payload.get("translator", {})
    observed_translator = translator.get("translator_version")
    observed_hash = translator.get("bridge_lemma_hash")
    translator_current = (
        observed_translator == expected_translator_version
        and observed_hash == expected_bridge_lemma_hash
    )

    if integer_inventory is None:
        integer_inventory = read_integer_inventory(payload)

    results: list[dict[str, Any]] = []
    for pair in payload.get("pairs", []):
        input_value = pair["input"]
        identity_matches = (
            input_value["atom"] == pair["atom"]
            and input_value["module_key"] == pair["module_key"]
        )
        output_value = pair["output"]
        pair_translator_current = (
            translator_current
            and output_value["translator_version"] == expected_translator_version
            and output_value["bridge_lemma_hash"] == expected_bridge_lemma_hash
        )
        replay_verified = (
            _digest_matches(pair, "input")
            and _digest_matches(pair, "output")
            and pair.get("pair_id") == pair.get("input_digest", {}).get("value")
            and identity_matches
        )
        acceptance = pair["acceptance_inputs"]
        kernel_status = acceptance["kernel"]["status"]
        audit_status = acceptance["axiom_audit"]["status"]
        semantic_status = pair["semantic_equivalence"]["status"]
        origin = pair["proof_origin"]
        agent_candidate = origin.get("kind") == "agent_generated_candidate"
        recorded_anchor = pair.get("semantic_anchor")
        anchor_present = "semantic_anchor" in pair or "canonical_contract" in pair
        if integer_inventory.current:
            recomputed_anchor = evaluate_anchor(
                pair,
                inventory_entries=integer_inventory.entries,
                inventory_sha256=integer_inventory.sha256 or "",
            )
        else:
            recomputed_anchor = evaluate_anchor(pair)
        anchor_current = recorded_anchor == recomputed_anchor if recorded_anchor is not None else False
        semantic_correspondence_status = (
            str(recorded_anchor.get("status", "not_established"))
            if isinstance(recorded_anchor, dict)
            else "not_established"
        )
        semantic_correspondence_established = (
            anchor_present
            and anchor_current
            and semantic_correspondence_status == "established"
        )

        source_candidate = (
            input_value["z3_result_class"] == "unknown"
            or input_value["z3_check_result"] == "unknown"
            or input_value["escalation_reason"] == "spurious_candidate"
        )

        blocking: list[str] = []
        if not source_candidate:
            blocking.append("source_not_lean_candidate")
        if not replay_verified:
            blocking.append("replay_digest_mismatch")
        if not pair_translator_current:
            blocking.append("stale_translator_or_bridge_inventory")
        if kernel_status != "passed":
            blocking.append(f"kernel_{kernel_status}")
        if audit_status != "passed":
            blocking.append(f"axiom_audit_{audit_status}")
        if acceptance["manual_lemma_required"]:
            blocking.append("manual_lemma_required")
        if acceptance["partial_translation"]:
            blocking.append("partial_translation")
        if anchor_present and not anchor_current:
            blocking.append("semantic_anchor_mismatch")
        elif anchor_present and semantic_correspondence_status != "established":
            blocking.append(f"semantic_correspondence_{semantic_correspondence_status}")

        assurance_gaps: list[str] = []
        if semantic_status != "established":
            assurance_gaps.append(f"semantic_equivalence_{semantic_status}")
        if agent_candidate:
            assurance_gaps.append("agent_generated_candidate_accepted_only_after_deterministic_gates")

        if semantic_status == "established":
            # v1 records semantic evidence as a distinct dimension but does not
            # verify that evidence. Self-attested pair evidence therefore must
            # not upgrade the production-correctness claim.
            production_claim = "not_established"
            assurance_gaps.append("production_correctness_evidence_unverified")
        elif semantic_status == "outside_scope":
            production_claim = "outside_scope"
        elif semantic_status == "stale":
            production_claim = "stale"
        else:
            production_claim = "not_established"

        permitted = not blocking
        results.append({
            "pair_id": pair["pair_id"],
            "atom": pair["atom"],
            "module_key": pair["module_key"],
            "kernel_acceptance": {
                "state": kernel_status,
                "accepted": kernel_status == "passed",
            },
            "semantic_equivalence": {
                "state": semantic_status,
                "established": semantic_status == "established",
            },
            "semantic_correspondence": {
                "state": semantic_correspondence_status,
                "established": semantic_correspondence_established,
                "anchor_present": anchor_present,
                "anchor_current": anchor_current,
            },
            "translator_current": {
                "state": "current" if pair_translator_current else "stale",
                "current": pair_translator_current,
            },
            "axiom_audit": {
                "state": audit_status,
                "passed": audit_status == "passed",
            },
            "proof_origin": {
                "kind": origin.get("kind", "unknown"),
                "agent_generated_candidate": agent_candidate,
            },
            "replay_integrity": {
                "state": "verified" if replay_verified else "mismatch",
                "verified": replay_verified,
            },
            "certificate_promotion": {
                "state": "permitted" if permitted else "blocked",
                "permitted": permitted,
            },
            "blocking_reasons": blocking,
            "assurance_gaps": assurance_gaps,
            "production_correctness_claim": production_claim,
        })

    return {
        "schema": ACCEPTANCE_REPORT_SCHEMA,
        "boundary": ACCEPTANCE_BOUNDARY,
        "evidence_sha256": evidence_sha256,
        "translator_expectation": {
            "expected": {
                "translator_version": expected_translator_version,
                "bridge_lemma_hash": expected_bridge_lemma_hash,
            },
            "observed": {
                "translator_version": observed_translator,
                "bridge_lemma_hash": observed_hash,
            },
            "current": translator_current,
        },
        "summary": {
            "total_pairs": len(results),
            "omitted_pairs": len(payload.get("omitted", [])),
            "certificate_promotion_permitted": sum(
                1 for result in results if result["certificate_promotion"]["permitted"]
            ),
            "certificate_promotion_blocked": sum(
                1 for result in results if not result["certificate_promotion"]["permitted"]
            ),
            "semantic_equivalence_established": sum(
                1 for result in results if result["semantic_equivalence"]["established"]
            ),
            "semantic_correspondence_established": sum(
                1 for result in results if result["semantic_correspondence"]["established"]
            ),
            "agent_generated_candidates": sum(
                1 for result in results if result["proof_origin"]["agent_generated_candidate"]
            ),
        },
        "results": results,
    }


def acceptance_report_json(payload: Mapping[str, Any]) -> str:
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
