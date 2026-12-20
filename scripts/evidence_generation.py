"""Supported-version gate for mumei evidence-generation metadata.

mumei certificates may carry the semantic-bearing ``evidence_generation``
extension introduced as ``mumei.evidence-generation/v1``.  Consumers in this
repository understand exactly that schema version.  They never silently drop
an unsupported or malformed object, and they never treat absence of the field
as evidence that the producer used default solver modes.
"""
from __future__ import annotations

from typing import Any, Iterable

EVIDENCE_GENERATION_SCHEMA = "mumei.evidence-generation/v1"

_EVIDENCE_KEYS = {
    "schema",
    "semantic_model",
    "additional_checks",
    "assurance_checks",
    "execution_envelope",
}
_SEMANTIC_KEYS = {"integer_encoding", "f64_model"}
_ADDITIONAL_KEYS = {"fixed_width_overflow_check"}
_ASSURANCE_KEYS = {"vacuity_check"}
_ENVELOPE_KEYS = {"status", "detail"}
_INTEGER_ENCODINGS = {"int", "bv64"}
_F64_MODELS = {"exact_rational", "ieee754"}
_MAX_REPORTED_ISSUES = 20


class EvidenceGenerationError(ValueError):
    """Certificate evidence-generation metadata cannot be consumed explicitly."""


def _payload_atoms(payload: Any) -> Iterable[tuple[str, dict]]:
    """Yield ``(location, atom)`` without echoing untrusted names in locations."""
    if not isinstance(payload, dict):
        return
    if isinstance(payload.get("modules"), dict):
        for module_index, cert in enumerate(payload["modules"].values()):
            if not isinstance(cert, dict):
                continue
            atoms = cert.get("atoms")
            if not isinstance(atoms, list):
                continue
            for atom_index, atom in enumerate(atoms):
                if isinstance(atom, dict):
                    yield f"modules[{module_index}].atoms[{atom_index}]", atom
    if isinstance(payload.get("atoms"), list):
        for atom_index, atom in enumerate(payload["atoms"]):
            if isinstance(atom, dict):
                yield f"atoms[{atom_index}]", atom
    if isinstance(payload.get("candidates"), list):
        for atom_index, atom in enumerate(payload["candidates"]):
            if isinstance(atom, dict):
                yield f"candidates[{atom_index}]", atom


def _exact_object(value: Any, keys: set[str]) -> bool:
    return isinstance(value, dict) and set(value) == keys


def _atom_issue(atom: dict, *, require_metadata: bool) -> str | None:
    if "evidence_generation" not in atom:
        if require_metadata:
            return "unknown_generation_evidence"
        return None

    evidence = atom["evidence_generation"]
    if not isinstance(evidence, dict):
        return "malformed_evidence_generation"
    schema = evidence.get("schema")
    if schema != EVIDENCE_GENERATION_SCHEMA:
        if isinstance(schema, str) and schema:
            return "unsupported_evidence_generation_schema"
        return "malformed_evidence_generation"
    if not _exact_object(evidence, _EVIDENCE_KEYS):
        return "malformed_evidence_generation"

    semantic = evidence["semantic_model"]
    additional = evidence["additional_checks"]
    assurance = evidence["assurance_checks"]
    envelope = evidence["execution_envelope"]
    if not (
        _exact_object(semantic, _SEMANTIC_KEYS)
        and _exact_object(additional, _ADDITIONAL_KEYS)
        and _exact_object(assurance, _ASSURANCE_KEYS)
        and _exact_object(envelope, _ENVELOPE_KEYS)
    ):
        return "malformed_evidence_generation"
    if (
        not isinstance(semantic["integer_encoding"], str)
        or semantic["integer_encoding"] not in _INTEGER_ENCODINGS
        or not isinstance(semantic["f64_model"], str)
        or semantic["f64_model"] not in _F64_MODELS
        or type(additional["fixed_width_overflow_check"]) is not bool
        or type(assurance["vacuity_check"]) is not bool
        or envelope["status"] != "deferred"
        or not isinstance(envelope["detail"], str)
        or not envelope["detail"].strip()
    ):
        return "malformed_evidence_generation"

    legacy_encoding = atom.get("encoding", "int")
    if semantic["integer_encoding"] != legacy_encoding:
        return "inconsistent_evidence_generation"
    return None


def current_evidence_integer_encoding(atom: Any) -> str | None:
    """Return the exact-v1 integer encoding disclosed by ``atom``, if present.

    This accessor deliberately returns ``None`` for legacy absence or malformed
    data. Callers must run the payload-level gate first; this helper only avoids
    reinterpreting the legacy ``encoding`` selector as generation evidence.
    """
    if not isinstance(atom, dict):
        return None
    evidence = atom.get("evidence_generation")
    if not isinstance(evidence, dict):
        return None
    semantic = evidence.get("semantic_model")
    if not isinstance(semantic, dict):
        return None
    encoding = semantic.get("integer_encoding")
    return encoding if encoding in _INTEGER_ENCODINGS else None


def evidence_generation_issues(
    payload: Any,
    *,
    require_metadata: bool = False,
) -> list[str]:
    """Return stable, value-free evidence-generation gate failures.

    ``require_metadata`` is the semantic-sensitive consumer mode: legacy
    absence is classified as unknown-generation evidence and fails closed.
    Without it, absence remains usable for non-semantic consumers while any
    present-but-uninterpretable object still fails closed.
    """
    issues: list[str] = []
    truncated = False
    for location, atom in _payload_atoms(payload):
        issue = _atom_issue(atom, require_metadata=require_metadata)
        if issue is None:
            continue
        if len(issues) >= _MAX_REPORTED_ISSUES:
            truncated = True
            break
        issues.append(f"{location}: {issue}")
    if truncated:
        issues.append("additional evidence-generation issues omitted")
    return issues


def ensure_evidence_generation_consumable(
    payload: Any,
    *,
    require_metadata: bool = False,
    input_name: str = "certificate",
) -> None:
    """Raise unless ``payload`` is explicit about evidence-generation semantics."""
    issues = evidence_generation_issues(payload, require_metadata=require_metadata)
    if not issues:
        return
    consumption = "semantic-sensitive " if require_metadata else ""
    detail = "; ".join(issues)
    raise EvidenceGenerationError(
        f"{input_name}: cannot use certificate for {consumption}consumption: {detail}"
    )
