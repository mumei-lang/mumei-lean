"""Helpers for scanning bridge inputs for Lean candidates."""
from __future__ import annotations

import json
from pathlib import Path
from typing import List, Tuple

try:
    from .evidence_generation import ensure_evidence_generation_consumable
    from .proofcert import VerificationStatus, Z3CheckResult
except ImportError:  # pragma: no cover - direct ``python scripts/bridge_scan.py``
    from evidence_generation import (  # type: ignore
        ensure_evidence_generation_consumable,
    )
    from proofcert import VerificationStatus, Z3CheckResult  # type: ignore


def _load_cert(path: Path) -> dict:
    payload = json.loads(path.read_text())
    # Discovery is not evidence promotion, so legacy absence remains usable.
    # A present semantic-bearing object still has to be exact v1: scanning
    # must not silently erase an extension it cannot interpret.
    ensure_evidence_generation_consumable(payload, input_name=str(path))
    return payload


def _is_unknown_lean_candidate(atom: dict) -> bool:
    z3_check = atom.get("z3_check_result", "")
    escalation = atom.get("escalation_reason", "") or ""
    return (
        z3_check == Z3CheckResult.UNKNOWN.value
        or atom.get("z3_result_class") == "unknown"
        or z3_check == "spurious_candidate"
        or escalation == "spurious_candidate"
    )


def _scan_unknown_certs(
    std_certs_dir: Path,
    include_z3_unsat: bool = False,
) -> List[Tuple[Path, dict]]:
    """Return a list of ``(path, certificate_dict)`` for each per-module
    cert under ``std_certs_dir`` that contains at least one ``unknown``
    atom.
    """
    found: List[Tuple[Path, dict]] = []
    if not std_certs_dir.exists():
        return found
    for path in sorted(std_certs_dir.rglob("*.json")):
        try:
            payload = _load_cert(path)
        except (OSError, json.JSONDecodeError, UnicodeDecodeError):
            continue
        if not isinstance(payload, dict):
            continue
        atoms = payload.get("atoms")
        if not isinstance(atoms, list):
            continue
        if any(
            isinstance(a, dict)
            and (
                _is_unknown_lean_candidate(a)
                or (
                    include_z3_unsat
                    and a.get("z3_check_result") == Z3CheckResult.UNSAT.value
                    and a.get("status") == VerificationStatus.VERIFIED.value
                )
            )
            for a in atoms
        ):
            found.append((path, payload))
    return found
