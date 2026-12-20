"""Shared synthetic evidence-generation metadata for consumer tests."""
from __future__ import annotations

import copy
import json
from pathlib import Path


def evidence_generation(
    *,
    integer_encoding: str = "int",
    f64_model: str = "exact_rational",
    fixed_width_overflow_check: bool = False,
    vacuity_check: bool = False,
) -> dict:
    """Return explicit v1 metadata for a synthetic certificate input.

    Tests use this as declared input provenance; consumer code must never infer
    these values when the field is absent.
    """
    return {
        "schema": "mumei.evidence-generation/v1",
        "semantic_model": {
            "integer_encoding": integer_encoding,
            "f64_model": f64_model,
        },
        "additional_checks": {
            "fixed_width_overflow_check": fixed_width_overflow_check,
        },
        "assurance_checks": {"vacuity_check": vacuity_check},
        "execution_envelope": {
            "status": "deferred",
            "detail": "synthetic test input; execution-envelope policy is deferred",
        },
    }


def synthetic_v1_certificate(
    payload: dict,
    *,
    integer_encoding: str | None = None,
) -> dict:
    """Return an explicitly synthetic positive-v1 certificate input.

    Legacy fixture bytes must remain unknown-generation inputs. Tests that need
    a positive v1 path may use a legacy certificate as a structural template,
    but only by stripping real producer provenance claims and marking the copy
    as synthetic here. This helper never represents the result as regenerated
    mumei evidence.
    """
    out = copy.deepcopy(payload)

    def annotate(cert: dict) -> None:
        cert["timestamp"] = "1970-01-01T00:00:00Z"
        cert["mumei_version"] = "synthetic-v1-consumer-fixture"
        cert["z3_version"] = "synthetic-v1-consumer-fixture"
        cert["certificate_hash"] = ""
        for key in ("atoms", "candidates"):
            rows = cert.get(key)
            if not isinstance(rows, list):
                continue
            for atom in rows:
                if not isinstance(atom, dict):
                    continue
                legacy_encoding = atom.get("encoding", "int")
                if integer_encoding is not None and legacy_encoding != integer_encoding:
                    raise ValueError("synthetic v1 fixture encoding mismatch")
                atom["evidence_generation"] = evidence_generation(
                    integer_encoding=legacy_encoding
                )

    annotate(out)
    if isinstance(out.get("modules"), dict):
        for nested in out["modules"].values():
            if isinstance(nested, dict):
                annotate(nested)
    return out


def write_synthetic_v1_certificate(
    path: Path,
    payload: dict,
    *,
    integer_encoding: str | None = None,
) -> Path:
    """Write ``synthetic_v1_certificate`` and return ``path``."""
    path.write_text(
        json.dumps(
            synthetic_v1_certificate(payload, integer_encoding=integer_encoding),
            indent=2,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    return path
