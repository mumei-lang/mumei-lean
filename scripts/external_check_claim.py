"""Write a historical claim for a completed translator acceptance check."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

CLAIM_SCHEMA = "mumei.external-check-claim/v1"
PROFILE_VERSION = "translator-acceptance/v1"
INCOMPLETE_BLOCKERS = frozenset({"kernel_error", "kernel_not_run", "axiom_audit_error", "axiom_audit_not_run"})


def _json_bytes(value: dict[str, Any]) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")


def _sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _reported_outcome(report: dict[str, Any], incomplete_blockers: list[str]) -> str:
    blockers = {reason for result in report["results"] for reason in result["blocking_reasons"]}
    if blockers.difference(incomplete_blockers):
        return "failed"
    summary = report["summary"]
    if blockers or summary["omitted_pairs"] or not summary["total_pairs"]:
        return "inconclusive"
    return "passed"


def toolchain_bytes(
    translator_version: str, bridge_lemma_hash: str, integer_inventory_sha256: str | None,
) -> bytes:
    # Translator/lemma drift is one source of the consumer's generalized stale
    # state. The evaluator still owns stale_translator_or_bridge_inventory.
    return _json_bytes({
        "translator_version": translator_version,
        "bridge_lemma_hash": bridge_lemma_hash,
        "integer_inventory_sha256": integer_inventory_sha256,
        "python_implementation": sys.implementation.name,
        "python_version": list(sys.version_info),
    })


def options_bytes(report_only: bool) -> bytes:
    return _json_bytes({"report_only": report_only})


def profile_bytes(report_schema: str) -> bytes:
    return _json_bytes({
        "profile": PROFILE_VERSION,
        "report_schema": report_schema,
        "incomplete_blocking_reasons": sorted(INCOMPLETE_BLOCKERS),
    })


def write_claim_bundle(
    directory: Path,
    *,
    evidence_sha256: str,
    report: dict[str, Any],
    report_bytes: bytes,
    toolchain: bytes,
    options: bytes,
    profile: bytes,
) -> None:
    claim = _json_bytes({
        "schema": CLAIM_SCHEMA,
        "check": "translator_acceptance",
        "freshness_key": {
            "artifact_sha256": evidence_sha256,
            "toolchain_sha256": _sha256(toolchain),
            "options_sha256": _sha256(options),
            "profile_sha256": _sha256(profile),
        },
        "provenance": {"report_sha256": _sha256(report_bytes)},
        "reported_outcome": _reported_outcome(report, json.loads(profile)["incomplete_blocking_reasons"]),
    })
    directory.mkdir(parents=True, exist_ok=False)
    for name, raw in (
        ("report.json", report_bytes),
        ("toolchain.json", toolchain),
        ("options.json", options),
        ("profile.json", profile),
    ):
        (directory / name).write_bytes(raw)
    pending = directory / ".claim.json.pending"
    pending.write_bytes(claim)
    pending.rename(directory / "claim.json")
