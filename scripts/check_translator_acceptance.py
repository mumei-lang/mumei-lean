#!/usr/bin/env python3
"""Validate translator replay evidence and emit an acceptance report.

The report separates kernel acceptance, semantic equivalence, translator
freshness, axiom-audit status, replay integrity, and agent-generated proof
provenance. It never infers production translator correctness from a passing
kernel or certificate gate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

try:
    from .external_check_claim import write_claim_bundle
    from .translator_acceptance import (
        acceptance_report_json,
        evaluate_replay_evidence,
        read_integer_inventory,
        strict_json_loads,
        validate_replay_evidence,
    )
except ImportError:  # pragma: no cover - direct script execution
    from external_check_claim import write_claim_bundle  # type: ignore
    from translator_acceptance import (  # type: ignore
        acceptance_report_json,
        evaluate_replay_evidence,
        read_integer_inventory,
        strict_json_loads,
        validate_replay_evidence,
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Validate mumei-lean translator replay evidence and write an "
            "acceptance-surface report. This checker does not prove production "
            "translator correctness or semantic preservation."
        )
    )
    parser.add_argument("evidence", type=Path, help="translator replay evidence JSON")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument(
        "--output",
        type=Path,
        help="write the acceptance report JSON here instead of stdout",
    )
    outputs.add_argument(
        "--claim-dir",
        type=Path,
        help="write the acceptance report, input manifests and historical claim to a new directory",
    )
    parser.add_argument(
        "--report-only",
        action="store_true",
        help="emit the report but exit zero even when certificate promotion is blocked",
    )
    return parser


def main() -> int:
    args = build_parser().parse_args()
    try:
        raw = args.evidence.read_bytes()
    except OSError as exc:
        print(f"error: cannot read evidence: {exc}", file=sys.stderr)
        return 2
    try:
        payload = strict_json_loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        print(f"error: evidence is not valid JSON: {exc}", file=sys.stderr)
        return 2

    problems = validate_replay_evidence(payload)
    if problems:
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        return 2

    evidence_sha256 = hashlib.sha256(raw).hexdigest()
    integer_inventory = read_integer_inventory(payload)
    report = evaluate_replay_evidence(
        payload, evidence_sha256=evidence_sha256, integer_inventory=integer_inventory,
    )
    rendered = acceptance_report_json(report)
    if args.claim_dir is not None:
        try:
            write_claim_bundle(
                args.claim_dir, evidence_sha256=evidence_sha256,
                report=report, report_bytes=rendered.encode("utf-8"),
                report_only=args.report_only, integer_inventory_sha256=integer_inventory.sha256,
            )
        except OSError:
            print("error: cannot write claim bundle to a new directory", file=sys.stderr)
            return 2
    elif args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")

    if args.report_only or (
        report["summary"]["certificate_promotion_blocked"] == 0
        and report["summary"]["omitted_pairs"] == 0
    ):
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
