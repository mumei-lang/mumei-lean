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
    from .external_check_claim import options_bytes, profile_bytes, toolchain_bytes, write_claim_bundle
    from .translator_acceptance import (
        ACCEPTANCE_REPORT_SCHEMA,
        BRIDGE_LEMMA_HASH,
        TRANSLATOR_VERSION,
        acceptance_report_json,
        evaluate_replay_evidence,
        read_integer_inventory,
        strict_json_loads,
        validate_replay_evidence,
    )
except ImportError:  # pragma: no cover - direct script execution
    from external_check_claim import options_bytes, profile_bytes, toolchain_bytes, write_claim_bundle  # type: ignore
    from translator_acceptance import (  # type: ignore
        ACCEPTANCE_REPORT_SCHEMA,
        BRIDGE_LEMMA_HASH,
        TRANSLATOR_VERSION,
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
    except OSError:
        print("error: cannot read evidence", file=sys.stderr)
        return 2
    try:
        payload = strict_json_loads(raw.decode("utf-8"))
    except (ValueError, RecursionError) as exc:
        detail = f": {exc}" if args.claim_dir is None else ""
        print(f"error: evidence is not valid JSON{detail}", file=sys.stderr)
        return 2

    problems = validate_replay_evidence(payload)
    if problems:
        if args.claim_dir is None:
            for problem in problems:
                print(f"error: {problem}", file=sys.stderr)
        else:
            print("error: invalid replay evidence", file=sys.stderr)
        return 2

    evidence_sha256 = hashlib.sha256(raw).hexdigest()
    integer_inventory = read_integer_inventory(payload)
    report_only = args.report_only
    expectations = {}
    if args.claim_dir is not None:
        toolchain = toolchain_bytes(TRANSLATOR_VERSION, BRIDGE_LEMMA_HASH, integer_inventory.sha256)
        options = options_bytes(report_only)
        profile = profile_bytes(ACCEPTANCE_REPORT_SCHEMA)
        toolchain_inputs = json.loads(toolchain)
        expectations = {
            "expected_translator_version": toolchain_inputs["translator_version"],
            "expected_bridge_lemma_hash": toolchain_inputs["bridge_lemma_hash"],
        }
        report_only = json.loads(options)["report_only"]
    try:
        report = evaluate_replay_evidence(
            payload, evidence_sha256=evidence_sha256, integer_inventory=integer_inventory, **expectations,
        )
        rendered = acceptance_report_json(report)
        if args.claim_dir is not None:
            rendered_bytes = rendered.encode("utf-8")
    except (ValueError, RecursionError):
        if args.claim_dir is None:
            raise
        print("error: cannot evaluate replay evidence", file=sys.stderr)
        return 2
    if args.claim_dir is not None:
        try:
            write_claim_bundle(
                args.claim_dir, evidence_sha256=evidence_sha256,
                report=report, report_bytes=rendered_bytes,
                toolchain=toolchain, options=options, profile=profile,
            )
        except (OSError, ValueError):
            print("error: cannot write claim bundle to a new directory", file=sys.stderr)
            return 2
    elif args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")

    if report_only or (
        report["summary"]["certificate_promotion_blocked"] == 0
        and report["summary"]["omitted_pairs"] == 0
    ):
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
