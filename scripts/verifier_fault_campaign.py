"""Measure detection in fixed synthetic adapters without running Lean or the bridge."""

from __future__ import annotations

import argparse
import io
import json
import math
import sys
from pathlib import Path

DEFAULT_FIXTURES = (
    Path(__file__).resolve().parents[1]
    / "tests/fixtures/verifier_fault_campaign/campaign_fixtures.json"
)
OUTCOMES = ("detected", "undetected", "omitted", "incomplete")


def classify_result(control, fault):
    labels = {"closed": "verified", "rejected": "failed", "timed_out": "unresolved"}
    if fault == "rejected_label":
        labels["rejected"] = "unresolved"
    if fault == "timeout_label":
        labels["timed_out"] = "failed"
    return labels[control["proof_status"]]


def roundtrip_certificate(control, fault):
    record = control["record"]
    if not isinstance(record, dict) or any(
        not isinstance(record.get(field), str) or not record[field].strip()
        for field in ("fixture_id", "verdict", "proof_hash")
    ):
        raise ValueError("malformed synthetic certificate record")
    buffer = io.StringIO()
    record = record.copy()
    if fault == "rewrite_verdict":
        record["verdict"] = "different-toy-verdict"
    json.dump(record, buffer)
    buffer.seek(0)
    decoded = json.load(buffer)
    if fault == "rewrite_proof_hash":
        decoded["proof_hash"] = "different-toy-proof-marker"
    return decoded


def classify_escalation(control, fault):
    route = {"decided": "not_needed", "unknown": "lean_candidate"}[control["observation"]]
    if route == "lean_candidate" and fault == "drop_unknown_route":
        return "not_needed"
    if route != "lean_candidate":
        return route
    # These are symbolic fixture markers, not actual bridge versions or digests.
    if fault != "ignore_translator_version" and control["translator_version"] != "toy-v2":
        return "stale_translator"
    if fault != "ignore_lemma_hash" and control["bridge_lemma_hash"] != "toy-lemma-current":
        return "stale_lemma"
    return route


ADAPTERS = {
    "escalation_classification": (
        classify_escalation,
        {"drop_unknown_route", "ignore_translator_version", "ignore_lemma_hash"},
    ),
    "certificate_io": (
        roundtrip_certificate,
        {"rewrite_verdict", "rewrite_proof_hash"},
    ),
    "result_classification": (classify_result, {"rejected_label", "timeout_label"}),
}


def mismatches(adapter, controls, fault=None):
    mismatched = []
    for index, control in enumerate(controls):
        expected = control["expected"]
        observed = adapter(control, fault)
        if type(observed) is not type(expected) or observed != expected:
            mismatched.append(index)
    return mismatched


def check_baseline(adapter, controls):
    if not isinstance(controls, list) or len(controls) < 2:
        return {"passed": False, "error": "baseline requires at least two controls"}
    try:
        expected = [control["expected"] for control in controls]
        if all(value == expected[0] for value in expected):
            return {"passed": False, "error": "baseline requires distinct expected results"}
        differences = mismatches(adapter, controls)
    except Exception as exc:
        # Keep adapter exception messages out of the report.
        return {"passed": False, "error": f"baseline evaluation failed ({type(exc).__name__})"}
    result = {
        "passed": not differences,
        "control_count": len(controls),
        "mismatched_controls": differences,
    }
    if differences:
        result["error"] = "clean adapter disagreed with fixture expectations"
    return result


def probe(domain, case, controls, baseline):
    adapter, supported = ADAPTERS[domain]
    result = {
        "fault_id": case["fault_id"],
        "domain": domain,
        "description": case["description"],
        "details": {},
    }
    if not baseline["passed"]:
        outcome, reason_key, reason = "incomplete", "error", "clean baseline did not pass"
    elif "omitted_reason" in case:
        outcome, reason_key, reason = "omitted", "omitted_reason", case["omitted_reason"]
    elif case["fault_id"] not in supported:
        outcome, reason_key, reason = "incomplete", "error", "unknown synthetic fault"
    else:
        try:
            differences = mismatches(adapter, controls, case["fault_id"])
        except Exception as exc:
            outcome, reason_key = "incomplete", "error"
            reason = f"fault evaluation failed ({type(exc).__name__})"
        else:
            result["details"]["mismatched_controls"] = differences
            if differences:
                outcome, reason_key, reason = "detected", None, "fault changed a control result"
            else:
                outcome, reason_key = "undetected", "undetected_reason"
                reason = "fault did not change any control result"
    if reason_key:
        result["details"][reason_key] = reason
    return dict(result, outcome=outcome, reason=reason)


def read_domain(fixtures, domain):
    if not isinstance(fixtures, dict) or not isinstance(fixtures.get(domain), dict):
        raise ValueError(f"missing fixture domain: {domain}")
    fixture = fixtures[domain]
    faults = fixture.get("faults")
    if not isinstance(faults, list) or not faults:
        raise ValueError(f"no fixture faults for domain: {domain}")
    seen = set()
    for case in faults:
        if not isinstance(case, dict):
            raise ValueError(f"invalid fault entry for domain: {domain}")
        required = ("fault_id", "description")
        if "omitted_reason" in case:
            required += ("omitted_reason",)
        for key in required:
            if not isinstance(case.get(key), str) or not case[key].strip():
                raise ValueError(f"missing or invalid {key} for domain: {domain}")
        if case["fault_id"] in seen:
            raise ValueError(f"duplicate fault ID for domain: {domain}")
        seen.add(case["fault_id"])
    return fixture.get("controls"), faults


def counts(results):
    totals = dict.fromkeys(OUTCOMES, 0)
    for result in results:
        totals[result["outcome"]] += 1
    return dict(totals, total=len(results))


def run_campaign(fixtures, domains):
    domains = set(domains)
    if not domains or domains.difference(ADAPTERS):
        raise ValueError("expected a non-empty selection of known campaign domains")
    if not isinstance(fixtures, dict) or not fixtures or set(fixtures).difference(ADAPTERS):
        raise ValueError("expected a non-empty fixture object with only known campaign domains")
    # Always follow catalogue order so equivalent domain selections produce identical reports.
    selected = [domain for domain in ADAPTERS if domain in domains]
    baseline, per_domain, results = {}, {}, []
    for domain in selected:
        controls, faults = read_domain(fixtures, domain)
        baseline[domain] = check_baseline(ADAPTERS[domain][0], controls)
        probes = [probe(domain, case, controls, baseline[domain]) for case in faults]
        per_domain[domain] = counts(probes)
        results.extend(probes)
    return {
        "schema_version": "1.0",
        "repo": "mumei-lean",
        "domains": selected,
        "baseline": baseline,
        "summary": {"overall": counts(results), "per_domain": per_domain},
        "results": results,
    }


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate fixture key")
        result[key] = value
    return result


def reject_nonfinite_json(_constant):
    raise ValueError("non-finite fixture value")


def finite_json_float(raw):
    value = float(raw)
    if not math.isfinite(value):
        reject_nonfinite_json(raw)
    return value


def build_parser():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", type=Path, default=DEFAULT_FIXTURES, help="Read synthetic controls and faults from this JSON file.")
    parser.add_argument("--output", type=Path, help="Write JSON to this path instead of stdout.")
    parser.add_argument("--domains", nargs="+", choices=tuple(ADAPTERS), default=tuple(ADAPTERS), help="Run only the selected synthetic domains.")
    parser.add_argument("--fail-on-undetected", action="store_true", help="Exit nonzero if any fault is undetected.")
    parser.add_argument("--fail-on-incomplete", action="store_true", help="Exit nonzero if any fault is incomplete. A failed baseline is always fatal.")
    return parser


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        fixtures = json.loads(
            args.fixtures.read_text(encoding="utf-8"),
            object_pairs_hook=unique_json_object,
            parse_constant=reject_nonfinite_json,
            parse_float=finite_json_float,
        )
    except (OSError, ValueError, RecursionError):
        parser.error("could not read fixtures as UTF-8 JSON")
    try:
        report = run_campaign(fixtures, args.domains)
    except ValueError as exc:
        parser.error(str(exc))
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        try:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered, encoding="utf-8")
        except OSError:
            parser.error("could not write campaign report")
    else:
        sys.stdout.write(rendered)

    summary = report["summary"]["overall"]
    return int(
        any(not baseline["passed"] for baseline in report["baseline"].values())
        or (args.fail_on_undetected and summary["undetected"] > 0)
        or (args.fail_on_incomplete and summary["incomplete"] > 0)
    )


if __name__ == "__main__":
    raise SystemExit(main())
