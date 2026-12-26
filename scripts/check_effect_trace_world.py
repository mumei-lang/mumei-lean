"""Compare mumei's effect trace classifier with the independent Lean model.

Without arguments the committed corpus is checked. ``--mumei-bin`` runs the full
input matrix through a built ``mumei`` binary first, and ``--write-corpus``
regenerates the committed subset from it. ``--profile``/``--trace`` with
``--mumei-bin`` compare one input pair.

This is a diagnostic: it exports no certificate and promotes no atom.
"""
from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests" / "fixtures" / "effect_trace_world" / "corpus.json"
MODEL = "MumeiLean.EffectTraceWorld"
RUNNER = Path("MumeiLean") / "EffectTraceWorld" / "Check.lean"
CORPUS_SCHEMA = "mumei.effect-trace-world-corpus/v1"
BOUNDARY = (
    "finite runtime observation only: checked means this trace satisfies the declared "
    "narrow profile, not that all executions satisfy it deductively; profile-external "
    "behavior, OS/filesystem semantics, runtime capture completeness, loader behavior and "
    "producer authenticity remain outside the check unless separately evidenced"
)
INVARIANTS = [
    "request_precedes_response",
    "response_requires_request",
    "at_most_one_response_per_request",
    "no_request_after_eof",
]
POSTCONDITIONS = ["normal_termination", "eof_observed", "no_unresolved_requests"]
BASE_PROFILE = {
    "schema_version": "mumei.effect-trace-profile/v1",
    "profile_id": "line-read-world-conformance",
    "effect_domain": "single_file_line_read.v1",
    "operation": "read_all_lines",
    "event_vocabulary": {
        "request": "file_line_read_request",
        "response": "file_line_read_response",
        "internal": "internal_state_transition",
    },
    "always_invariants": INVARIANTS,
    "terminal_postconditions": [],
    "assumptions": {"os": ["opaque paths"], "runtime": ["single thread"], "loader": ["external"]},
    "consumer_recheck": {"state": "unavailable", "procedure": None, "reason": "conformance input"},
    "boundary": BOUNDARY,
}


def _event(sequence, kind, request_id, arguments=None, result=None, **overrides):
    internal = kind == "internal_state_transition"
    event = {
        "sequence": sequence,
        "visibility": "internal" if internal else "observable",
        "kind": kind,
        "effect": "internal" if internal else "file_line_read",
        "request_id": request_id,
        "arguments": arguments,
        "result": result,
    }
    return event | overrides


def _request(sequence, request_id, path="input.txt", **overrides):
    return _event(sequence, "file_line_read_request", request_id, {"path": path}, **overrides)


def _response(sequence, request_id, status="ok", **overrides):
    result = {"status": status}
    if status == "ok":
        result["line"] = "first"
    if status == "error":
        result["error"] = "fixture_error"
    return _event(sequence, "file_line_read_response", request_id, result=result, **overrides)


def _capture(**overrides):
    return {
        "observation_kind": "finite_runtime_observation",
        "runtime_observed": True,
        "capture_complete": True,
        "producer": "conformance-matrix",
    } | overrides


def _trace(events, termination="normal", **capture):
    return {
        "events": events,
        "termination": {"kind": termination, "detail": None},
        "capture": _capture(**capture),
    }


LINE = [_request(1, "r1"), _response(3, "r1")]
INTERNAL = _event(2, "internal_state_transition", None, {"note": "cache"})
VALID = [LINE[0], INTERNAL, LINE[1], _request(4, "r2"), _response(5, "r2", "eof")]
PENDING = [*LINE, _request(4, "r2")]
ERROR = [*LINE, _request(4, "r2"), _response(5, "r2", "error")]
U64_MAX = 2**64 - 1

TRACES = {
    "valid": _trace(VALID),
    "valid_abnormal": _trace(VALID, "abnormal"),
    "kill_after_eof": _trace(VALID, "external_intervention"),
    "kill_prefix": _trace(PENDING, "external_intervention"),
    "kill_prefix_answered": _trace(LINE, "external_intervention"),
    "kill_after_error": _trace(ERROR, "external_intervention"),
    "error_abnormal": _trace(ERROR, "abnormal"),
    "error_normal": _trace(ERROR),
    "no_response": _trace(PENDING),
    "errors_and_pending": _trace(
        [
            _request(1, "z"),
            _request(2, "a"),
            _response(3, "a", "error"),
            _request(4, "m"),
            _response(5, "m", "error"),
            _request(6, "b"),
        ]
    ),
    "no_eof": _trace(LINE),
    "empty": _trace([]),
    "response_without_request": _trace([_response(1, "r1", "error")]),
    "response_without_request_incomplete": _trace([_response(1, "r1")], capture_complete=False),
    "response_before_request": _trace([_response(1, "r1"), _request(2, "r1")]),
    "duplicate_response": _trace([*LINE, _response(4, "r1", "eof")]),
    "duplicate_request": _trace([*LINE, _request(4, "r1"), _response(5, "r1", "eof")]),
    "multiple_paths": _trace([*LINE, _request(4, "r2", "other.txt"), _response(5, "r2", "eof")]),
    "request_after_eof": _trace([*VALID, _request(6, "r3"), _response(7, "r3")]),
    "decreasing_sequence": _trace([_request(5, "r1"), _response(4, "r1", "eof")]),
    "repeated_sequence": _trace([_request(1, "r1"), _response(1, "r1", "eof")]),
    "internal_request": _trace([_request(1, "r1", visibility="internal"), _response(2, "r1", "eof")]),
    "observable_internal": _trace([INTERNAL | {"visibility": "observable"}, *LINE]),
    "unsupported_internal": _trace([INTERNAL | {"effect": "network"}]),
    "unsupported_kind": _trace([_event(1, "network_send", "r1", effect="network")]),
    "unsupported_and_inconsistent": _trace(
        [_event(1, "network_send", "r1", effect="network"), _response(2, "r2")], "abnormal"
    ),
    "null_request_id": _trace([_request(1, None)]),
    "padded_path": _trace([_request(1, "r1", "input.txt\u00a0"), _response(2, "r1", "eof")]),
    "extra_argument": _trace(
        [_request(1, "r1") | {"arguments": {"path": "input.txt", "mode": "r"}}, _response(2, "r1", "eof")]
    ),
    "unknown_status": _trace([_request(1, "r1"), _response(2, "r1", "partial")]),
    "extra_result_field": _trace(
        [_request(1, "r1"), _response(2, "r1") | {"result": {"status": "eof", "line": ""}}]
    ),
    "request_with_result": _trace([_request(1, "r1") | {"result": {"status": "eof"}}, _response(2, "r1", "eof")]),
    "response_with_arguments": _trace(
        [_request(1, "r1"), _response(2, "r1", "eof") | {"arguments": {"path": "input.txt"}}]
    ),
    "empty_error": _trace([_request(1, "r1"), _response(2, "r1") | {"result": {"status": "error", "error": ""}}]),
    "non_string_path": _trace([_request(1, "r1", 7), _response(2, "r1", "eof")]),
    "incomplete_capture_flag": _trace(PENDING, capture_complete=False),
    "incomplete_capture_termination": _trace(VALID, "incomplete_capture"),
    "runtime_not_observed": _trace(VALID, runtime_observed=False),
    "static_inference": _trace(VALID, observation_kind="static_inference"),
    "max_sequence": _trace([_request(U64_MAX, "r1")], "external_intervention"),
}

WORLDS = [None] + [
    {"scheduler": scheduler, "resources": resources, "service_response": response}
    for scheduler, resources, response in itertools.product(
        ["uninterrupted", "external_kill"],
        ["available", "unspecified"],
        ["success_only", "success_or_error"],
    )
]


def _world(scheduler="uninterrupted", resources="available", response="success_only"):
    return {"scheduler": scheduler, "resources": resources, "service_response": response}


def _world_name(world):
    return "no_world" if world is None else ".".join(world.values())


def matrix(full: bool):
    """Yield ``(name, trace_name, profile_overrides)``."""
    if full:
        selected = list(
            itertools.product(
                WORLDS,
                [[], *([p] for p in POSTCONDITIONS), POSTCONDITIONS],
                [INVARIANTS, []],
            )
        )
    else:
        selected = [
            (None, POSTCONDITIONS, INVARIANTS),
            (_world(), [], INVARIANTS),
            (_world(), POSTCONDITIONS, []),
            (_world(response="success_or_error"), POSTCONDITIONS, INVARIANTS),
            (_world(scheduler="external_kill"), POSTCONDITIONS, INVARIANTS),
            (_world(resources="unspecified"), [], INVARIANTS),
            (None, [], INVARIANTS),
            (_world(response="success_or_error"), ["no_unresolved_requests"], INVARIANTS),
            (_world(response="success_or_error"), ["eof_observed"], INVARIANTS),
        ]
    for trace_name, (world, postconditions, invariants) in itertools.product(TRACES, selected):
        profile = {"terminal_postconditions": postconditions, "always_invariants": invariants}
        if world is not None:
            profile["world"] = world
        name = "/".join(
            [
                trace_name,
                _world_name(world),
                "+".join(postconditions) or "no_postconditions",
                "invariants" if invariants else "no_invariants",
            ]
        )
        yield name, trace_name, profile


def normalize(report: dict) -> dict:
    return {
        "status": report["status"],
        "failures": [failure["kind"] for failure in report["failures"]],
        "runtime_observation_present": report["runtime_observation_present"],
        "total_event_count": report["total_event_count"],
        "observable_event_count": report["observable_event_count"],
        "internal_event_count": report["internal_event_count"],
        "world": report.get("world"),
    }


def rust_report(mumei_bin: Path, profile: Path, trace: Path) -> dict:
    result = subprocess.run(
        [str(mumei_bin), "evidence", "check-effect-trace", str(trace), "--profile", str(profile), "--json"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    try:
        report = json.loads(result.stdout)
        return normalize(report)
    except (json.JSONDecodeError, KeyError) as error:
        raise SystemExit(f"mumei produced no report (exit {result.returncode}): {result.stderr}") from error


def build_corpus(mumei_bin: Path, full: bool, work: Path) -> dict:
    base_trace = {
        "schema_version": "mumei.effect-trace/v1",
        "trace_id": "conformance",
        "subject": {"kind": "fixture", "identity": "conformance-matrix"},
        "boundary": BOUNDARY,
    } | _trace([])
    profile_path, trace_path = work / "profile.json", work / "trace.json"
    cases = []
    for name, trace_name, profile in matrix(full):
        profile_path.write_text(json.dumps(BASE_PROFILE | profile), encoding="utf-8")
        trace_path.write_text(json.dumps(base_trace | TRACES[trace_name]), encoding="utf-8")
        cases.append(
            {
                "name": name,
                "trace": trace_name,
                "profile": profile,
                "expected": rust_report(mumei_bin, profile_path, trace_path),
            }
        )
    return _corpus(BASE_PROFILE, base_trace, TRACES, cases)


def _corpus(base_profile, base_trace, traces, cases) -> dict:
    return {
        "schema_version": CORPUS_SCHEMA,
        "base_profile": base_profile,
        "base_trace": base_trace,
        "traces": traces,
        "cases": cases,
    }


def encode(value) -> str:
    # Lean's JSON parser does not join the surrogate pairs of ASCII-only output.
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def render(corpus: dict) -> str:
    """One trace or case per line, so regenerated corpora diff readably."""
    head = [f"{encode(key)}:{encode(corpus[key])}" for key in ("schema_version", "base_profile", "base_trace")]
    traces = ",\n".join(f"{encode(k)}:{encode(v)}" for k, v in corpus["traces"].items())
    cases = ",\n".join(encode(case) for case in corpus["cases"])
    return "{\n" + ",\n".join(head) + ',\n"traces":{\n' + traces + '\n},\n"cases":[\n' + cases + "\n]\n}\n"


def lean_check(corpus: Path) -> int:
    for args in (["build", MODEL], ["env", "lean", "--run", str(RUNNER), str(corpus.resolve())]):
        returncode = subprocess.run(["lake", *args], cwd=ROOT, timeout=600).returncode
        if returncode != 0:
            return returncode
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, help="replay this corpus instead of the committed one (not with --mumei-bin)")
    parser.add_argument("--mumei-bin", type=Path, help="built mumei binary to compare against")
    parser.add_argument("--write-corpus", type=Path, help="write the committed subset here and check it")
    parser.add_argument("--profile", type=Path, help="compare one profile (with --trace and --mumei-bin)")
    parser.add_argument("--trace", type=Path, help="compare one trace (with --profile and --mumei-bin)")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    single = args.profile is not None or args.trace is not None
    if single and not (args.profile and args.trace and args.mumei_bin):
        parser.error("--profile, --trace and --mumei-bin must be given together")
    if single and args.write_corpus:
        parser.error("--write-corpus cannot be combined with --profile/--trace")
    if args.write_corpus and not args.mumei_bin:
        parser.error("--write-corpus requires --mumei-bin")
    if args.corpus and args.mumei_bin:
        parser.error("--corpus replays recorded reports and cannot be combined with --mumei-bin")
    if not args.mumei_bin:
        return lean_check(args.corpus or CORPUS)

    mumei_bin = args.mumei_bin.resolve()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        if single:
            case = {
                "name": args.trace.name,
                "trace": "input",
                "profile": {},
                "expected": rust_report(mumei_bin, args.profile, args.trace),
            }
            profile = json.loads(args.profile.read_text(encoding="utf-8"))
            trace = json.loads(args.trace.read_text(encoding="utf-8"))
            corpus = _corpus(profile, trace, {"input": {}}, [case])
        else:
            corpus = build_corpus(mumei_bin, args.write_corpus is None, work)
        if args.write_corpus:
            args.write_corpus.write_text(render(corpus), encoding="utf-8")
            return lean_check(args.write_corpus)
        path = work / "corpus.json"
        path.write_text(render(corpus), encoding="utf-8")
        return lean_check(path)


if __name__ == "__main__":
    sys.exit(main())
