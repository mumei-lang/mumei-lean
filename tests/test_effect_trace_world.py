"""mumei#2117: Lean world-parameterized effect model and Rust conformance."""
from __future__ import annotations

import copy
import json
import re
import subprocess
from pathlib import Path

import pytest

import check_effect_trace_world as check

ROOT = Path(__file__).resolve().parents[1]
MODEL_SOURCE = ROOT / "MumeiLean" / "EffectTraceWorld.lean"
SOURCES = [MODEL_SOURCE, ROOT / check.RUNNER]
THEOREMS = [
    "statusOf_checked",
    "classify_status",
    "checked_no_failures",
    "checked_is_clean_capture",
    "checked_normal_termination",
    "kill_prefix_rejects_postconditions",
    "checked_world",
    "checked_world_all_answered",
    "checked_success_only_no_error",
    "checked_eof_observed",
    "checked_no_unresolved_requests",
    "checked_allowErrors",
]


def _corpus() -> dict:
    return json.loads(check.CORPUS.read_text(encoding="utf-8"))


def _expected(name: str) -> dict:
    (case,) = [case for case in _corpus()["cases"] if case["name"] == name]
    return case["expected"]


def test_model_has_no_proof_holes() -> None:
    for path in SOURCES:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text(encoding="utf-8"))


def test_every_theorem_is_audited() -> None:
    declared = re.findall(r"^theorem (\w+)", MODEL_SOURCE.read_text(encoding="utf-8"), re.MULTILINE)
    assert declared == THEOREMS


def test_corpus_inputs_match_generator() -> None:
    corpus = _corpus()
    assert corpus["schema_version"] == check.CORPUS_SCHEMA
    assert corpus["base_profile"] == check.BASE_PROFILE
    assert corpus["traces"] == check.TRACES
    assert [(c["name"], c["trace"], c["profile"]) for c in corpus["cases"]] == list(check.matrix(False))
    assert check.render(corpus) == check.CORPUS.read_text(encoding="utf-8")


def test_corpus_covers_every_outcome() -> None:
    reports = [case["expected"] for case in _corpus()["cases"]]
    assert {r["status"] for r in reports} == {"checked", "unchecked", "unsupported", "inconsistent"}
    names = re.search(r"def failureName.*?def statusName", (ROOT / check.RUNNER).read_text(), re.DOTALL)
    assert {f for r in reports for f in r["failures"]} == set(re.findall(r'=> "(\w+)"', names[0]))
    worlds = [r["world"] for r in reports if r["world"]]
    assert {u["kind"] for w in worlds for u in w["uncovered_responses"]} == {
        "error_response",
        "no_response",
        "aborted",
    }
    assert {e["kind"] for w in worlds for e in w["observed_effects"]} == {
        "request",
        "commit",
        "error_response",
    }


def test_full_matrix_covers_all_worlds() -> None:
    worlds = {json.dumps(profile.get("world"), sort_keys=True) for _, _, profile in check.matrix(True)}
    assert len(worlds) == 9


def test_corpus_pins_world_rules() -> None:
    """Expectations taken from the issue and mumei#2079, not from either checker."""
    tail = "normal_termination+eof_observed+no_unresolved_requests/invariants"
    ideal = "uninterrupted.available.success_only"
    errors = "uninterrupted.available.success_or_error"
    kill = "external_kill.available.success_only"
    killed = _expected(f"kill_prefix/{kill}/{tail}")
    assert killed["status"] != "checked"
    assert "kill_prefix_terminal_postconditions" in killed["failures"]
    assert killed["world"]["terminal_postconditions_evaluated"] is False
    beyond = _expected("error_normal/" + ideal + "/no_postconditions/invariants")
    assert beyond["status"] == "unchecked"
    assert beyond["failures"] == ["world_uncovered_responses"]
    handled = _expected(f"error_abnormal/{errors}/{tail}")
    assert "world_uncovered_responses" not in handled["failures"]
    assert handled["world"]["uncovered_responses"] == []
    assert _expected(f"valid/{ideal}/no_postconditions/invariants")["status"] == "checked"
    # A covered error still satisfies postconditions that do not require a normal exit.
    answered = _expected(f"error_abnormal/{errors}/no_unresolved_requests/invariants")
    assert answered["status"] == "checked"
    assert answered["world"]["terminal_postconditions_evaluated"] is True


def test_cli_argument_validation() -> None:
    for argv in (
        ["--profile", "p"],
        ["--write-corpus", "c"],
        ["--profile", "p", "--trace", "t"],
        ["--corpus", "c", "--mumei-bin", "m"],
    ):
        with pytest.raises(SystemExit) as error:
            check.main(argv)
        assert error.value.code == 2


def test_render_keeps_non_bmp_text_unescaped() -> None:
    corpus = _corpus() | {"traces": {"emoji": {"note": "\U0001f600"}}}
    rendered = check.render(corpus)
    assert "\U0001f600" in rendered and "\\ud83d" not in rendered
    assert json.loads(rendered) == corpus


def _replay(path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", "env", "lean", "--run", str(check.RUNNER), str(path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=300,
    )


def _build() -> None:
    subprocess.run(["lake", "build", check.MODEL], cwd=ROOT, check=True, timeout=600)


@pytest.mark.lake_available
def test_lean_build_and_axiom_audit(lake_available, tmp_path: Path) -> None:
    _build()
    driver = tmp_path / "Audit.lean"
    driver.write_text(
        f"import {check.MODEL}\n"
        + "".join(f"#print axioms {check.MODEL}.{name}\n" for name in THEOREMS),
        encoding="utf-8",
    )
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(driver)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.count("axiom") >= len(THEOREMS)
    used = {a.strip() for group in re.findall(r"axioms: \[([^\]]*)\]", result.stdout) for a in group.split(",")}
    assert used <= {"propext", "Quot.sound", "Classical.choice"}, result.stdout


@pytest.mark.lake_available
def test_lean_model_matches_recorded_rust_reports(lake_available) -> None:
    _build()
    result = _replay(check.CORPUS)
    assert result.returncode == 0, result.stderr
    assert f"{len(_corpus()['cases'])} cases, 0 mismatches" in result.stdout


@pytest.mark.lake_available
def test_lean_model_rejects_wrong_reports_and_inputs(lake_available, tmp_path: Path) -> None:
    _build()
    corpus = _corpus()
    kill = (
        "kill_prefix/external_kill.available.success_only/"
        "normal_termination+eof_observed+no_unresolved_requests/invariants"
    )
    (accepted,) = [copy.deepcopy(c) for c in corpus["cases"] if c["name"] == kill]
    valid = next(
        c for c in corpus["cases"] if c["expected"]["status"] == "checked" and c["expected"]["world"]
    )
    accepted["expected"] |= {"status": "checked", "failures": []}
    accepted["name"] = "kill-prefix-accepted"
    reordered = copy.deepcopy(valid)
    reordered["name"] = "effects-reordered"
    reordered["expected"]["world"]["observed_effects"].reverse()
    unknown = copy.deepcopy(valid) | {"name": "unknown-world-key"}
    unknown["profile"]["world"]["network"] = "up"
    unassumed = copy.deepcopy(valid) | {"name": "empty-assumption"}
    unassumed["profile"]["assumptions"] = {"os": [], "runtime": ["r"], "loader": ["l"]}
    unrechecked = copy.deepcopy(valid) | {"name": "recheck-without-procedure"}
    unrechecked["profile"]["consumer_recheck"] = {"state": "available", "procedure": None, "reason": "r"}
    bad = [accepted, reordered, unknown, unassumed, unrechecked]
    path = tmp_path / "corpus.json"
    path.write_text(json.dumps(corpus | {"cases": bad}), encoding="utf-8")
    result = _replay(path)
    assert result.returncode == 1, result.stdout
    assert f"{len(bad)} cases, {len(bad)} mismatches" in result.stdout
    for case in bad:
        assert case["name"] in result.stderr

    path.write_text(json.dumps(corpus | {"cases": []}), encoding="utf-8")
    assert _replay(path).returncode == 2


@pytest.mark.lake_available
def test_non_bmp_request_ids_stay_distinct(lake_available, tmp_path: Path) -> None:
    _build()
    corpus = _corpus()
    case = next(c for c in corpus["cases"] if c["trace"] == "valid" and c["expected"]["status"] == "checked")
    events = copy.deepcopy(corpus["traces"]["valid"]["events"])
    for event in events:
        if event["request_id"]:
            event["request_id"] = {"r1": "\U0001f600", "r2": "\U0001f601"}[event["request_id"]]
    corpus["traces"]["valid"]["events"] = events
    path = tmp_path / "corpus.json"
    path.write_text(check.render(corpus | {"cases": [case]}), encoding="utf-8")
    result = _replay(path)
    assert result.returncode == 0, result.stderr
