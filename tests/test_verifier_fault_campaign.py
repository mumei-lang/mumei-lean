import json
import subprocess
import sys
from pathlib import Path

import pytest

import verifier_fault_campaign as campaign

DOMAINS = (
    "escalation_classification",
    "certificate_io",
    "result_classification",
)
CLI = Path(campaign.__file__)


@pytest.fixture
def fixtures():
    return json.loads(campaign.DEFAULT_FIXTURES.read_text(encoding="utf-8"))


def run_cli(*args, cwd=None):
    return subprocess.run(
        [sys.executable, str(CLI), *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )


def write_fixtures(tmp_path, fixtures):
    path = tmp_path / "fixtures.json"
    path.write_text(json.dumps(fixtures), encoding="utf-8")
    return path


def remove_rejected_control(fixtures):
    controls = fixtures["result_classification"]["controls"]
    controls[:] = [control for control in controls if control["proof_status"] != "rejected"]


@pytest.mark.parametrize("domain", DOMAINS)
def test_every_bundled_fault_is_detected(fixtures, domain):
    report = campaign.run_campaign(fixtures, [domain])
    clean = report["baseline"][domain]
    assert clean["passed"] is True
    assert clean["control_count"] >= 2
    assert clean["mismatched_controls"] == []
    results = report["results"]
    assert len(results) >= 2
    assert {result["domain"] for result in results} == {domain}
    for result in results:
        assert result["outcome"] == "detected"
        assert result["reason"]
        assert result["details"]["mismatched_controls"]


def test_undetected_when_controls_do_not_exercise_fault(fixtures):
    domain = "result_classification"
    remove_rejected_control(fixtures)
    results = campaign.run_campaign(fixtures, [domain])["results"]
    assert results[0]["outcome"] == "undetected"
    assert results[0]["reason"] == results[0]["details"]["undetected_reason"]
    assert results[0]["reason"]
    assert results[0]["details"]["mismatched_controls"] == []
    assert results[1]["outcome"] == "detected"


def test_omitted_probe_includes_reason(fixtures):
    domain = "certificate_io"
    fixtures[domain]["faults"][0]["omitted_reason"] = "not enabled for this fixture"
    first, second = campaign.run_campaign(fixtures, [domain])["results"]
    assert first["outcome"] == "omitted"
    assert first["reason"] == first["details"]["omitted_reason"] == "not enabled for this fixture"
    assert second["outcome"] == "detected"


def test_unknown_fault_is_incomplete(fixtures):
    domain = "certificate_io"
    fixtures[domain]["faults"][0]["fault_id"] = "unknown_fault"
    first, second = campaign.run_campaign(fixtures, [domain])["results"]
    assert first["outcome"] == "incomplete"
    assert first["reason"] == first["details"]["error"] == "unknown synthetic fault"
    assert second["outcome"] == "detected"


def test_fault_evaluation_error_is_incomplete(fixtures):
    domain = "escalation_classification"
    del fixtures[domain]["controls"][2]["bridge_lemma_hash"]
    report = campaign.run_campaign(fixtures, [domain])
    assert report["baseline"][domain]["passed"] is True
    first, second, third = report["results"]
    assert first["outcome"] == third["outcome"] == "detected"
    assert second["outcome"] == "incomplete"
    assert second["details"]["error"] == "fault evaluation failed (KeyError)"


@pytest.mark.parametrize("failure_at", [None, "rewrite_verdict"], ids=["baseline", "probe"])
def test_adapter_exception_preserves_diagnostics(fixtures, monkeypatch, capsys, failure_at):
    domain = "certificate_io"
    adapter, supported = campaign.ADAPTERS[domain]
    sentinel = "FAKE_SECRET_SENTINEL"

    def failing_adapter(control, fault):
        if fault == failure_at:
            raise RuntimeError(sentinel)
        return adapter(control, fault)

    monkeypatch.setitem(campaign.ADAPTERS, domain, (failing_adapter, supported))
    report = campaign.run_campaign(fixtures, [domain, "result_classification"])
    captured = capsys.readouterr()
    assert sentinel not in captured.out
    assert sentinel not in captured.err
    assert sentinel not in json.dumps(report)
    first, second, *other_domain = report["results"]
    assert first["outcome"] == "incomplete"
    if failure_at is None:
        assert report["baseline"][domain]["error"] == "baseline evaluation failed (RuntimeError)"
        assert second["outcome"] == "incomplete"
    else:
        assert first["details"]["error"] == "fault evaluation failed (RuntimeError)"
        assert second["outcome"] == "detected"
    assert all(result["outcome"] == "detected" for result in other_domain)


@pytest.mark.parametrize("baseline_case", ["empty", "missing", "constant", "wrong", "malformed"])
def test_broken_baseline_fails_closed(fixtures, baseline_case):
    domain = "result_classification"
    fixture = fixtures[domain]
    fixture["faults"][0]["omitted_reason"] = "explicit omission cannot hide a broken baseline"
    if baseline_case == "empty":
        fixture["controls"] = []
    elif baseline_case == "missing":
        del fixture["controls"]
    elif baseline_case == "constant":
        for control in fixture["controls"]:
            control["expected"] = "verified"
    elif baseline_case == "wrong":
        fixture["controls"][1]["expected"] = "verified"
    else:
        del fixture["controls"][1]["proof_status"]
    report = campaign.run_campaign(fixtures, [domain])
    baseline = report["baseline"][domain]
    assert baseline["passed"] is False
    assert baseline["error"]
    assert {result["outcome"] for result in report["results"]} == {"incomplete"}
    assert all(result["details"]["error"] for result in report["results"])


@pytest.mark.parametrize("field", ["fixture_id", "verdict", "proof_hash"])
def test_certificate_baseline_rejects_missing_record_fields(fixtures, field):
    domain = "certificate_io"
    control = fixtures[domain]["controls"][0]
    del control["record"][field]
    del control["expected"][field]
    report = campaign.run_campaign(fixtures, [domain])
    assert report["baseline"][domain]["passed"] is False
    assert {result["outcome"] for result in report["results"]} == {"incomplete"}


def test_report_schema_and_counts(fixtures):
    fixtures["certificate_io"]["faults"][0]["omitted_reason"] = "disabled"
    fixtures["certificate_io"]["faults"][1]["fault_id"] = "unknown_fault"
    remove_rejected_control(fixtures)
    report = campaign.run_campaign(fixtures, DOMAINS)
    assert report["schema_version"] == "1.0"
    assert report["repo"] == "mumei-lean"
    assert report["domains"] == list(DOMAINS)
    assert set(report["baseline"]) == set(report["summary"]["per_domain"]) == set(DOMAINS)
    assert report["summary"]["overall"] == {
        "detected": 4, "undetected": 1, "omitted": 1, "incomplete": 1, "total": 7,
    }
    for result in report["results"]:
        assert set(result) == {"fault_id", "domain", "description", "outcome", "reason", "details"}
        assert result["description"] and result["reason"]
    outcomes = {"detected", "undetected", "omitted", "incomplete"}
    parts = [(report["summary"]["overall"], report["results"])]
    parts.extend(
        (totals, [result for result in report["results"] if result["domain"] == domain])
        for domain, totals in report["summary"]["per_domain"].items()
    )
    for totals, results in parts:
        assert set(totals) == outcomes | {"total"}
        assert totals["total"] == len(results) == sum(totals[outcome] for outcome in outcomes)
        for outcome in outcomes:
            assert totals[outcome] == sum(result["outcome"] == outcome for result in results)


def test_cli_writes_deterministic_report_from_any_working_directory(tmp_path):
    output = tmp_path / "artifacts" / "report.json"
    first = run_cli("--fail-on-undetected", "--fail-on-incomplete", cwd=tmp_path)
    second = run_cli("--output", output, "--fail-on-undetected", "--fail-on-incomplete")
    assert first.returncode == 0, first.stderr
    assert second.returncode == 0, second.stderr
    assert second.stdout == ""
    assert output.read_bytes() == first.stdout.encode("utf-8")
    assert json.loads(first.stdout)["domains"] == list(DOMAINS)


def test_cli_domain_filter_is_order_independent():
    first = run_cli("--domains", "result_classification", "certificate_io")
    second = run_cli("--domains", "certificate_io", "result_classification", "result_classification")
    assert first.returncode == 0, first.stderr
    assert second.returncode == 0, second.stderr
    assert first.stdout == second.stdout
    report = json.loads(first.stdout)
    assert report["domains"] == ["certificate_io", "result_classification"]
    assert set(report["baseline"]) == {result["domain"] for result in report["results"]} == {
        "certificate_io", "result_classification",
    }
    assert report["summary"]["overall"]["total"] == 4


@pytest.mark.parametrize("args", [("--domains",), ("--domains", "not_a_domain")])
def test_cli_rejects_empty_or_invalid_domain_selection(args):
    result = run_cli(*args)
    assert result.returncode == 2
    assert "error: argument --domains:" in result.stderr
    assert result.stdout == ""


@pytest.mark.parametrize("domains", [(), ("unknown",), ("certificate_io", "unknown")])
def test_runner_rejects_empty_or_invalid_domain_selection(fixtures, domains):
    with pytest.raises(ValueError, match="expected a non-empty selection of known campaign domains"):
        campaign.run_campaign(fixtures, domains)


@pytest.mark.parametrize("outcome", ["undetected", "incomplete", "omitted"])
@pytest.mark.parametrize("flag", ["--fail-on-undetected", "--fail-on-incomplete", None])
def test_cli_exit_policy_writes_report_even_on_failure(tmp_path, fixtures, outcome, flag):
    domain = "result_classification"
    if outcome == "undetected":
        remove_rejected_control(fixtures)
    elif outcome == "incomplete":
        fixtures[domain]["faults"][0]["fault_id"] = "unknown_fault"
    else:
        fixtures[domain]["faults"][0]["omitted_reason"] = "disabled"
    output = tmp_path / "report.json"
    result = run_cli(
        "--fixtures", write_fixtures(tmp_path, fixtures),
        "--domains", domain, "--output", output, *([flag] if flag else []),
    )
    assert result.returncode == int(flag == f"--fail-on-{outcome}"), result.stderr
    assert json.loads(output.read_text(encoding="utf-8"))["summary"]["overall"][outcome] > 0


def test_cli_failed_baseline_is_nonzero_without_flags(tmp_path, fixtures):
    domain = "result_classification"
    fixtures[domain]["controls"] = []
    result = run_cli("--fixtures", write_fixtures(tmp_path, fixtures), "--domains", domain)
    assert result.returncode == 1, result.stderr
    report = json.loads(result.stdout)
    assert report["baseline"][domain]["passed"] is False
    assert report["summary"]["overall"]["incomplete"] == 2


@pytest.mark.parametrize(
    ("malformed", "message"),
    [
        ("not JSON", "could not read fixtures as UTF-8 JSON"),
        ('{"certificate_io": null, "certificate_io": {}}', "could not read fixtures as UTF-8 JSON"),
        ('{"certificate_io": {"x": 1, "x": 2}}', "could not read fixtures as UTF-8 JSON"),
        ('{"unused": NaN}', "could not read fixtures as UTF-8 JSON"),
        ('{"unused": Infinity}', "could not read fixtures as UTF-8 JSON"),
        ('{"unused": -Infinity}', "could not read fixtures as UTF-8 JSON"),
        ('{"unused": 1e999}', "could not read fixtures as UTF-8 JSON"),
        ("{}", "expected a non-empty fixture object with only known campaign domains"),
        ('{"unknown": {}}', "expected a non-empty fixture object with only known campaign domains"),
        ('{"result_classification": {}}', "missing fixture domain: certificate_io"),
        ('{"certificate_io": {"faults": []}}', "no fixture faults for domain: certificate_io"),
        (
            '{"certificate_io": {"faults": [{"fault_id": "x", "description": "toy", "omitted_reason": ""}]}}',
            "missing or invalid omitted_reason for domain: certificate_io",
        ),
        (
            '{"certificate_io": {"faults": [{"fault_id": "x", "description": "toy"},'
            '{"fault_id": "x", "description": "toy"}]}}',
            "duplicate fault ID for domain: certificate_io",
        ),
    ],
)
def test_cli_rejects_invalid_fixture_configuration(tmp_path, malformed, message):
    path = tmp_path / "invalid.json"
    path.write_text(malformed, encoding="utf-8")
    result = run_cli("--fixtures", path, "--domains", "certificate_io")
    assert result.returncode == 2
    assert message in result.stderr
    assert result.stdout == ""


def test_cli_reports_output_error(tmp_path):
    result = run_cli("--output", tmp_path)
    assert result.returncode == 2
    assert "could not write campaign report" in result.stderr
    assert result.stdout == ""


def test_cli_rejects_overly_nested_json_without_traceback(tmp_path):
    path = tmp_path / "nested.json"
    path.write_text("[" * 10_000 + "]" * 10_000, encoding="utf-8")
    result = run_cli("--fixtures", path)
    assert result.returncode == 2
    assert "could not read fixtures as UTF-8 JSON" in result.stderr
    assert "Traceback" not in result.stderr
    assert result.stdout == ""
