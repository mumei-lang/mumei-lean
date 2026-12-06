from datetime import date
from types import SimpleNamespace

import pytest

from check_test_lane_registration import ROOT, OfflineCoverage, coverage_errors, live_commands, load_exemptions


def test_live_lane_commands_are_read_from_workflows():
    commands = list(live_commands(ROOT))
    assert any("tests/test_lean_bridge_e2e.py" in command for command in commands)
    assert ["tests/test_authorization_model.py", "-q"] in commands


def test_skipped_and_deselected_nodes_must_be_accounted_for():
    coverage = OfflineCoverage()
    coverage.pytest_itemcollected(SimpleNamespace(nodeid="tests/test_a.py::test_live"))
    assert coverage.collected_files == {"tests/test_a.py"}
    coverage.pytest_deselected([SimpleNamespace(nodeid="live"), SimpleNamespace(nodeid="orphan")])
    coverage.pytest_runtest_logreport(SimpleNamespace(nodeid="exempt", when="setup", skipped=True))
    coverage.pytest_runtest_logreport(SimpleNamespace(nodeid="offline", when="call", skipped=False))
    coverage.pytest_runtest_logreport(SimpleNamespace(nodeid="xfail", when="call", skipped=True, wasxfail="known"))
    assert coverage_errors(coverage.unexecuted, {"live"}, {"exempt", "stale"}) == [
        "No CI pytest lane: orphan",
        "Stale CI lane exemption: stale",
    ]


@pytest.mark.parametrize("today", [date(2027, 3, 6), date(2027, 3, 7)])
def test_exemptions_expire(tmp_path, today):
    path = tmp_path / "exemptions.yaml"
    nodeid = "tests/test_example.py::test_live"
    path.write_text(
        f"- reason: Lake setup\n  owner: maintainer\n  review_date: '2027-03-06'\n  tests: ['{nodeid}']\n",
        encoding="utf-8",
    )
    if today > date(2027, 3, 6):
        with pytest.raises(ValueError, match="Expired"):
            load_exemptions(path, today)
    else:
        assert load_exemptions(path, today) == {nodeid}
