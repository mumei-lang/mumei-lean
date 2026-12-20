"""Check the finite single-step model and run its executable examples."""

import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
MODULE = "MumeiLean.ExactStepModel"


def test_exact_step_model_declares_both_directions():
    source = (ROOT / "MumeiLean" / "ExactStepModel.lean").read_text()
    for declaration in (
        "inductive TargetProfile",
        "inductive ObservationGranularity",
        "theorem exec_implies_rel",
        "theorem rel_implies_replay",
        "theorem unsupported_not_exact",
        "theorem observe_agrees_under_replay",
    ):
        assert re.search(rf"^{declaration}\b", source, re.MULTILINE)
    assert not re.search(r"\b(sorry|admit|axiom)\b", source)
    assert "| .unsupported .. => .unsupported" in source


@pytest.mark.lake_available
def test_exact_step_model_live(lake_available):
    driver = ROOT / "tests" / "fixtures" / "exact_step_model_driver.lean"
    for args in (["build", MODULE], ["env", "lean", "-DwarningAsError=true", str(driver)]):
        result = subprocess.run(
            ["lake", *args],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=120,
        )
        diagnostics = result.stdout + result.stderr
        assert result.returncode == 0, diagnostics
        assert "declaration uses 'sorry'" not in diagnostics
        if args[0] == "env":
            for theorem in (
                "exec_implies_rel",
                "rel_implies_replay",
                "unsupported_not_exact",
                "observe_agrees_under_replay",
            ):
                assert f"'{MODULE}.{theorem}' does not depend on any axioms" in diagnostics
