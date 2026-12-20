"""Check the profile transfer vocabulary and its Lean proofs."""

import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
MODULE = "MumeiLean.ProfileMonotonicity"
DRIVER = ROOT / "tests" / "fixtures" / "profile_monotonicity_driver.lean"
THEOREMS = (
    "inclusion_preserves_step",
    "inclusion_preserves_trace",
    "subset_sufficiency_step",
    "subset_sufficiency_trace",
    "inclusion_and_closure_equiv_on_narrow",
    "narrow_to_wide_inclusion",
    "narrow_to_wide_closed",
    "narrow_to_wide_trace",
    "wide_to_narrow_trace",
    "counterexample_inclusion_without_closure",
    "counterexample_closure_without_inclusion",
)


def test_profile_monotonicity_declares_transfer_and_counterexamples():
    source = (ROOT / "MumeiLean" / "ProfileMonotonicity.lean").read_text()
    for declaration in (
        "inductive EvidenceLevel",
        "def EvidenceLevel.le",
        "inductive NondetWidth",
        "def NondetWidth.le",
        "structure Profile",
        "inductive ExecTrace",
        "def ProgramInScope",
        "structure ProfileInclusion",
        "def NarrowClosed",
        "def narrowAluProfile",
        "def wideExactProfile",
        "def wideLeakyProfile",
        "def wideDroppingProfile",
        *(f"theorem {theorem}" for theorem in THEOREMS),
    ):
        assert re.search(rf"^{re.escape(declaration)}\b", source, re.MULTILINE), declaration
    for text in (source, DRIVER.read_text()):
        assert not re.search(r"\b(sorry|admit|axiom)\b", text)


@pytest.mark.lake_available
def test_profile_monotonicity_live(lake_available):
    for args in (["build", MODULE], ["env", "lean", "-DwarningAsError=true", str(DRIVER)]):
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
            for theorem in THEOREMS:
                assert f"'{MODULE}.{theorem}' does not depend on any axioms" in diagnostics
