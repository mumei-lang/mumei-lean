from __future__ import annotations

from pathlib import Path

import pytest
import yaml

_WORKFLOWS_DIR = Path(__file__).parent.parent / ".github" / "workflows"


def _workflow_files() -> list[Path]:
    if not _WORKFLOWS_DIR.exists():
        return []
    return sorted({*_WORKFLOWS_DIR.glob("*.yml"), *_WORKFLOWS_DIR.glob("*.yaml")})


@pytest.mark.parametrize(
    "workflow_file",
    _workflow_files(),
    ids=lambda p: p.name,
)
def test_workflow_jobs_have_timeout_minutes(workflow_file: Path) -> None:
    """Every job in .github/workflows must declare timeout-minutes."""
    data = yaml.safe_load(workflow_file.read_text(encoding="utf-8")) or {}
    jobs = data.get("jobs", {})
    assert jobs, f"{workflow_file.name} has no jobs"
    for job_name, job_config in jobs.items():
        assert "timeout-minutes" in job_config, (
            f"job {job_name!r} in {workflow_file.name} is missing timeout-minutes"
        )


def test_weekly_bridge_scan_separates_artifacts_from_exit_status() -> None:
    data = yaml.safe_load(
        (_WORKFLOWS_DIR / "lean-bridge-ci.yml").read_text(encoding="utf-8")
    )
    steps = data["jobs"]["bridge"]["steps"]
    by_name = {step.get("name"): step for step in steps}

    run_step = by_name["Run bridge scan"]
    assert "--ci-mode" not in run_step["run"]
    assert "bridge_rc=$?" in run_step["run"]
    assert 'echo "bridge_rc=$bridge_rc" >> "$GITHUB_OUTPUT"' in run_step["run"]

    validate_step = by_name["Validate and render scan status"]
    assert validate_step.get("if") == "always()"
    assert "execution object" in validate_step["run"]
    assert "bridge-execution.schema.json" in validate_step["run"]
    assert '"incomplete"' in validate_step["run"]
    assert '"degraded"' in validate_step["run"]
    assert '"completed"' in validate_step["run"]

    upload_step = by_name["Upload artifacts"]
    assert upload_step.get("if") == "always()"

    propagate_step = by_name["Propagate bridge exit status"]
    assert propagate_step.get("if") == "always()"
    assert 'exit "$bridge_rc"' in propagate_step["run"]

    heredoc_lines: list[str] = []
    inside = False
    for line in validate_step["run"].splitlines():
        if line == "python - <<'PY'":
            inside = True
            continue
        if inside and line == "PY":
            break
        if inside:
            heredoc_lines.append(line)
    compile("\n".join(heredoc_lines), "<lean-bridge-ci>", "exec")
