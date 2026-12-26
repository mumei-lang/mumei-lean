"""Run the offline pytest lane (MUMEI_LEAN_SKIP_LIVE=1) and check registration."""

from __future__ import annotations

import shlex
import subprocess
import sys
from datetime import date
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[1]
LIVE_JOBS = {
    "ci.yml": ("bridge-e2e",),
    "authorization-model.yml": (
        "authorization-model",
        "structural-lemmas",
        "effect-trace-world",
    ),
}


class OfflineCoverage:
    def __init__(self):
        self.collected_files: set[str] = set()
        self.unexecuted: set[str] = set()

    def pytest_itemcollected(self, item):
        self.collected_files.add(item.nodeid.split("::", 1)[0])

    def pytest_deselected(self, items):
        self.unexecuted.update(item.nodeid for item in items)

    def pytest_runtest_logreport(self, report):
        if report.when in {"setup", "call"} and report.skipped and not hasattr(report, "wasxfail"):
            self.unexecuted.add(report.nodeid)


def live_commands(root: Path):
    for workflow_name, jobs in LIVE_JOBS.items():
        workflow = root / ".github" / "workflows" / workflow_name
        document = yaml.safe_load(workflow.read_text(encoding="utf-8"))
        for name in jobs:
            job = document["jobs"][name]
            if "if" in job:
                continue
            for step in job["steps"]:
                if "if" in step or step.get("working-directory"):
                    continue
                script = step.get("run", "").replace("\\\n", " ")
                for line in script.splitlines():
                    command = line.strip().split("2>&1 | tee ", 1)[0]
                    if command.startswith("python -m pytest "):
                        args = shlex.split(command)[3:]
                        if not {"--collect-only", "--collectonly", "--co"}.intersection(args):
                            yield args


def live_nodeids(root: Path) -> set[str]:
    selected = set()
    for command in live_commands(root):
        selectors = [arg for arg in command if arg not in {"-q", "-v"}]
        result = subprocess.run(
            [sys.executable, "-m", "pytest", *selectors, "--collect-only", "-q"],
            cwd=root,
            capture_output=True,
            text=True,
            check=False,
        )
        if result.returncode != 0:
            raise ValueError(f"Could not collect a registered live lane: {command}")
        selected.update(line for line in result.stdout.splitlines() if line.startswith("tests/") and "::" in line)
    return selected


def load_exemptions(path: Path, today: date) -> set[str]:
    entries = yaml.safe_load(path.read_text(encoding="utf-8"))
    exemptions = set()
    for entry in entries:
        if not all(isinstance(entry.get(key), str) and entry[key].strip() for key in ("reason", "owner")):
            raise ValueError("Every lane exemption needs a reason and owner")
        if date.fromisoformat(entry["review_date"]) < today:
            raise ValueError(f"Expired lane exemption: {entry['tests']}")
        for nodeid in entry["tests"]:
            if "::test_" not in nodeid or not nodeid.startswith("tests/") or nodeid in exemptions:
                raise ValueError(f"Invalid or duplicate lane exemption: {nodeid}")
            exemptions.add(nodeid)
    return exemptions


def coverage_errors(unexecuted: set[str], live: set[str], exempt: set[str]) -> list[str]:
    missing = unexecuted - live
    return [f"No CI pytest lane: {nodeid}" for nodeid in sorted(missing - exempt)] + [
        f"Stale CI lane exemption: {nodeid}" for nodeid in sorted(exempt - missing)
    ]


def main() -> int:
    coverage = OfflineCoverage()
    result = pytest.main(["tests/", "-v", "-m", "not lake_available"], plugins=[coverage])
    if result != pytest.ExitCode.OK:
        return int(result)

    live = live_nodeids(ROOT)
    exemptions = load_exemptions(ROOT / "tests" / "lane_registration_exemptions.yaml", date.today())
    errors = coverage_errors(coverage.unexecuted, live, exemptions)
    files = {path.relative_to(ROOT).as_posix() for path in (ROOT / "tests").rglob("test_*.py")}
    errors.extend(f"No pytest collection: {path}" for path in sorted(files - coverage.collected_files))
    if errors:
        print("\n".join(errors))
        return 1
    print(f"CI lane registration OK ({len(exemptions)} reviewed exemptions).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
