"""Audit generated Lean theorems against the kernel axiom allowlist."""
from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path
from typing import Literal, TypedDict

STANDARD_KERNEL_AXIOMS = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
DEFAULT_AXIOM_AUDIT_TIMEOUT_S = 300.0
AXIOM_AUDIT_POLICY = "mumei-lean.axiom-audit/v1"
BV64_REFLECTION_AXIOM = "Lean.ofReduceBool"
BV64_ALLOWANCE_REASON = "bv64_bv_decide_kernel_reflection"


class AuditResult(TypedDict):
    status: Literal["passed", "rejected", "error"]
    axioms: list[str]
    disallowed: list[str]


class ScopedAuditResult(AuditResult):
    raw_axiom_audit_status: Literal["passed", "rejected", "error"]
    effective_audit_status: Literal["passed", "rejected", "error"]
    scoped_allowance_applied: bool
    scoped_allowance_reason: str | None
    axiom_audit_policy: str
    encoding: str


def scope_axiom_audit(
    raw: AuditResult,
    encoding: str,
    *,
    evidence_integer_encoding: str | None = None,
) -> ScopedAuditResult:
    # bv_decide uses kernel reflection on bv64; this does not authorize
    # Lean.ofReduceBool on int or Lean.trustCompiler on any encoding. The
    # legacy encoding selector is disclosed in the audit record, but the
    # semantic-sensitive allowance requires exact-v1 generation evidence;
    # unknown-generation evidence is never treated as a default mode.
    applied = (
        raw["status"] == "rejected"
        and evidence_integer_encoding == "bv64"
        and set(raw["axioms"]) - STANDARD_KERNEL_AXIOMS == {BV64_REFLECTION_AXIOM}
        and set(raw["disallowed"]) == {BV64_REFLECTION_AXIOM}
    )
    return {
        **raw,
        "raw_axiom_audit_status": raw["status"],
        "effective_audit_status": "passed" if applied else raw["status"],
        "scoped_allowance_applied": applied,
        "scoped_allowance_reason": BV64_ALLOWANCE_REASON if applied else None,
        "axiom_audit_policy": AXIOM_AUDIT_POLICY,
        "encoding": encoding,
    }


_NO_AXIOMS_RE = re.compile(
    r"^'(?P<theorem>.+?)' does not depend on any axioms\.?$"
)
_AXIOMS_RE = re.compile(
    r"^'(?P<theorem>.+?)' depends on axioms:\s*\[(?P<axioms>.*)$"
)


def render_audit_source(modules: list[str], theorems: list[str]) -> str:
    lines = [f"import {module}" for module in modules]
    if lines and theorems:
        lines.append("")
    lines.extend(f"#print axioms {theorem}" for theorem in theorems)
    return "\n".join(lines) + ("\n" if lines else "")


def parse_axiom_output(text: str) -> dict[str, list[str]]:
    results: dict[str, list[str]] = {}
    seen: set[str] = set()
    lines = [line.strip().removeprefix("info: ") for line in text.splitlines()]
    index = 0
    while index < len(lines):
        no_axioms = _NO_AXIOMS_RE.match(lines[index])
        depends = _AXIOMS_RE.match(lines[index])
        index += 1
        match = no_axioms or depends
        if match is None:
            continue
        theorem = match.group("theorem")
        if theorem in seen:
            results.pop(theorem, None)
            continue
        seen.add(theorem)
        if no_axioms:
            results[theorem] = []
            continue
        axioms_text = match.group("axioms")
        while "]" not in axioms_text and index < len(lines):
            line = lines[index]
            if _NO_AXIOMS_RE.match(line) or _AXIOMS_RE.match(line):
                break
            axioms_text += " " + line
            index += 1
        names, delimiter, tail = axioms_text.partition("]")
        if delimiter and tail.strip() in {"", "."}:
            axioms = [name.strip() for name in names.split(",")]
            if all(axioms):
                results[theorem] = axioms
    return results


def _error_results(theorems: list[str]) -> dict[str, AuditResult]:
    return {
        theorem: {
            "status": "error",
            "axioms": [],
            "disallowed": [],
        }
        for theorem in theorems
    }


def _write_log(log_path: Path, text: str) -> None:
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(text, encoding="utf-8")


def _output_text(value: str | bytes | None) -> str:
    if value is None:
        return ""
    return value.decode(errors="replace") if isinstance(value, bytes) else value


def run_axiom_audit(
    repo_dir: Path,
    modules: list[str],
    theorems: list[str],
    log_path: Path,
    timeout_s: float,
    *,
    lake_prefix: list[str] | None = None,
) -> dict[str, AuditResult]:
    """Run one pinned ``lake env lean`` process for the requested theorems."""
    theorems = list(dict.fromkeys(theorems))
    if not theorems:
        _write_log(log_path, "")
        return {}

    try:
        if lake_prefix is None:
            try:
                from .bridge import _lake_command_prefix
            except ImportError:  # direct ``python scripts/bridge.py`` import path
                from bridge import _lake_command_prefix  # type: ignore

            lake_prefix = _lake_command_prefix(repo_dir)
    except Exception as exc:
        _write_log(log_path, f"error: unable to select Lake toolchain: {exc}\n")
        return _error_results(theorems)

    if lake_prefix is None:
        _write_log(log_path, "error: `lake` not found on PATH\n")
        return _error_results(theorems)

    audit_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            prefix="AxiomAudit_",
            suffix=".lean",
            dir=repo_dir,
            delete=False,
        ) as source_file:
            source_file.write(render_audit_source(modules, theorems))
            audit_path = Path(source_file.name)

        command = [*lake_prefix, "env", "lean", str(audit_path)]
        try:
            process = subprocess.run(
                command,
                cwd=repo_dir,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            output = _output_text(exc.stdout) + _output_text(exc.stderr)
            _write_log(
                log_path,
                output + f"\nerror: axiom audit timed out after {timeout_s}s\n",
            )
            return _error_results(theorems)
        except OSError as exc:
            _write_log(log_path, f"error: axiom audit could not start: {exc}\n")
            return _error_results(theorems)

        output = process.stdout + process.stderr
        _write_log(log_path, output)
        if process.returncode != 0:
            return _error_results(theorems)

        parsed = parse_axiom_output(output)
        results: dict[str, AuditResult] = {}
        for theorem in theorems:
            axioms = parsed.get(theorem)
            if axioms is None:
                results[theorem] = {
                    "status": "error",
                    "axioms": [],
                    "disallowed": [],
                }
                continue
            disallowed = [
                axiom for axiom in axioms if axiom not in STANDARD_KERNEL_AXIOMS
            ]
            results[theorem] = {
                "status": "rejected" if disallowed else "passed",
                "axioms": axioms,
                "disallowed": disallowed,
            }
        return results
    except Exception as exc:
        _write_log(log_path, f"error: unable to run axiom audit: {exc}\n")
        return _error_results(theorems)
    finally:
        if audit_path is not None:
            audit_path.unlink(missing_ok=True)
