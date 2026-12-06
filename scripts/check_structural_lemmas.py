"""Build and axiom-audit the phase-2 structural lemma lane.

Audit-only evidence: this never exports certificates, never promotes atoms,
and never claims production translator correctness.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from axiom_audit import DEFAULT_AXIOM_AUDIT_TIMEOUT_S, run_axiom_audit
from bridge import _rebuild_module_for_audit

REQUIRED_LEMMA_KEYS = {"name", "module", "family", "fragment", "property", "kernel_theorem", "axiom_audit", "evidence_state"}
EVIDENCE_STATES = {"kernel_checked", "not_established", "outside_scope", "stale"}


def load_catalog(repo: Path) -> dict:
    return json.loads((repo / "structural" / "structural_lemma_catalog_v1.json").read_text(encoding="utf-8"))


def _axiom_set(value: object) -> set[str] | None:
    if not isinstance(value, list) or not all(isinstance(axiom, str) for axiom in value):
        return None
    return set(value)


def validate_catalog(catalog: dict) -> list[str]:
    """Fail-closed structural validation per the v1 catalog design rules."""
    problems: list[str] = []
    if catalog.get("schema") != "mumei-lean.structural-lemma-catalog/v1":
        problems.append("schema must be mumei-lean.structural-lemma-catalog/v1")
    if catalog.get("lane") != "audit_only":
        problems.append("lane must be audit_only")
    if "never production translator correctness" not in catalog.get("boundary", ""):
        problems.append("boundary must disclaim production translator correctness verbatim")
    names: list[str] = []
    theorems: list[str] = []
    for lemma in catalog.get("lemmas", []):
        if set(lemma) != REQUIRED_LEMMA_KEYS:
            problems.append(f"{lemma.get('name', '?')}: keys must be exactly {sorted(REQUIRED_LEMMA_KEYS)}")
            continue
        if lemma["name"] in names:
            problems.append(f"duplicate lemma name {lemma['name']}")
        if lemma["kernel_theorem"] in theorems:
            problems.append(f"duplicate theorem reference {lemma['kernel_theorem']}")
        names.append(lemma["name"])
        theorems.append(lemma["kernel_theorem"])
        if lemma["evidence_state"] not in EVIDENCE_STATES:
            problems.append(f"{lemma['name']}: evidence_state outside the closed vocabulary")
        if lemma["evidence_state"] == "kernel_checked":
            audit = lemma["axiom_audit"]
            if not isinstance(audit, dict) or audit.get("state") != "required":
                problems.append(f"{lemma['name']}: kernel-checked lemmas require axiom_audit.state required")
            if _axiom_set(audit.get("allowed_axioms") if isinstance(audit, dict) else None) is None:
                problems.append(f"{lemma['name']}: invalid catalog allowed_axioms: expected a list of strings")
        expected = f"{lemma['module']}.{lemma['name']}"
        if lemma["kernel_theorem"] != expected:
            problems.append(f"{lemma['name']}: kernel_theorem must be exactly {expected}")
    return problems


def check(repo: Path, out_dir: Path) -> bool:
    out_dir.mkdir(parents=True, exist_ok=True)
    report_path = out_dir / "structural_axiom_audit.json"
    catalog = load_catalog(repo)
    problems = validate_catalog(catalog)
    kernel_checked = [l for l in catalog["lemmas"] if l["evidence_state"] == "kernel_checked"]
    modules = sorted({l["module"] for l in kernel_checked})
    results: dict[str, dict] = {}
    for module in modules:
        stem = module.replace(".", "_")
        if not _rebuild_module_for_audit(repo, module, out_dir / f"{stem}.build.log"):
            problems.append(f"{module}: build failed — never auditing against a stale .olean")
            continue
        theorems = [l["kernel_theorem"] for l in kernel_checked if l["module"] == module]
        audited = run_axiom_audit(repo, [module], theorems, out_dir / f"{stem}.audit.log", DEFAULT_AXIOM_AUDIT_TIMEOUT_S)
        results.update(audited)
        # fail-closed: every kernel-checked theorem must come back audited
        for theorem in theorems:
            if theorem not in audited:
                problems.append(f"{theorem}: audit did not return — treated as failure, never skipped")
    for lemma in kernel_checked:
        theorem = lemma["kernel_theorem"]
        if theorem not in results:
            continue
        result = results[theorem]
        if not isinstance(result, dict):
            problems.append(f"{theorem}: invalid axiom audit result: expected an object")
            continue
        if result.get("status") != "passed":
            problems.append(f"{theorem}: axiom audit status {result.get('status')}")
        observed = _axiom_set(result.get("axioms"))
        if observed is None:
            problems.append(f"{theorem}: invalid observed axioms: expected a list of strings")
            continue
        audit = lemma["axiom_audit"]
        expected = _axiom_set(audit.get("allowed_axioms") if isinstance(audit, dict) else None)
        if expected is None:
            continue
        if unexpected := observed - expected:
            problems.append(f"{theorem}: unexpected axioms {sorted(unexpected)}")
        if missing := expected - observed:
            problems.append(f"{theorem}: missing expected axioms {sorted(missing)}")
    report = {
        "schema": "mumei-lean.structural-axiom-audit/v0",
        "lane": "audit_only",
        "catalog_version": catalog.get("catalog_version"),
        "problems": problems,
        "results": results,
    }
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return not problems


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=Path("out/structural-lemmas"))
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    passed = check(Path(__file__).resolve().parents[1], args.out_dir.resolve())
    print(f"Structural lemma build and axiom audit: {'PASS' if passed else 'FAIL'}")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
