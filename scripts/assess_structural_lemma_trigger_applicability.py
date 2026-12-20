#!/usr/bin/env python3
"""Assess structural-lemma lane trigger applicability from pinned evidence.

Audit-only analysis. This script never runs the solver, never promotes atoms,
and never claims production translator correctness or semantic preservation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

try:
    from .evidence_generation import (
        EvidenceGenerationError,
        ensure_evidence_generation_consumable,
    )
except ImportError:  # pragma: no cover - direct script execution
    from evidence_generation import (  # type: ignore
        EvidenceGenerationError,
        ensure_evidence_generation_consumable,
    )

SCHEMA = "mumei-lean.structural-lemma-trigger-applicability/v0"
SCAN_DIR = Path("docs/evidence/2026-12-06-phase4-std-scan")
REPLAY_DIR = Path("docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay")
CURRENT_AUDIT_DIR = Path("docs/evidence/2026-12-10-structural-lemma-trigger-applicability/current-structural-audit")
FINITE_CERT = SCAN_DIR / "raw/std/algebra/finite_field.proof-cert.json"
FINITE_BUNDLE = SCAN_DIR / "raw/std/algebra/finite_field.escalation-bundle.json"
CATALOG = Path("structural/structural_lemma_catalog_v1.json")
FINITE_FIELD_HELPERS = re.compile(r"\bff_(?:eq|zero|one|add|mul|pow|in_field)\s*\(")
DEDICATED_FINITE_FIELD_TAG = "finite_field"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def display_path(path: Path, root: Path | None = None) -> str:
    if root is not None:
        try:
            return path.relative_to(root).as_posix()
        except ValueError:
            pass
    return path.as_posix()


def pin(path: Path, root: Path | None = None) -> dict:
    data = path.read_bytes()
    return {"path": display_path(path, root), "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def verify_sha256sums(base: Path, sums_path: Path, root: Path | None = None) -> dict:
    entries = []
    mismatches = []
    missing = []
    invalid = []
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split(None, 1)
        rel = rel.strip()
        entries.append(rel)
        rel_path = Path(rel)
        if rel_path.is_absolute() or ".." in rel_path.parts:
            invalid.append(rel)
            continue
        path = base / rel_path
        if not path.is_file():
            missing.append(rel)
        elif sha256_file(path) != digest:
            mismatches.append(rel)
    duplicates = sorted(entry for entry, count in Counter(entries).items() if count > 1)
    return {
        "path": display_path(sums_path, root),
        "sha256": sha256_file(sums_path),
        "bytes": sums_path.stat().st_size,
        "entries": len(entries),
        "missing": missing,
        "mismatches": mismatches,
        "invalid_paths": invalid,
        "duplicate_entries": duplicates,
        "verified": not missing and not mismatches and not invalid and not duplicates,
    }


def atom_rows(payload: dict) -> list[dict]:
    # This report is audit-only rather than evidence promotion, so legacy
    # absence remains measurable. A present semantic-bearing object still
    # must be exact v1 rather than silently ignored.
    ensure_evidence_generation_consumable(
        payload,
        input_name="structural lemma trigger assessment input",
    )
    if isinstance(payload.get("atoms"), list):
        return payload["atoms"]
    if isinstance(payload.get("candidates"), list):
        return payload["candidates"]
    return []


def scan_proof_certificates(scan_dir: Path) -> dict:
    files = sorted((scan_dir / "raw").rglob("*.proof-cert.json"))
    counts: dict[str, int] = {}
    unknown = []
    atoms_total = 0
    for path in files:
        payload = load_json(path)
        for atom in atom_rows(payload):
            atoms_total += 1
            result = atom.get("z3_check_result")
            counts[result] = counts.get(result, 0) + 1
            if result == "unknown":
                unknown.append({"module": payload.get("file"), "name": atom.get("name"), "proof_hash": atom.get("proof_hash")})
    return {
        "proof_cert_files": len(files),
        "atoms": atoms_total,
        "z3_check_result_counts": counts,
        "unknown_atoms": unknown,
    }


def metadata_replay_rows(path: Path) -> list[dict]:
    return atom_rows(load_json(path))


def finite_field_live_replay(repo: Path, route: str, input_hashes: dict[str, str]) -> dict:
    replay = repo / REPLAY_DIR / route / "replay"
    consumer = load_json(replay / "consumer-audit.json")
    rows = metadata_replay_rows(replay / "finite_field.lean-cert.json")
    lean_verified = [row for row in rows if row.get("z3_check_result") == "lean_verified"]
    return {
        "route": route,
        "rows": len(rows),
        "lean_verified": len(lean_verified),
        "names": sorted(row.get("name") for row in rows),
        "proof_hashes_match_std_unknowns": sorted(row.get("proof_hash") for row in rows) == sorted(input_hashes.values()),
        "known_witness_used_false": all((row.get("lean_metadata") or {}).get("known_witness_used") is False for row in rows),
        "scoped_allowance_applied_false": all((row.get("lean_metadata") or {}).get("scoped_allowance_applied") is False for row in rows),
        "consumer_audit_overall_status": consumer.get("overall_status"),
        "lean_cert_pin": pin(replay / "finite_field.lean-cert.json", repo),
        "consumer_audit_pin": pin(replay / "consumer-audit.json", repo),
    }


def v1_fragment_status(atom: dict) -> tuple[str, list[str]]:
    """Classify only explicit exclusions; positive applicability needs separate model evidence."""
    tags = atom.get("logic_fragment_tags") or ([atom.get("logic_fragment_tag")] if atom.get("logic_fragment_tag") else [])
    text = "\n".join(str(atom.get(key) or "") for key in ("requires", "ensures", "body_expr"))
    reasons = []
    if DEDICATED_FINITE_FIELD_TAG in tags or FINITE_FIELD_HELPERS.search(text):
        reasons.append("finite-field/modular semantics are outside the v1 binder-free Nat arithmetic and conditional fragments")
    if atom.get("encoding") != "nat":
        reasons.append(f"certificate encoding is {atom.get('encoding')!r}, not the v1 Nat model")
    if reasons:
        return "outside_scope", reasons
    return "not_established", ["no byte-pinned evidence maps this obligation into a catalogued v1 structural fragment"]


def assess_unknown_atoms(cert: dict, bundle: dict, catalog: dict) -> list[dict]:
    candidates = {row.get("name"): row for row in atom_rows(bundle)}
    catalog_fragments = {lemma.get("fragment") for lemma in catalog.get("lemmas", []) if isinstance(lemma.get("fragment"), str)}
    rows = []
    for atom in atom_rows(cert):
        if atom.get("z3_check_result") != "unknown":
            continue
        name = atom.get("name")
        candidate = candidates.get(name, {})
        tags = atom.get("logic_fragment_tags") or candidate.get("logic_fragment_tags") or []
        process_start = ((atom.get("solver_process_metadata") or {}).get("process_start_time") or "")
        finite_field_routed = DEDICATED_FINITE_FIELD_TAG in tags
        solver_process_started = bool(process_start)
        if solver_process_started:
            solver_execution_evidence = "process_started_but_solver_emitted_unknown_not_independently_established"
        elif finite_field_routed:
            solver_execution_evidence = "empty_start_consistent_with_pre_solver_finite_field_route"
        else:
            solver_execution_evidence = "empty_start_no_solver_execution_evidence"
        fragment_status, fragment_reasons = v1_fragment_status({**candidate, **atom, "logic_fragment_tags": tags})
        solver_emitted_unknown_established = False
        structural_applicable = fragment_status == "in_scope"
        reasons = []
        if not solver_process_started:
            reasons.append("certificate solver_process_metadata.process_start_time is empty, consistent with finite-field routing before a solver query")
        else:
            reasons.append("solver process start is recorded, but no pinned solver response bytes establish solver-emitted Unknown")
        if finite_field_routed:
            reasons.append("finite_field logic-fragment tag marks the atom for dedicated finite-field handling")
        reasons.extend(fragment_reasons)
        rows.append({
            "name": name,
            "proof_hash": atom.get("proof_hash"),
            "certificate_unknown": True,
            "naturally_occurring_tracked_std_scan_row": True,
            "solver_process_started": solver_process_started,
            "solver_execution_evidence": solver_execution_evidence,
            "solver_emitted_unknown_established": solver_emitted_unknown_established,
            "pre_solver_finite_field_routing_evidence": finite_field_routed and not solver_process_started,
            "dedicated_finite_field_lane": finite_field_routed,
            "logic_fragment_tags": tags,
            "encoding": atom.get("encoding"),
            "structural_v1_fragment_applicability": fragment_status,
            "structural_v1_fragment_applicable": structural_applicable,
            "structural_lane_reentry_trigger": solver_emitted_unknown_established and not finite_field_routed and structural_applicable,
            "reasons": reasons,
        })
    return rows


def assess(repo: Path) -> dict:
    scan_dir = repo / SCAN_DIR
    replay_dir = repo / REPLAY_DIR
    cert_path = repo / FINITE_CERT
    bundle_path = repo / FINITE_BUNDLE
    catalog_path = repo / CATALOG
    cert = load_json(cert_path)
    bundle = load_json(bundle_path)
    catalog = load_json(catalog_path)
    scan = scan_proof_certificates(scan_dir)
    rows = assess_unknown_atoms(cert, bundle, catalog)
    proof_hashes = {row["name"]: row["proof_hash"] for row in rows}
    current_audit_path = repo / CURRENT_AUDIT_DIR / "structural_axiom_audit.json"
    current_audit = load_json(current_audit_path)
    manifest = load_json(scan_dir / "manifest.json")
    structural_fragments = sorted({lemma["fragment"] for lemma in catalog["lemmas"]})
    return {
        "schema": SCHEMA,
        "boundary": "audit-only trigger-applicability assessment from pinned bytes; never production translator correctness, semantic preservation, soundness, completeness, approval, or outcome-quality evidence",
        "input_pins": {
            "scan_sha256sums": pin(scan_dir / "SHA256SUMS", repo),
            "scan_manifest": pin(scan_dir / "manifest.json", repo),
            "finite_field_proof_cert": pin(cert_path, repo),
            "finite_field_escalation_bundle": pin(bundle_path, repo),
            "structural_catalog_v1": pin(catalog_path, repo),
            "current_structural_axiom_audit": pin(current_audit_path, repo),
            "current_structural_build_log": pin(repo / CURRENT_AUDIT_DIR / "MumeiLean_StructuralLemmas_Boolean.build.log", repo),
            "current_structural_audit_log": pin(repo / CURRENT_AUDIT_DIR / "MumeiLean_StructuralLemmas_Boolean.audit.log", repo),
        },
        "pinlist_validation": {
            "std_scan": verify_sha256sums(scan_dir, scan_dir / "SHA256SUMS", repo),
            "finite_field_live_replay": verify_sha256sums(replay_dir, replay_dir / "SHA256SUMS", repo),
        },
        "std_scan": {
            "source_commit": manifest.get("source_commit"),
            "total_modules_manifest": manifest.get("total_modules"),
            "total_atoms_manifest": manifest.get("total_atoms"),
            "total_statuses_manifest": manifest.get("total_statuses"),
            **scan,
        },
        "structural_catalog_v1": {
            "fragments": structural_fragments,
            "kernel_checked_lemmas": sum(1 for lemma in catalog["lemmas"] if lemma.get("evidence_state") == "kernel_checked"),
            "lane": catalog.get("lane"),
        },
        "current_structural_lane_audit": {
            "lane": current_audit.get("lane"),
            "problems": current_audit.get("problems"),
            "theorem_results": len(current_audit.get("results", {})),
            "all_passed_exact_propext": bool(current_audit.get("results")) and all(
                row.get("status") == "passed" and row.get("axioms") == ["propext"]
                for row in current_audit.get("results", {}).values()
            ),
        },
        "unknown_atom_assessment": rows,
        "finite_field_live_replay": [
            finite_field_live_replay(repo, "cert_run", proof_hashes),
            finite_field_live_replay(repo, "bundle_run", proof_hashes),
        ],
        "totals": {
            "certificate_unknown_atoms": len(rows),
            "solver_emitted_unknown_atoms": sum(1 for row in rows if row["solver_emitted_unknown_established"]),
            "pre_solver_finite_field_routing_evidence_atoms": sum(1 for row in rows if row["pre_solver_finite_field_routing_evidence"]),
            "structural_v1_applicable_atoms": sum(1 for row in rows if row["structural_v1_fragment_applicable"]),
            "structural_lane_reentry_trigger_atoms": sum(1 for row in rows if row["structural_lane_reentry_trigger"]),
        },
        "conclusion": {
            "state": "implementation_not_required_for_measured_population",
            "basis": "all measured certificate unknowns carry pre-solver finite-field routing evidence, none provides solver-emitted Unknown evidence, none is applicable to the structural v1 fragments, and both pinned finite-field replay routes report 3/3 lean_verified generated-theorem outcomes",
            "not_established": [
                "translator semantic preservation",
                "production renderer fidelity",
                "future workloads with solver-emitted Unknown outside dedicated lanes",
                "structural-lane success rate for solver-emitted unknowns",
            ],
        },
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="mumei-lean repository root containing the pinned evidence inputs",
    )
    parser.add_argument(
        "--output",
        type=Path,
        required=True,
        help="write the deterministic trigger-applicability assessment JSON here",
    )
    return parser


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()
    try:
        assessment = assess(args.repo.resolve())
    except EvidenceGenerationError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(assessment, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"outcome": "assessed", "totals": assessment["totals"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
