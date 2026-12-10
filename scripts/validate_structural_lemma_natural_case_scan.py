#!/usr/bin/env python3
"""Validate the structural-lemma natural-case scan inventory."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json"
BUILDER = ROOT / "scripts/build_structural_lemma_natural_case_scan.py"
SCHEMA = "mumei-lean.structural-lemma-natural-case-scan/v0"
VALIDATION_SCHEMA = "mumei-lean.structural-lemma-natural-case-scan-validation/v0"
DATE = "2026-12-11"

EXPECTED_INPUTS = [
    {
        "repo": "mumei-demo",
        "commit": "d5b88abe8352f52924029a5fa5ccc67430c5df80",
        "roots": [
            "docs",
            "proofs",
            "specimens",
            "reports",
            "evidence",
            "scenarios",
            "rehearsal",
            "cross_spec.json",
            "scripts/machine_tv_stability_pins.json",
        ],
    },
    {
        "repo": "mumei-agent",
        "commit": "f939d7c355d072ac2da17d4380669636275639c5",
        "roots": ["reports", "artifacts", "evidence", "docs", "examples", "forge_log.json"],
    },
    {
        "repo": "mumei-lean",
        "commit": "f75e68c140f889e03c68a45eaa45d2de8e4cb34b",
        "roots": ["docs/evidence"],
    },
    {
        "repo": "mumei-audit-consumer-pilot",
        "commit": "0a7e7b295afed6ccb1bea833f330d2528ff1d2ee",
        "roots": ["evidence", "metrics", "series", "docs", "audit-baseline.json"],
    },
    {
        "repo": "mumei",
        "commit": "becfff7bcabd343dc3539afed9efd8711ab5917d",
        "roots": ["docs/evidence", "benchmarks", "scripts/std_proof_baseline.json"],
    },
]

EXPECTED_SCOPE_EXCLUSIONS = [
    "tests, test fixtures, scripts fixtures, and standalone synthetic probes are outside the selected measurement/audit artifact roots",
    "specimens and benchmark proofs are included only as measurement/audit artifacts; planted or benchmark provenance is not relabeled natural occurrence",
    "mumei-audit-consumer-pilot vendored copies are included as evidence artifacts; cross-repository content/proof dedupe means copying alone does not create a distinct operational key",
    "mumei scripts/std_proof_baseline.json is included as a summary copy of the same std cohort; raw scan certificates are also scanned under mumei-lean, and cross-repository content/proof dedupe means copying alone does not create a distinct operational key",
]

EXPECTED_BOUNDARY = (
    "artifact-inventory evidence only; it classifies recorded unknown atoms by their recorded fragment/lane metadata, "
    "does not execute solvers or proofs, and is never translator-correctness, proof adequacy, semantic-equivalence, "
    "defect-absence, approval, or production-acceptance evidence"
)

EXPECTED_METHOD = {
    "smart_contract_dedicated_lane": "smart-contract fragment/tag, smart-contract obligation class, or escalation_reason sc",
    "finite_field_dedicated_or_prerouted": "finite_field fragment tag, finite_field in logic_fragment_tags, or finite_field in the recorded artifact-internal scan key path",
    "other_or_unclassified": "any remaining unknown atom; such a row would be only a candidate for manual structural-lane review, not an established application",
    "solver_emission": "the inventory does not infer solver execution from z3_result_class or escalation_reason; pre-solver routing must be established from source and raw logs",
}

TOP_KEYS = {
    "schema",
    "generated_at",
    "generator",
    "scan_inputs",
    "scope_exclusions",
    "files",
    "unknown_atoms",
    "summary",
    "classification_method",
    "boundary",
}
GENERATOR_KEYS = {"script", "script_sha256", "script_bytes"}
INPUT_KEYS = {"repo", "commit", "roots"}
FILE_KEYS = {"repo", "path", "git_blob_sha", "sha256", "bytes", "strict_parseable", "unknown_atom_instances"}
ATOM_KEYS = {
    "repo",
    "path",
    "atom_name",
    "scan_key_path",
    "z3_check_result",
    "z3_result_class",
    "escalation_reason",
    "logic_fragment_tag",
    "logic_fragment_tags",
    "translator_ir_obligation_class",
    "classification",
    "dedupe_key_sha256",
}
SUMMARY_KEYS = {
    "files_scanned",
    "strict_parseable_files",
    "files_with_unknown_atoms",
    "unknown_atom_instances",
    "distinct_unknown_content_or_proof_keys",
    "classification_counts",
    "distinct_classification_counts",
    "candidate_unknowns_outside_existing_dedicated_lanes",
    "structural_v1_applicable_cases_established",
}
HEX40 = re.compile(r"^[0-9a-f]{40}$")
HEX64 = re.compile(r"^[0-9a-f]{64}$")
EXPECTED_INVENTORY_SHA256 = "03189f93a06b79ef11f3f2b529f3b42ffe92bda5296e05fc531252748c4ec170"
EXPECTED_INVENTORY_BYTES = 2755794
EXPECTED_POPULATION = {
    "files_scanned": 5616,
    "strict_parseable_files": 5604,
    "files_with_unknown_atoms": 60,
    "unknown_atom_instances": 806,
    "distinct_unknown_content_or_proof_keys": 138,
    "classification_counts": {
        "finite_field_dedicated_or_prerouted": 27,
        "other_or_unclassified": 0,
        "smart_contract_dedicated_lane": 779,
    },
    "distinct_classification_counts": {
        "finite_field_dedicated_or_prerouted": 6,
        "other_or_unclassified": 0,
        "smart_contract_dedicated_lane": 132,
    },
    "candidate_unknowns_outside_existing_dedicated_lanes": 0,
    "structural_v1_applicable_cases_established": 0,
}


def strict_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate object key {key!r}")
        out[key] = value
    return out


def strict_loads(text: str):
    def reject_constant(value):
        raise ValueError(f"non-finite JSON constant {value!r}")

    return json.loads(text, object_pairs_hook=strict_object, parse_constant=reject_constant)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def classify(atom: dict) -> str:
    tag = atom.get("logic_fragment_tag")
    tags = atom.get("logic_fragment_tags")
    tags = tags if isinstance(tags, list) else []
    reason = atom.get("escalation_reason")
    obligation = atom.get("translator_ir_obligation_class")
    if (
        (isinstance(tag, str) and tag.startswith("smart_contract"))
        or "smart_contract" in tags
        or reason == "sc"
        or (isinstance(obligation, str) and obligation.startswith("smart_contract"))
    ):
        return "smart_contract_dedicated_lane"
    scan_key_path = atom.get("scan_key_path")
    finite_field_context = isinstance(scan_key_path, str) and "finite_field" in scan_key_path.split("/")
    if tag == "finite_field" or "finite_field" in tags or finite_field_context:
        return "finite_field_dedicated_or_prerouted"
    return "other_or_unclassified"


def fail(problems: list[str]) -> dict:
    return {"schema": VALIDATION_SCHEMA, "outcome": "not_established", "problems": problems}


def validate(inventory_path: Path = INVENTORY) -> dict:
    try:
        raw = inventory_path.read_bytes()
        data = strict_loads(raw.decode("utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, json.JSONDecodeError):
        return fail(["strict json unreadable"])
    if not isinstance(data, dict):
        return fail(["inventory root is not an object"])

    problems = []
    if sha256_bytes(raw) != EXPECTED_INVENTORY_SHA256 or len(raw) != EXPECTED_INVENTORY_BYTES:
        problems.append("inventory digest pin mismatch")
    if set(data) != TOP_KEYS:
        problems.append("inventory top-level keys mismatch")
    if data.get("schema") != SCHEMA:
        problems.append("schema mismatch")
    if data.get("generated_at") != DATE:
        problems.append("generated_at mismatch")
    if data.get("scan_inputs") != EXPECTED_INPUTS:
        problems.append("scan inputs mismatch")
    if data.get("scope_exclusions") != EXPECTED_SCOPE_EXCLUSIONS:
        problems.append("scope exclusions mismatch")
    if data.get("classification_method") != EXPECTED_METHOD:
        problems.append("classification method mismatch")
    if data.get("boundary") != EXPECTED_BOUNDARY:
        problems.append("boundary mismatch")

    generator = data.get("generator")
    if not isinstance(generator, dict) or set(generator) != GENERATOR_KEYS:
        problems.append("generator keys mismatch")
    else:
        builder_raw = BUILDER.read_bytes()
        expected_generator = {
            "script": "scripts/build_structural_lemma_natural_case_scan.py",
            "script_sha256": sha256_bytes(builder_raw),
            "script_bytes": len(builder_raw),
        }
        if generator != expected_generator:
            problems.append("generator script pin mismatch")

    files = data.get("files")
    atoms = data.get("unknown_atoms")
    if not isinstance(files, list) or not files:
        problems.append("files is not a nonempty list")
        files = []
    if not isinstance(atoms, list):
        problems.append("unknown_atoms is not a list")
        atoms = []

    seen_files = set()
    file_counts = {}
    for row in files:
        if not isinstance(row, dict) or set(row) != FILE_KEYS:
            problems.append("file row keys mismatch")
            continue
        identity = (row.get("repo"), row.get("path"))
        if identity in seen_files:
            problems.append("duplicate file row")
        seen_files.add(identity)
        valid_types = (
            isinstance(row.get("repo"), str)
            and isinstance(row.get("path"), str)
            and isinstance(row.get("git_blob_sha"), str)
            and isinstance(row.get("sha256"), str)
            and type(row.get("bytes")) is int
            and type(row.get("strict_parseable")) is bool
            and type(row.get("unknown_atom_instances")) is int
        )
        if not valid_types:
            problems.append("file row type mismatch")
            continue
        if not HEX40.fullmatch(row["git_blob_sha"]) or not HEX64.fullmatch(row["sha256"]):
            problems.append("file row digest malformed")
        if row["bytes"] <= 0 or row["unknown_atom_instances"] < 0:
            problems.append("file row count malformed")
        if not row["path"].endswith((".json", ".jsonl")):
            problems.append("file row suffix outside scan formats")
        if row["strict_parseable"] is False and row["unknown_atom_instances"] != 0:
            problems.append("unparseable file row carries unknown atoms")
        source = next((x for x in EXPECTED_INPUTS if x["repo"] == row["repo"]), None)
        if source is None or not any((row["path"] == root or row["path"].startswith(root + "/")) for root in source["roots"]):
            problems.append("file row outside declared scan roots")
        file_counts[identity] = row["unknown_atom_instances"]

    atom_counts = {}
    for row in atoms:
        if not isinstance(row, dict) or set(row) != ATOM_KEYS:
            problems.append("unknown atom row keys mismatch")
            continue
        identity = (row.get("repo"), row.get("path"))
        atom_counts[identity] = atom_counts.get(identity, 0) + 1
        if identity not in seen_files:
            problems.append("unknown atom references unscanned file")
        if row.get("z3_check_result") != "unknown" and row.get("z3_result_class") != "unknown":
            problems.append("unknown atom row has no unknown marker")
        if row.get("classification") != classify(row):
            problems.append("unknown atom classification recomputation mismatch")
        if not isinstance(row.get("atom_name"), str) or not row["atom_name"]:
            problems.append("unknown atom name malformed")
        if not isinstance(row.get("scan_key_path"), str) or not row["scan_key_path"]:
            problems.append("unknown atom scan key path malformed")
        if not isinstance(row.get("logic_fragment_tags"), list) or not all(isinstance(x, str) for x in row["logic_fragment_tags"]):
            problems.append("unknown atom fragment tags malformed")
        if not HEX64.fullmatch(row.get("dedupe_key_sha256") or ""):
            problems.append("unknown atom dedupe digest malformed")

    for identity, count in file_counts.items():
        if count != atom_counts.get(identity, 0):
            problems.append("file unknown atom count mismatch")
            break

    classifications = sorted({row.get("classification") for row in atoms if isinstance(row, dict)} | {"other_or_unclassified"})
    expected_summary = {
        "files_scanned": len(files),
        "strict_parseable_files": sum(1 for row in files if row.get("strict_parseable") is True),
        "files_with_unknown_atoms": sum(1 for row in files if row.get("unknown_atom_instances", 0) > 0),
        "unknown_atom_instances": len(atoms),
        "distinct_unknown_content_or_proof_keys": len(
            {row.get("dedupe_key_sha256") for row in atoms if isinstance(row, dict)}
        ),
        "classification_counts": {
            name: sum(1 for row in atoms if row.get("classification") == name) for name in classifications
        },
        "distinct_classification_counts": {
            name: len(
                {
                    row.get("dedupe_key_sha256")
                    for row in atoms
                    if row.get("classification") == name
                }
            )
            for name in classifications
        },
        "candidate_unknowns_outside_existing_dedicated_lanes": sum(
            1 for row in atoms if row.get("classification") == "other_or_unclassified"
        ),
        "structural_v1_applicable_cases_established": 0,
    }
    if not isinstance(data.get("summary"), dict) or set(data["summary"]) != SUMMARY_KEYS:
        problems.append("summary keys mismatch")
    elif data["summary"] != expected_summary:
        problems.append("summary independent recomputation mismatch")
    if expected_summary != EXPECTED_POPULATION:
        problems.append("scan population mismatch")
    if expected_summary["candidate_unknowns_outside_existing_dedicated_lanes"] != 0:
        problems.append("unclassified candidate requires manual review before validation")

    if problems:
        return fail(sorted(set(problems)))
    return {
        "schema": VALIDATION_SCHEMA,
        "outcome": "verified",
        "inventory_sha256": sha256_bytes(raw),
        "inventory_bytes": len(raw),
        "files_scanned": len(files),
        "unknown_atom_instances": len(atoms),
        "candidate_unknowns_outside_existing_dedicated_lanes": 0,
        "structural_v1_applicable_cases_established": 0,
        "problems": [],
        "boundary": EXPECTED_BOUNDARY,
    }


def main() -> int:
    result = validate()
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if result["outcome"] == "verified" else 1


if __name__ == "__main__":
    sys.exit(main())
