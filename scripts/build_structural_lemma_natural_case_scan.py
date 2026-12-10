#!/usr/bin/env python3
"""Build the structural-lemma natural-case scan inventory.

The scanner reads commit-pinned git blobs from sibling repositories. It does
not execute proof obligations, mutate certificates, or classify correctness.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

SCHEMA = "mumei-lean.structural-lemma-natural-case-scan/v0"
DATE = "2026-12-11"

INPUTS = [
    {
        "repo": "mumei-demo",
        "commit": "d5b88abe8352f52924029a5fa5ccc67430c5df80",
        "roots": ["docs/analysis/evidence", "proofs", "specimens"],
    },
    {
        "repo": "mumei-agent",
        "commit": "f939d7c355d072ac2da17d4380669636275639c5",
        "roots": ["reports"],
    },
    {
        "repo": "mumei-lean",
        "commit": "f75e68c140f889e03c68a45eaa45d2de8e4cb34b",
        "roots": ["docs/evidence"],
    },
]

SCOPE_EXCLUSIONS = [
    "tests, test fixtures, scripts fixtures, and standalone synthetic probes are outside the selected measurement/audit artifact roots",
    "specimens and benchmark proofs are included only as measurement/audit artifacts; planted or benchmark provenance is not relabeled natural occurrence",
    "mumei-audit-consumer-pilot vendored copies are excluded so copied evidence is not double-counted",
    "mumei scripts/std_proof_baseline.json is a summary of the same std cohort; the raw scan certificates are scanned under mumei-lean",
]

BOUNDARY = (
    "artifact-inventory evidence only; it classifies recorded unknown atoms by their recorded fragment/lane metadata, "
    "does not execute solvers or proofs, and is never translator-correctness, proof adequacy, semantic-equivalence, "
    "defect-absence, approval, or production-acceptance evidence"
)

FILE_KEYS = {"repo", "path", "git_blob_sha", "sha256", "bytes", "strict_json_parseable", "unknown_atom_instances"}
ATOM_KEYS = {
    "repo",
    "path",
    "atom_name",
    "z3_check_result",
    "z3_result_class",
    "escalation_reason",
    "logic_fragment_tag",
    "logic_fragment_tags",
    "translator_ir_obligation_class",
    "classification",
    "dedupe_key_sha256",
}


def strict_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate object key {key!r}")
        out[key] = value
    return out


def strict_loads(raw: bytes):
    def reject_constant(value):
        raise ValueError(f"non-finite JSON constant {value!r}")

    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=strict_object,
        parse_constant=reject_constant,
    )


def iter_atoms(value):
    stack = [value]
    while stack:
        current = stack.pop()
        if isinstance(current, dict):
            atoms = current.get("atoms")
            if isinstance(atoms, list):
                for atom in atoms:
                    if isinstance(atom, dict):
                        yield atom
            stack.extend(v for v in current.values() if isinstance(v, (dict, list)))
        elif isinstance(current, list):
            stack.extend(v for v in current if isinstance(v, (dict, list)))


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def canonical_json(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def git(repo_dir: Path, *args: str, binary: bool = False):
    result = subprocess.run(
        ["git", "-C", str(repo_dir), *args],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return result.stdout if binary else result.stdout.decode("utf-8")


def list_json_files(repo_dir: Path, commit: str, root: str) -> list[str]:
    try:
        raw = git(repo_dir, "ls-tree", "-r", "-z", "--name-only", commit, "--", root, binary=True)
    except subprocess.CalledProcessError:
        return []
    return sorted(
        path
        for path in raw.decode("utf-8").split("\0")
        if path.endswith(".json")
    )


def classify(atom: dict) -> str:
    tag = atom.get("logic_fragment_tag")
    tags = atom.get("logic_fragment_tags")
    tags = tags if isinstance(tags, list) else []
    reason = atom.get("escalation_reason")
    ir = atom.get("translator_ir")
    obligation = ir.get("obligation_class") if isinstance(ir, dict) else None
    if (
        (isinstance(tag, str) and tag.startswith("smart_contract"))
        or "smart_contract" in tags
        or reason == "sc"
        or (isinstance(obligation, str) and obligation.startswith("smart_contract"))
    ):
        return "smart_contract_dedicated_lane"
    if tag == "finite_field" or "finite_field" in tags:
        return "finite_field_dedicated_or_prerouted"
    return "other_or_unclassified"


def atom_dedupe_key(atom: dict) -> str:
    material = [
        atom.get("content_hash"),
        atom.get("proof_hash"),
        atom.get("name"),
        atom.get("requires"),
        atom.get("ensures"),
        atom.get("body_expr"),
    ]
    return sha256_bytes(canonical_json(material))


def scan(repos_root: Path) -> dict:
    files = []
    unknown_atoms = []
    for source in INPUTS:
        repo_dir = repos_root / source["repo"]
        paths = set()
        for root in source["roots"]:
            paths.update(list_json_files(repo_dir, source["commit"], root))
        for path in sorted(paths):
            ref = f"{source['commit']}:{path}"
            raw = git(repo_dir, "show", ref, binary=True)
            blob = git(repo_dir, "rev-parse", ref).strip()
            try:
                payload = strict_loads(raw)
                parseable = True
            except (UnicodeDecodeError, ValueError, json.JSONDecodeError):
                payload = None
                parseable = False
            atoms = []
            if parseable:
                atoms = [
                    atom
                    for atom in iter_atoms(payload)
                    if atom.get("z3_check_result") == "unknown" or atom.get("z3_result_class") == "unknown"
                ]
            files.append(
                {
                    "repo": source["repo"],
                    "path": path,
                    "git_blob_sha": blob,
                    "sha256": sha256_bytes(raw),
                    "bytes": len(raw),
                    "strict_json_parseable": parseable,
                    "unknown_atom_instances": len(atoms),
                }
            )
            for atom in atoms:
                ir = atom.get("translator_ir")
                unknown_atoms.append(
                    {
                        "repo": source["repo"],
                        "path": path,
                        "atom_name": atom.get("name"),
                        "z3_check_result": atom.get("z3_check_result"),
                        "z3_result_class": atom.get("z3_result_class"),
                        "escalation_reason": atom.get("escalation_reason"),
                        "logic_fragment_tag": atom.get("logic_fragment_tag"),
                        "logic_fragment_tags": atom.get("logic_fragment_tags"),
                        "translator_ir_obligation_class": ir.get("obligation_class") if isinstance(ir, dict) else None,
                        "classification": classify(atom),
                        "dedupe_key_sha256": atom_dedupe_key(atom),
                    }
                )

    classifications = sorted({atom["classification"] for atom in unknown_atoms} | {"other_or_unclassified"})
    classification_counts = {
        name: sum(1 for atom in unknown_atoms if atom["classification"] == name) for name in classifications
    }
    distinct_counts = {
        name: len(
            {
                (atom["repo"], atom["dedupe_key_sha256"])
                for atom in unknown_atoms
                if atom["classification"] == name
            }
        )
        for name in classifications
    }
    candidates = [atom for atom in unknown_atoms if atom["classification"] == "other_or_unclassified"]
    return {
        "schema": SCHEMA,
        "generated_at": DATE,
        "generator": {
            "script": "scripts/build_structural_lemma_natural_case_scan.py",
            "script_sha256": sha256_bytes((Path(__file__).resolve()).read_bytes()),
            "script_bytes": (Path(__file__).resolve()).stat().st_size,
        },
        "scan_inputs": INPUTS,
        "scope_exclusions": SCOPE_EXCLUSIONS,
        "files": files,
        "unknown_atoms": unknown_atoms,
        "summary": {
            "files_scanned": len(files),
            "strict_json_parseable_files": sum(1 for row in files if row["strict_json_parseable"]),
            "files_with_unknown_atoms": sum(1 for row in files if row["unknown_atom_instances"] > 0),
            "unknown_atom_instances": len(unknown_atoms),
            "distinct_unknown_content_or_proof_keys": len(
                {(atom["repo"], atom["dedupe_key_sha256"]) for atom in unknown_atoms}
            ),
            "classification_counts": classification_counts,
            "distinct_classification_counts": distinct_counts,
            "candidate_unknowns_outside_existing_dedicated_lanes": len(candidates),
            "structural_v1_applicable_cases_established": 0,
        },
        "classification_method": {
            "smart_contract_dedicated_lane": "smart-contract fragment/tag, smart-contract obligation class, or escalation_reason sc",
            "finite_field_dedicated_or_prerouted": "finite_field fragment tag or finite_field in logic_fragment_tags",
            "other_or_unclassified": "any remaining unknown atom; such a row would be only a candidate for manual structural-lane review, not an established application",
            "solver_emission": "the inventory does not infer solver execution from z3_result_class or escalation_reason; pre-solver routing must be established from source and raw logs",
        },
        "boundary": BOUNDARY,
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Scan commit-pinned measurement/audit JSON artifacts for recorded Z3 unknown markers. "
            "Artifact-inventory evidence only; never translator-correctness, proof-adequacy, "
            "approval, or production-acceptance evidence."
        )
    )
    parser.add_argument(
        "--repos-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="directory containing sibling mumei-demo, mumei-agent, and mumei-lean repository checkouts",
    )
    parser.add_argument("--output", type=Path, required=True, help="inventory JSON output path")
    return parser


def main() -> int:
    args = build_parser().parse_args()
    payload = scan(args.repos_root)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"wrote {args.output}: {len(payload['files'])} files, {len(payload['unknown_atoms'])} unknown atom instances")
    return 0


if __name__ == "__main__":
    sys.exit(main())
