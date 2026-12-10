import hashlib
import json
from pathlib import Path

import validate_structural_lemma_natural_case_scan as validate_scan

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json"
REPORT = ROOT / "docs/analysis/2026-12-11-structural-lemma-natural-case-applicability.md"


def inventory():
    return json.loads(INVENTORY.read_text(encoding="utf-8"))


def write_inventory(tmp_path, data):
    path = tmp_path / "inventory.json"
    path.write_text(json.dumps(data, sort_keys=True), encoding="utf-8")
    return path


def mutated(tmp_path, mutate):
    data = inventory()
    mutate(data)
    return validate_scan.validate(write_inventory(tmp_path, data))


def problem_set(result):
    return set(result["problems"])


def test_committed_inventory_validates_verified():
    result = validate_scan.validate(INVENTORY)
    assert result["outcome"] == "verified"
    assert result["problems"] == []
    assert result["files_scanned"] == 2214
    assert result["unknown_atom_instances"] == 591
    assert result["candidate_unknowns_outside_existing_dedicated_lanes"] == 0
    assert result["structural_v1_applicable_cases_established"] == 0


def test_inventory_exact_summary_counts():
    assert inventory()["summary"] == {
        "files_scanned": 2214,
        "strict_json_parseable_files": 2214,
        "files_with_unknown_atoms": 41,
        "unknown_atom_instances": 591,
        "distinct_unknown_content_or_proof_keys": 135,
        "classification_counts": {
            "finite_field_dedicated_or_prerouted": 6,
            "other_or_unclassified": 0,
            "smart_contract_dedicated_lane": 585,
        },
        "distinct_classification_counts": {
            "finite_field_dedicated_or_prerouted": 3,
            "other_or_unclassified": 0,
            "smart_contract_dedicated_lane": 132,
        },
        "candidate_unknowns_outside_existing_dedicated_lanes": 0,
        "structural_v1_applicable_cases_established": 0,
    }


def test_scan_inputs_are_exactly_pinned():
    assert inventory()["scan_inputs"] == validate_scan.EXPECTED_INPUTS
    assert {row["repo"] for row in inventory()["scan_inputs"]} == {"mumei-demo", "mumei-agent", "mumei-lean"}
    assert inventory()["scan_inputs"][0]["commit"] == "d5b88abe8352f52924029a5fa5ccc67430c5df80"
    assert inventory()["scan_inputs"][2]["commit"] == "f75e68c140f889e03c68a45eaa45d2de8e4cb34b"


def test_representative_unknown_atom_rows():
    atoms = inventory()["unknown_atoms"]
    smart = next(row for row in atoms if row["classification"] == "smart_contract_dedicated_lane")
    finite = next(row for row in atoms if row["classification"] == "finite_field_dedicated_or_prerouted")
    assert smart["logic_fragment_tag"].startswith("smart_contract")
    assert smart["escalation_reason"] == "sc"
    assert finite["atom_name"] in {"ff_zero_eq_zero", "ff_mul_add_distributive", "ff_pow_square_expands"}
    assert "finite_field" in finite["logic_fragment_tags"]


def test_no_unknown_atom_is_unclassified_or_structural_candidate():
    atoms = inventory()["unknown_atoms"]
    assert atoms
    assert all(row["classification"] != "other_or_unclassified" for row in atoms)
    assert all(row["z3_check_result"] == "unknown" or row["z3_result_class"] == "unknown" for row in atoms)




def test_unknown_marker_shapes_are_explicit():
    atoms = inventory()["unknown_atoms"]
    smart = [row for row in atoms if row["classification"] == "smart_contract_dedicated_lane"]
    finite = [row for row in atoms if row["classification"] == "finite_field_dedicated_or_prerouted"]
    assert len(smart) == 585
    assert all(row["z3_check_result"] == "unknown" and row["z3_result_class"] == "unknown" for row in smart)
    assert len(finite) == 6
    assert sum(row["z3_check_result"] == "unknown" for row in finite) == 3
    assert sum(row["z3_check_result"] == "lean_verified" for row in finite) == 3
    assert all(row["z3_result_class"] == "unknown" for row in finite)


def test_file_rows_are_unique_and_inside_declared_roots():
    rows = inventory()["files"]
    identities = [(row["repo"], row["path"]) for row in rows]
    assert len(identities) == len(set(identities))
    roots = {x["repo"]: tuple(x["roots"]) for x in validate_scan.EXPECTED_INPUTS}
    for row in rows:
        assert any(row["path"].startswith(root + "/") for root in roots[row["repo"]])


def test_file_and_atom_counts_cross_check():
    data = inventory()
    counts = {}
    for atom in data["unknown_atoms"]:
        key = (atom["repo"], atom["path"])
        counts[key] = counts.get(key, 0) + 1
    for row in data["files"]:
        assert row["unknown_atom_instances"] == counts.get((row["repo"], row["path"]), 0)


def test_report_pins_local_raw_artifacts():
    text = REPORT.read_text(encoding="utf-8")
    for rel in [
        "docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json",
        "scripts/build_structural_lemma_natural_case_scan.py",
        "scripts/validate_structural_lemma_natural_case_scan.py",
        "docs/evidence/2026-12-06-phase4-std-scan/logs/proof/std/algebra/finite_field.log",
        "docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.proof-cert.json",
        "docs/evidence/2026-12-06-phase4-std-scan/manifest.json",
        "structural/structural_lemma_catalog_v1.json",
        "MumeiLean/StructuralLemmas/Boolean.lean",
    ]:
        path = ROOT / rel
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        assert f"| `{rel}` | `{digest}` | {path.stat().st_size} |" in text


def test_report_preserves_dormancy_and_evidence_boundary():
    text = " ".join(REPORT.read_text(encoding="utf-8").split())
    for phrase in [
        "dormant prerequisite",
        "not successful structural-lane application",
        "does not establish translator correctness",
        "does not prove that Z3 never emits `unknown` in any future workload",
        "Synthetic probes, routing skips, dedicated-lane proofs, and artifact copies do not count",
        "does not make the dormant structural-lane roadmap item complete",
    ]:
        assert phrase in text
    assert "**0 established structural-v1 applications**" in text


def test_duplicate_json_key_is_fail_closed(tmp_path):
    path = tmp_path / "inventory.json"
    path.write_text('{"schema":"x","schema":"y"}', encoding="utf-8")
    assert validate_scan.validate(path)["problems"] == ["strict json unreadable"]


def test_nonfinite_json_constant_is_fail_closed(tmp_path):
    path = tmp_path / "inventory.json"
    path.write_text('{"schema": NaN}', encoding="utf-8")
    assert validate_scan.validate(path)["problems"] == ["strict json unreadable"]


def test_nonobject_inventory_is_fail_closed(tmp_path):
    path = tmp_path / "inventory.json"
    path.write_text("[]", encoding="utf-8")
    assert validate_scan.validate(path)["problems"] == ["inventory root is not an object"]


def test_missing_top_level_key_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x.pop("boundary"))
    assert result["outcome"] == "not_established"
    assert "inventory top-level keys mismatch" in problem_set(result)


def test_extra_top_level_key_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x.__setitem__("extra", True))
    assert result["outcome"] == "not_established"
    assert "inventory top-level keys mismatch" in problem_set(result)


def test_scan_input_commit_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["scan_inputs"][0].__setitem__("commit", "0" * 40))
    assert "scan inputs mismatch" in problem_set(result)


def test_scope_exclusion_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["scope_exclusions"].append("test fixtures may count"))
    assert "scope exclusions mismatch" in problem_set(result)


def test_boundary_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x.__setitem__("boundary", "establishes correctness"))
    assert "boundary mismatch" in problem_set(result)


def test_classification_method_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["classification_method"].__setitem__("solver_emission", "z3_unknown proves solver execution"))
    assert "classification method mismatch" in problem_set(result)


def test_generator_pin_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["generator"].__setitem__("script_sha256", "0" * 64))
    assert "generator script pin mismatch" in problem_set(result)


def test_file_row_removal_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["files"].pop())
    assert "summary independent recomputation mismatch" in problem_set(result)


def test_file_unknown_count_mutation_fails(tmp_path):
    def mutate(data):
        row = next(row for row in data["files"] if row["unknown_atom_instances"] > 0)
        row["unknown_atom_instances"] += 1
    result = mutated(tmp_path, mutate)
    assert "file unknown atom count mismatch" in problem_set(result)


def test_duplicate_file_row_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["files"].append(dict(x["files"][0])))
    assert "duplicate file row" in problem_set(result)


def test_file_outside_scan_roots_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["files"][0].__setitem__("path", "tests/fixtures/synthetic.json"))
    assert "file row outside declared scan roots" in problem_set(result)


def test_file_malformed_digest_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["files"][0].__setitem__("sha256", "not-a-sha256"))
    assert "file row digest malformed" in problem_set(result)


def test_unknown_atom_removal_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["unknown_atoms"].pop())
    assert result["outcome"] == "not_established"
    assert "summary independent recomputation mismatch" in problem_set(result)


def test_unknown_atom_classification_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["unknown_atoms"][0].__setitem__("classification", "other_or_unclassified"))
    assert "unknown atom classification recomputation mismatch" in problem_set(result)


def test_unknown_atom_unscanned_path_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["unknown_atoms"][0].__setitem__("path", "docs/analysis/evidence/not-scanned.json"))
    assert "unknown atom references unscanned file" in problem_set(result)


def test_unknown_atom_verdict_mutation_fails(tmp_path):
    def mutate(inventory):
        row = inventory["unknown_atoms"][0]
        row["z3_check_result"] = "unsat"
        row["z3_result_class"] = "unsat"

    result = mutated(tmp_path, mutate)
    assert "unknown atom row has no unknown marker" in problem_set(result)


def test_unknown_atom_tags_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["unknown_atoms"][0].__setitem__("logic_fragment_tags", "smart_contract"))
    assert "unknown atom fragment tags malformed" in problem_set(result)


def test_summary_count_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["summary"].__setitem__("unknown_atom_instances", 0))
    assert "summary independent recomputation mismatch" in problem_set(result)


def test_candidate_count_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["summary"].__setitem__("candidate_unknowns_outside_existing_dedicated_lanes", 1))
    assert "summary independent recomputation mismatch" in problem_set(result)


def test_structural_application_count_mutation_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x["summary"].__setitem__("structural_v1_applicable_cases_established", 1))
    assert "summary independent recomputation mismatch" in problem_set(result)


def test_files_empty_fails(tmp_path):
    result = mutated(tmp_path, lambda x: x.__setitem__("files", []))
    assert "files is not a nonempty list" in problem_set(result)


def test_no_secret_or_checkout_local_path_in_inventory_or_report():
    combined = INVENTORY.read_text(encoding="utf-8") + REPORT.read_text(encoding="utf-8")
    for forbidden in ["sk-or-v1-", "OPENROUTER_API_KEY", "LLM_API_KEY", "/home/ubuntu/"]:
        assert forbidden not in combined
