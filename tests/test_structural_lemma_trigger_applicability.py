import hashlib
import json
import re
from pathlib import Path

import scripts.assess_structural_lemma_trigger_applicability as assessor

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "docs/evidence/2026-12-10-structural-lemma-trigger-applicability/assessment.json"


def artifact():
    return json.loads(ARTIFACT.read_text(encoding="utf-8"))


def test_analysis_report_digest_pins_match_current_files():
    report = (ROOT / "docs/analysis/2026-12-10-structural-lemma-trigger-applicability.md").read_text(encoding="utf-8")
    pins = re.findall(r"\| `((?:docs|scripts|tests|MumeiLean|structural)/[^`]+)` \| `([0-9a-f]{64})` \| ([0-9,]+) \|", report)
    assert len(pins) >= 15
    checked = 0
    for rel, digest, byte_text in pins:
        if rel == "tests/test_structural_lemma_trigger_applicability.py":
            continue
        path = ROOT / rel
        assert path.is_file(), rel
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, rel
        assert path.stat().st_size == int(byte_text.replace(",", "")), rel
        checked += 1
    assert checked == len(pins) - 1


def test_analysis_report_expected_assessment_digest_matches_artifact():
    report = (ROOT / "docs/analysis/2026-12-10-structural-lemma-trigger-applicability.md").read_text(encoding="utf-8")
    digest = hashlib.sha256(ARTIFACT.read_bytes()).hexdigest()
    assert f"Expected assessment digest at this revision: `{digest}`" in report


def test_committed_assessment_exactly_matches_recompute():
    assert artifact() == assessor.assess(ROOT)


def test_scan_totals_and_unknown_atoms_are_recomputed_from_raw_certificates():
    data = artifact()
    assert data["std_scan"]["proof_cert_files"] == 59
    assert data["std_scan"]["atoms"] == 356
    assert data["std_scan"]["z3_check_result_counts"] == {"skipped": 3, "unknown": 3, "unsat": 350}
    assert [row["name"] for row in data["std_scan"]["unknown_atoms"]] == [
        "ff_zero_eq_zero",
        "ff_mul_add_distributive",
        "ff_pow_square_expands",
    ]
    assert all(row["module"] == "std/algebra/finite_field.mm" for row in data["std_scan"]["unknown_atoms"])


def test_trigger_totals_remain_zero_of_three_at_current_evidence_revision():
    assert artifact()["totals"] == {
        "certificate_unknown_atoms": 3,
        "solver_emitted_unknown_atoms": 0,
        "pre_solver_finite_field_routing_evidence_atoms": 3,
        "structural_v1_applicable_atoms": 0,
        "structural_lane_reentry_trigger_atoms": 0,
    }


def test_each_unknown_atom_separates_solver_routing_and_structural_fragment_boundaries():
    rows = artifact()["unknown_atom_assessment"]
    assert len(rows) == 3
    for row in rows:
        assert row["certificate_unknown"] is True
        assert row["naturally_occurring_tracked_std_scan_row"] is True
        assert row["solver_process_started"] is False
        assert row["solver_execution_evidence"] == "empty_start_consistent_with_pre_solver_finite_field_route"
        assert row["solver_emitted_unknown_established"] is False
        assert row["pre_solver_finite_field_routing_evidence"] is True
        assert row["dedicated_finite_field_lane"] is True
        assert row["structural_v1_fragment_applicability"] == "outside_scope"
        assert row["structural_v1_fragment_applicable"] is False
        assert row["structural_lane_reentry_trigger"] is False
        assert row["encoding"] == "int"


def test_finite_field_live_replay_is_separate_generated_theorem_evidence():
    rows = artifact()["finite_field_live_replay"]
    assert [row["route"] for row in rows] == ["cert_run", "bundle_run"]
    for row in rows:
        assert row["rows"] == row["lean_verified"] == 3
        assert row["proof_hashes_match_std_unknowns"] is True
        assert row["known_witness_used_false"] is True
        assert row["scoped_allowance_applied_false"] is True
        assert row["consumer_audit_overall_status"] == "pass"


def test_current_structural_audit_is_kernel_checked_but_audit_only():
    data = artifact()["current_structural_lane_audit"]
    assert data["lane"] == "audit_only"
    assert data["problems"] == []
    assert data["theorem_results"] == 8
    assert data["all_passed_exact_propext"] is True


def test_input_pins_and_pinlists_verify():
    data = artifact()
    for row in data["input_pins"].values():
        path = ROOT / row["path"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"]
        assert path.stat().st_size == row["bytes"]
    assert data["pinlist_validation"]["std_scan"]["verified"] is True
    assert data["pinlist_validation"]["std_scan"]["entries"] == 127
    assert data["pinlist_validation"]["finite_field_live_replay"]["verified"] is True
    assert data["pinlist_validation"]["finite_field_live_replay"]["entries"] == 20


def test_sha256sums_validation_detects_mismatch(tmp_path):
    target = tmp_path / "artifact.txt"
    target.write_text("actual", encoding="utf-8")
    sums = tmp_path / "SHA256SUMS"
    sums.write_text(f"{'0' * 64}  artifact.txt\n", encoding="utf-8")
    result = assessor.verify_sha256sums(tmp_path, sums, tmp_path)
    assert result["verified"] is False
    assert result["mismatches"] == ["artifact.txt"]


def test_sha256sums_validation_rejects_traversal_and_duplicates(tmp_path):
    target = tmp_path / "artifact.txt"
    target.write_text("actual", encoding="utf-8")
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    sums = tmp_path / "SHA256SUMS"
    sums.write_text(
        f"{digest}  artifact.txt\n{digest}  artifact.txt\n{digest}  ../outside.txt\n",
        encoding="utf-8",
    )
    result = assessor.verify_sha256sums(tmp_path, sums, tmp_path)
    assert result["verified"] is False
    assert result["duplicate_entries"] == ["artifact.txt"]
    assert result["invalid_paths"] == ["../outside.txt"]


def test_positive_structural_applicability_is_not_inferred_without_model_evidence():
    status, reasons = assessor.v1_fragment_status({
        "encoding": "nat",
        "logic_fragment_tags": [" arithmetic "],
        "requires": "n >= 0",
        "ensures": "result >= 0",
        "body_expr": "n + 1",
    })
    assert status == "not_established"
    assert reasons == ["no byte-pinned evidence maps this obligation into a catalogued v1 structural fragment"]


def test_solver_process_start_alone_does_not_establish_solver_emitted_unknown():
    cert = {
        "atoms": [{
            "name": "probe",
            "proof_hash": "0" * 64,
            "z3_check_result": "unknown",
            "encoding": "int",
            "logic_fragment_tags": ["finite_field"],
            "solver_process_metadata": {"process_start_time": "2026-12-06T00:00:00Z"},
        }]
    }
    rows = assessor.assess_unknown_atoms(cert, {"candidates": []}, {"lemmas": []})
    assert rows[0]["solver_process_started"] is True
    assert rows[0]["solver_execution_evidence"] == "process_started_but_solver_emitted_unknown_not_independently_established"
    assert rows[0]["solver_emitted_unknown_established"] is False
    assert rows[0]["structural_lane_reentry_trigger"] is False


def test_assessment_tamper_is_detected_by_exact_recompute(tmp_path):
    mutated = json.loads(ARTIFACT.read_text(encoding="utf-8"))
    mutated["totals"]["structural_v1_applicable_atoms"] = 1
    assert mutated != assessor.assess(ROOT)
