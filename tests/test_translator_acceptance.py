from __future__ import annotations

import copy
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import jsonschema
import pytest

from bridge import _replay_acceptance_inputs, build_parser, main as bridge_main
from expr_translator import BRIDGE_LEMMA_HASH, TRANSLATOR_VERSION, translate_contract
from external_proof import ExternalProof
from ingest_cert import IngestedAtom, _translator_ir_payload
from semantic_anchor import (
    FragmentError,
    extract_theorem_proposition,
    mumei_to_lean_ast,
    parse_lean_bounded,
    parse_mumei_bounded,
)
from translator_acceptance import (
    ACCEPTANCE_REPORT_SCHEMA,
    BRIDGE_INVENTORY_SCHEMA,
    DIGEST_ALGORITHM,
    REPLAY_EVIDENCE_SCHEMA,
    build_replay_evidence,
    canonical_sha256,
    evaluate_replay_evidence,
    strict_json_loads,
    validate_replay_evidence,
    write_replay_evidence,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_SCHEMA_PATH = REPO_ROOT / "schema" / "translator-replay-evidence.schema.json"
REPORT_SCHEMA_PATH = REPO_ROOT / "schema" / "translator-acceptance-report.schema.json"
INVENTORY_SCHEMA_PATH = REPO_ROOT / "schema" / "bridge-inventory.schema.json"
INTEGER_INVENTORY_PATH = REPO_ROOT / "bridge_inventory" / "integer_bounds.v1.json"


def _load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def _schema_validator(path: Path):
    return jsonschema.Draft202012Validator(_load_json(path))


def make_atom(
    name: str = "sample_atom",
    *,
    module_key: str = "std/math/sample.mm",
    external_proof: ExternalProof | None = None,
    manual_lemma_reason: str | None = None,
) -> IngestedAtom:
    requires = translate_contract("x >= 0")
    ensures = translate_contract("result >= x")
    translator_ir = _translator_ir_payload({}, requires, ensures, None)
    return IngestedAtom(
        module_key=module_key,
        name=name,
        requires_translation=requires,
        ensures_translation=ensures,
        raw_requires="x >= 0",
        raw_ensures="result >= x",
        body_summary="",
        body_expr="",
        body_translation=None,
        z3_check_result="unknown",
        z3_result_class="unknown",
        status="unknown",
        escalation_reason="z3_unknown",
        unknown_obligation_domain="arithmetic",
        logic_fragment_tag="linear_arithmetic",
        logic_fragment_tags=["linear_arithmetic", "bounded_integer"],
        proof_hash="a" * 64,
        translator_version=TRANSLATOR_VERSION,
        bridge_lemma_hash=BRIDGE_LEMMA_HASH,
        binder_mapping={"x": "x", "result": "result"},
        manual_lemma_reason=manual_lemma_reason,
        translator_ir=translator_ir,
        external_proof=external_proof,
    )


def passing_inputs(atom: IngestedAtom) -> dict[tuple[str, str], dict]:
    return {
        (atom.module_key, atom.name): {
            "kernel": {"status": "passed"},
            "axiom_audit": {"status": "passed"},
            "manual_lemma_required": False,
            "partial_translation": False,
        }
    }


def make_evidence(atom: IngestedAtom | None = None) -> dict:
    atom = atom or make_atom()
    return build_replay_evidence(
        [atom],
        "Generated",
        acceptance_inputs=passing_inputs(atom),
    )


CANONICAL_PILOT_PATH = REPO_ROOT / "tests" / "fixtures" / "semantic_anchor" / "bounded_increment.canonical-contract.json"


def load_canonical_pilot() -> dict:
    return _load_json(CANONICAL_PILOT_PATH)


def make_bounded_atom(external_proof: ExternalProof | None = None) -> IngestedAtom:
    requires_source = "x >= 0 && x <= 99"
    ensures_source = "x + 1 <= 100"
    requires = translate_contract(requires_source)
    ensures = translate_contract(ensures_source)
    translator_ir = _translator_ir_payload({}, requires, ensures, None)
    translator_ir["theorem_goal"] = "(x >= 0 && x <= 99) -> (x + 1 <= 100)"
    return IngestedAtom(
        module_key="pilot/bounded_increment",
        name="bounded_increment",
        requires_translation=requires,
        ensures_translation=ensures,
        raw_requires=requires_source,
        raw_ensures=ensures_source,
        body_summary="{ x + 1 }",
        body_expr="{ x + 1 }",
        content_hash="fb0162695337ac1f44bbba4e0c672b9bc869d43122b7d65cddc189ca88330342",
        body_translation=None,
        z3_check_result="unknown",
        z3_result_class="unknown",
        status="unknown",
        escalation_reason="z3_unknown",
        unknown_obligation_domain="arithmetic",
        logic_fragment_tag="linear_arithmetic",
        logic_fragment_tags=["linear_arithmetic", "bounded_integer"],
        proof_hash="b" * 64,
        translator_version=TRANSLATOR_VERSION,
        bridge_lemma_hash=BRIDGE_LEMMA_HASH,
        binder_mapping={"x": "x"},
        manual_lemma_reason=None,
        translator_ir=translator_ir,
        external_proof=external_proof,
    )


def make_anchor_evidence(
    atom: IngestedAtom | None = None,
    *,
    canonical_report: dict | None = None,
) -> dict:
    atom = atom or make_bounded_atom()
    return build_replay_evidence(
        [atom],
        "Generated",
        acceptance_inputs=passing_inputs(atom),
        inventory_files=[INTEGER_INVENTORY_PATH],
        repo_root=REPO_ROOT,
        canonical_contract_report=canonical_report or load_canonical_pilot(),
    )


def test_schema_files_carry_machine_readable_production_correctness_boundary():
    for path, expected in (
        (EVIDENCE_SCHEMA_PATH, "does not claim production translator correctness"),
        (REPORT_SCHEMA_PATH, "never collapsed"),
        (INVENTORY_SCHEMA_PATH, "do not establish production translator correctness"),
    ):
        schema = _load_json(path)
        assert schema["$schema"] == "https://json-schema.org/draft/2020-12/schema"
        assert expected in schema["description"]


def test_canonical_sha256_is_independent_of_object_key_order():
    left = {"b": [2, {"y": "yes", "x": 1}], "a": "mumei"}
    right = {"a": "mumei", "b": [2, {"x": 1, "y": "yes"}]}
    assert canonical_sha256(left) == canonical_sha256(right)
    assert len(canonical_sha256(left)) == 64


def test_build_replay_evidence_shape_matches_schema_and_replay_digests():
    atom = make_atom()
    evidence = make_evidence(atom)
    assert evidence["schema"] == REPLAY_EVIDENCE_SCHEMA
    assert "never claims production translator correctness" in evidence["boundary"]
    assert validate_replay_evidence(evidence) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)

    pair = evidence["pairs"][0]
    assert pair["atom"] == atom.name
    assert pair["module_key"] == atom.module_key
    assert pair["input"]["requires"] == "x >= 0"
    assert pair["input"]["ensures"] == "result >= x"
    assert pair["input"]["escalation_reason"] == "z3_unknown"
    assert pair["input"]["logic_fragment_tags"] == ["linear_arithmetic", "bounded_integer"]
    assert pair["output"]["lean_module"] == "Generated.Std.Math.Sample_mm"
    assert pair["output"]["theorem_name"] == "sample_atom_correct"
    assert "theorem sample_atom_correct" in pair["output"]["theorem_source"]
    assert pair["output"]["translator_ir"]["theorem_goal"]
    assert pair["output"]["translator_version"] == TRANSLATOR_VERSION
    assert pair["output"]["bridge_lemma_hash"] == BRIDGE_LEMMA_HASH
    assert pair["input_digest"]["algorithm"] == DIGEST_ALGORITHM
    assert pair["input_digest"]["value"] == canonical_sha256(pair["input"])
    assert pair["output_digest"]["value"] == canonical_sha256(pair["output"])
    assert pair["proof_origin"] == {"kind": "deterministic_bridge"}
    assert pair["semantic_equivalence"] == {"status": "not_established"}
    assert evidence["omitted"] == []


def test_inventory_reference_is_included_and_byte_digest_matches():
    atom = make_atom()
    evidence = build_replay_evidence(
        [atom],
        "Generated",
        acceptance_inputs=passing_inputs(atom),
        inventory_files=[INTEGER_INVENTORY_PATH],
        repo_root=REPO_ROOT,
    )
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)
    reference = evidence["translator"]["bridge_inventories"][0]
    assert reference["path"] == "bridge_inventory/integer_bounds.v1.json"
    assert reference["inventory_id"] == "integer_bounds"
    assert reference["inventory_version"] == "v1"
    import hashlib

    assert reference["sha256"] == hashlib.sha256(INTEGER_INVENTORY_PATH.read_bytes()).hexdigest()


def test_acceptance_report_matches_schema_and_keeps_production_correctness_separate():
    evidence = make_evidence()
    report = evaluate_replay_evidence(evidence, evidence_sha256="f" * 64)
    assert report["schema"] == ACCEPTANCE_REPORT_SCHEMA
    assert "no semantic-equivalence claim is inferred" in report["boundary"]
    _schema_validator(REPORT_SCHEMA_PATH).validate(report)

    result = report["results"][0]
    assert result["kernel_acceptance"] == {"state": "passed", "accepted": True}
    assert result["translator_current"] == {"state": "current", "current": True}
    assert result["axiom_audit"] == {"state": "passed", "passed": True}
    assert result["replay_integrity"] == {"state": "verified", "verified": True}
    assert result["certificate_promotion"] == {"state": "permitted", "permitted": True}
    assert result["blocking_reasons"] == []
    assert result["semantic_equivalence"] == {"state": "not_established", "established": False}
    assert result["production_correctness_claim"] == "not_established"
    assert "semantic_equivalence_not_established" in result["assurance_gaps"]
    assert report["summary"] == {
        "total_pairs": 1,
        "omitted_pairs": 0,
        "certificate_promotion_permitted": 1,
        "certificate_promotion_blocked": 0,
        "semantic_equivalence_established": 0,
        "semantic_correspondence_established": 0,
        "agent_generated_candidates": 0,
    }


@pytest.mark.parametrize("kernel_status", ["failed", "not_run", "error"])
def test_kernel_status_is_reported_independently_and_blocks_promotion(kernel_status):
    atom = make_atom()
    inputs = passing_inputs(atom)
    inputs[(atom.module_key, atom.name)]["kernel"]["status"] = kernel_status
    evidence = build_replay_evidence([atom], "Generated", acceptance_inputs=inputs)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["kernel_acceptance"] == {"state": kernel_status, "accepted": False}
    assert result["certificate_promotion"]["state"] == "blocked"
    assert f"kernel_{kernel_status}" in result["blocking_reasons"]
    assert result["axiom_audit"]["passed"] is True


@pytest.mark.parametrize("audit_status", ["rejected", "error", "not_run"])
def test_axiom_audit_status_is_reported_independently_and_blocks_promotion(audit_status):
    atom = make_atom()
    inputs = passing_inputs(atom)
    inputs[(atom.module_key, atom.name)]["axiom_audit"]["status"] = audit_status
    evidence = build_replay_evidence([atom], "Generated", acceptance_inputs=inputs)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["axiom_audit"] == {"state": audit_status, "passed": False}
    assert result["certificate_promotion"]["state"] == "blocked"
    assert f"axiom_audit_{audit_status}" in result["blocking_reasons"]
    assert result["kernel_acceptance"]["accepted"] is True


@pytest.mark.parametrize(
    ("z3_check_result", "z3_result_class", "escalation_reason"),
    [
        ("sat", "sat", "z3_sat"),
        ("unsat", "unsat", "z3_unsat"),
        ("sat", "inside_fragment", "z3_inside_fragment"),
    ],
)
def test_non_candidate_source_is_blocked_even_if_runtime_inputs_pass(
    z3_check_result,
    z3_result_class,
    escalation_reason,
):
    evidence = make_evidence()
    pair = evidence["pairs"][0]
    pair["input"]["z3_check_result"] = z3_check_result
    pair["input"]["z3_result_class"] = z3_result_class
    pair["input"]["escalation_reason"] = escalation_reason
    pair["input_digest"]["value"] = canonical_sha256(pair["input"])
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert "source_not_lean_candidate" in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "blocked"
    assert result["kernel_acceptance"]["accepted"] is True


def test_spurious_candidate_source_remains_eligible():
    evidence = make_evidence()
    pair = evidence["pairs"][0]
    pair["input"]["z3_check_result"] = "sat"
    pair["input"]["z3_result_class"] = "spurious_candidate"
    pair["input"]["escalation_reason"] = "spurious_candidate"
    pair["input_digest"]["value"] = canonical_sha256(pair["input"])
    pair["pair_id"] = pair["input_digest"]["value"]
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert "source_not_lean_candidate" not in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "permitted"


def test_stale_translator_blocks_without_changing_kernel_or_audit_dimensions():
    evidence = make_evidence()
    evidence["translator"]["translator_version"] = "mumei-lean-translator-ir-v1"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["translator_current"] == {"state": "stale", "current": False}
    assert "stale_translator_or_bridge_inventory" in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "blocked"
    assert result["kernel_acceptance"]["accepted"] is True
    assert result["axiom_audit"]["passed"] is True


@pytest.mark.parametrize("field", ["input", "output"])
def test_replay_digest_mismatch_blocks(field):
    evidence = make_evidence()
    pair = evidence["pairs"][0]
    if field == "input":
        pair["input"]["requires"] = "x > 0"
    else:
        pair["output"]["theorem_source"] += "\n-- tampered\n"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["replay_integrity"] == {"state": "mismatch", "verified": False}
    assert "replay_digest_mismatch" in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "blocked"


def test_pair_identity_is_included_in_replay_digest():
    first = make_atom("same_source", module_key="std/math/a.mm")
    second = make_atom("same_source", module_key="std/math/b.mm")
    inputs = passing_inputs(first) | passing_inputs(second)
    evidence = build_replay_evidence([first, second], "Generated", acceptance_inputs=inputs)
    assert validate_replay_evidence(evidence) == []
    assert evidence["pairs"][0]["pair_id"] != evidence["pairs"][1]["pair_id"]

    evidence["pairs"][0]["atom"] = "renamed_atom"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["replay_integrity"] == {"state": "mismatch", "verified": False}
    assert "replay_digest_mismatch" in result["blocking_reasons"]


def test_pair_id_must_match_canonical_input_digest():
    evidence = make_evidence()
    evidence["pairs"][0]["pair_id"] = "0" * 64
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["replay_integrity"] == {"state": "mismatch", "verified": False}
    assert "replay_digest_mismatch" in result["blocking_reasons"]


def test_partial_translation_blocks_even_when_kernel_and_audit_pass():
    atom = make_atom()
    inputs = passing_inputs(atom)
    inputs[(atom.module_key, atom.name)]["partial_translation"] = True
    evidence = build_replay_evidence([atom], "Generated", acceptance_inputs=inputs)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert "partial_translation" in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "blocked"


def test_pair_level_stale_translator_blocks_even_when_artifact_is_current():
    evidence = make_evidence()
    pair = evidence["pairs"][0]
    pair["output"]["translator_version"] = "mumei-lean-translator-ir-v1"
    pair["output_digest"]["value"] = canonical_sha256(pair["output"])
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["translator_current"] == {"state": "stale", "current": False}
    assert "stale_translator_or_bridge_inventory" in result["blocking_reasons"]
    assert result["replay_integrity"]["verified"] is True


def test_empty_rendered_theorem_is_omitted_not_replayed(monkeypatch):
    import translator_acceptance

    monkeypatch.setattr(translator_acceptance, "render_theorem", lambda atom: "")
    evidence = build_replay_evidence([make_atom()], "Generated")
    assert evidence["pairs"] == []
    assert evidence["omitted"] == [{
        "atom": "sample_atom",
        "module_key": "std/math/sample.mm",
        "reason": "renderer_returned_empty_theorem",
    }]
    assert validate_replay_evidence(evidence) == []


def test_canonical_json_rejects_non_finite_numbers():
    with pytest.raises(ValueError):
        canonical_sha256({"value": float("nan")})


def test_manual_lemma_requirement_blocks_even_when_kernel_and_audit_pass():
    atom = make_atom()
    inputs = passing_inputs(atom)
    inputs[(atom.module_key, atom.name)]["manual_lemma_required"] = True
    evidence = build_replay_evidence([atom], "Generated", acceptance_inputs=inputs)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert "manual_lemma_required" in result["blocking_reasons"]
    assert result["certificate_promotion"]["state"] == "blocked"


def test_agent_generated_candidate_is_distinguished_and_not_promoted_by_origin_alone():
    proof = ExternalProof(atom="sample_atom", tactic_script="omega", attempts=2)
    atom = make_atom(external_proof=proof)
    evidence = make_evidence(atom)
    pair = evidence["pairs"][0]
    assert pair["proof_origin"]["kind"] == "agent_generated_candidate"
    assert pair["proof_origin"]["source"] == "ai_generated_proof"
    assert pair["proof_origin"]["attempts"] == 2

    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["proof_origin"] == {
        "kind": "agent_generated_candidate",
        "agent_generated_candidate": True,
    }
    assert result["certificate_promotion"]["state"] == "permitted"
    assert "agent_generated_candidate_accepted_only_after_deterministic_gates" in result["assurance_gaps"]
    assert result["production_correctness_claim"] == "not_established"
    assert evaluate_replay_evidence(evidence)["summary"]["agent_generated_candidates"] == 1


def test_external_witness_is_not_classified_as_agent_generated():
    proof = ExternalProof(
        atom="sample_atom",
        witness_lemma="MumeiLean.Algebra.arith_add_monotone",
        source="handwritten_witness",
    )
    atom = make_atom(external_proof=proof)
    evidence = make_evidence(atom)
    assert evidence["pairs"][0]["proof_origin"]["kind"] == "external_candidate"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["proof_origin"]["agent_generated_candidate"] is False


def test_semantic_evidence_is_reported_without_production_correctness_upgrade():
    evidence = make_evidence()
    pair = evidence["pairs"][0]
    pair["semantic_equivalence"] = {
        "status": "established",
        "evidence": {
            "kind": "pair_level_semantic_preservation_proof",
            "artifact_sha256": "0" * 64,
        },
    }
    assert validate_replay_evidence(evidence) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_equivalence"]["established"] is True
    assert result["production_correctness_claim"] == "not_established"
    assert "semantic_equivalence_not_established" not in result["assurance_gaps"]
    assert "production_correctness_evidence_unverified" in result["assurance_gaps"]


@pytest.mark.parametrize(
    ("status", "claim"),
    [
        ("outside_scope", "outside_scope"),
        ("stale", "stale"),
    ],
)
def test_non_established_semantic_states_are_propagated(status, claim):
    evidence = make_evidence()
    evidence["pairs"][0]["semantic_equivalence"]["status"] = status
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["production_correctness_claim"] == claim
    assert f"semantic_equivalence_{status}" in result["assurance_gaps"]


def test_bounded_integer_anchor_fixture_replays_canonical_input_to_kernel_accepted_evidence():
    evidence = make_anchor_evidence()
    assert validate_replay_evidence(evidence) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)

    pair = evidence["pairs"][0]
    canonical = pair["canonical_contract"]
    assert len(canonical["hash"]) == 64
    assert canonical["hash_algorithm"] == "sha256(canonical-contract-json-v1)"
    assert canonical["hash_scope"] == "elaborated_representation_not_semantic_equivalence"
    assert canonical["surface"]["requires"] == pair["input"]["requires"]
    assert canonical["surface"]["ensures"] == pair["input"]["ensures"]
    assert pair["semantic_anchor"]["status"] == "established"
    assert pair["semantic_anchor"]["fragment"] == "bounded_integer_arithmetic/v1"
    helper_names = {
        entry["name"] for entry in pair["semantic_anchor"]["bridge_inventory"]["entries"]
    }
    assert "arith_add_upper_bound" in helper_names
    assert pair["semantic_anchor"]["bridge_inventory"]["sha256"] == evidence["translator"]["bridge_inventories"][0]["sha256"]

    report = evaluate_replay_evidence(evidence)
    _schema_validator(REPORT_SCHEMA_PATH).validate(report)
    result = report["results"][0]
    assert result["kernel_acceptance"] == {"state": "passed", "accepted": True}
    assert result["semantic_correspondence"] == {
        "state": "established",
        "established": True,
        "anchor_present": True,
        "anchor_current": True,
    }
    assert result["certificate_promotion"] == {"state": "permitted", "permitted": True}
    assert result["semantic_equivalence"]["established"] is False
    assert result["production_correctness_claim"] == "not_established"
    assert report["summary"]["semantic_correspondence_established"] == 1


def test_kernel_acceptance_and_semantic_correspondence_are_independent_negative_states():
    evidence = make_anchor_evidence()
    evidence["pairs"][0]["acceptance_inputs"]["kernel"]["status"] = "failed"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["kernel_acceptance"]["accepted"] is False
    assert result["semantic_correspondence"]["established"] is True
    assert result["certificate_promotion"]["state"] == "blocked"

    unanchored = make_evidence()
    unanchored_result = evaluate_replay_evidence(unanchored)["results"][0]
    assert unanchored_result["kernel_acceptance"]["accepted"] is True
    assert unanchored_result["semantic_correspondence"] == {
        "state": "not_established",
        "established": False,
        "anchor_present": False,
        "anchor_current": False,
    }
    assert unanchored_result["production_correctness_claim"] == "not_established"


def test_agent_generated_candidate_requires_deterministic_kernel_gates_not_proof_origin():
    proof = ExternalProof(atom="bounded_increment", tactic_script="omega", attempts=1)
    atom = make_bounded_atom(external_proof=proof)
    evidence = make_anchor_evidence(atom)
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["proof_origin"]["agent_generated_candidate"] is True
    assert result["semantic_correspondence"]["established"] is True
    assert result["certificate_promotion"] == {"state": "permitted", "permitted": True}

    evidence["pairs"][0]["acceptance_inputs"]["kernel"]["status"] = "not_run"
    unchecked = evaluate_replay_evidence(evidence)["results"][0]
    assert unchecked["semantic_correspondence"]["established"] is True
    assert unchecked["certificate_promotion"]["state"] == "blocked"
    assert "kernel_not_run" in unchecked["blocking_reasons"]

    unanchored = make_evidence(make_bounded_atom(external_proof=proof))
    unanchored_result = evaluate_replay_evidence(unanchored)["results"][0]
    assert unanchored_result["certificate_promotion"]["state"] == "permitted"


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("x + 1 <= 100", ("cmp", "<=", ("add", ("var", "x"), ("num", 1)), ("num", 100))),
        ("x - 1 >= -2", ("cmp", ">=", ("sub", ("var", "x"), ("num", 1)), ("num", -2))),
        (
            "x >= 0 && x <= 99",
            ("and", ("cmp", ">=", ("var", "x"), ("num", 0)), ("cmp", "<=", ("var", "x"), ("num", 99))),
        ),
    ],
)
def test_bounded_parser_accepts_only_linear_integer_arithmetic_shapes(source, expected):
    assert parse_mumei_bounded(source) == expected


def test_bounded_parser_lowers_mumei_formula_to_lean_operators():
    source = parse_mumei_bounded("x >= 0 && x + 1 <= 100")
    expected = parse_lean_bounded("(x ≥ 0) ∧ (x + 1 ≤ 100)")
    assert mumei_to_lean_ast(source) == expected


@pytest.mark.parametrize(
    "source",
    [
        "x * 2 <= 100",
        "arr[i] <= 100",
        "forall k: k <= 100",
        "x <= y <= 100",
        "x ∧ 1",
        "x >= 0 -> x <= 1",
        "x +",
        "",
    ],
)
def test_bounded_parser_rejects_outside_fragment_syntax(source):
    with pytest.raises(FragmentError):
        parse_mumei_bounded(source)


def test_extract_theorem_proposition_fails_closed_for_multiline_or_missing_goal():
    assert extract_theorem_proposition("theorem t (x : Int) :\n    x + 1 ≤ 100 := by\n  omega") == "x + 1 ≤ 100"
    with pytest.raises(FragmentError):
        extract_theorem_proposition("theorem t (x : Int) :\n    x + 1 ≤\n    100 := by\n  omega")
    with pytest.raises(FragmentError):
        extract_theorem_proposition("theorem t (x : Int) : x + 1 ≤ 100 := by\n  omega")


def test_integer_inventory_path_traversal_is_fail_closed():
    evidence = make_anchor_evidence()
    evidence["translator"]["bridge_inventories"][0]["path"] = "../integer_bounds.v1.json"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_correspondence"]["anchor_current"] is False
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_anchor_mismatch" in result["blocking_reasons"]


def test_integer_inventory_digest_drift_blocks_anchor_recheck():
    evidence = make_anchor_evidence()
    evidence["translator"]["bridge_inventories"][0]["sha256"] = "0" * 64
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_correspondence"]["anchor_current"] is False
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_anchor_mismatch" in result["blocking_reasons"]


def test_semantic_anchor_checker_identity_is_fail_closed():
    evidence = make_anchor_evidence()
    evidence["pairs"][0]["semantic_anchor"]["checker"] = "semantic-anchor-checker/v0"
    problems = validate_replay_evidence(evidence)
    assert any("semantic_anchor.checker" in problem for problem in problems)


def test_canonical_hash_mismatch_is_fail_closed():
    evidence = make_anchor_evidence()
    pair = evidence["pairs"][0]
    pair["canonical_contract"]["hash"] = "0" * 64
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_correspondence"]["anchor_current"] is False
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_anchor_mismatch" in result["blocking_reasons"]


def test_canonical_atom_content_hash_mismatch_is_fail_closed():
    atom = make_bounded_atom()
    atom.content_hash = "0" * 64
    evidence = make_anchor_evidence(atom)
    pair = evidence["pairs"][0]
    assert pair["semantic_anchor"]["status"] == "not_established"
    assert pair["semantic_anchor"]["checks"][1]["item"] == "canonical_surface_matches_translator_input"
    content_check = next(
        check for check in pair["semantic_anchor"]["checks"]
        if check["item"] == "canonical_atom_content_matches_translator_input"
    )
    assert content_check["result"] == "failed"
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_correspondence_not_established" in result["blocking_reasons"]


def test_strict_json_rejects_duplicate_keys_and_non_finite_numbers():
    with pytest.raises(ValueError, match="duplicate JSON object key"):
        strict_json_loads('{"outer":{"atoms":1,"atoms":2}}')
    with pytest.raises(ValueError, match="non-finite JSON number"):
        strict_json_loads('{"value": NaN}')


def test_translator_input_drift_is_fail_closed_even_when_replay_digest_is_updated():
    evidence = make_anchor_evidence()
    pair = evidence["pairs"][0]
    pair["input"]["requires"] = "x >= 1 && x <= 99"
    pair["input_digest"]["value"] = canonical_sha256(pair["input"])
    pair["pair_id"] = pair["input_digest"]["value"]
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["replay_integrity"]["verified"] is True
    assert result["semantic_correspondence"]["anchor_current"] is False
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_anchor_mismatch" in result["blocking_reasons"]


def test_generated_theorem_goal_drift_is_fail_closed():
    evidence = make_anchor_evidence()
    pair = evidence["pairs"][0]
    pair["output"]["theorem_source"] = pair["output"]["theorem_source"].replace("x + 1 ≤ 100", "x + 2 ≤ 100")
    pair["output_digest"]["value"] = canonical_sha256(pair["output"])
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["replay_integrity"]["verified"] is True
    assert result["semantic_correspondence"]["anchor_current"] is False
    assert result["certificate_promotion"]["state"] == "blocked"


def test_unsupported_fragment_is_outside_scope_not_accepted():
    canonical = copy.deepcopy(load_canonical_pilot())
    canonical["atoms"][0]["canonical"]["quantifiers"] = [{
        "kind": "sum",
        "var": "k",
        "start": "0",
        "end": "n",
        "condition": "true",
        "lowering_status": "lowered",
    }]
    canonical["atoms"][0]["canonical_contract_hash"] = canonical_sha256(canonical["atoms"][0]["canonical"])
    evidence = make_anchor_evidence(canonical_report=canonical)
    pair = evidence["pairs"][0]
    assert pair["semantic_anchor"]["status"] == "outside_scope"
    assert "quantifiers" in pair["semantic_anchor"]["unsupported_features"]
    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_correspondence"]["state"] == "outside_scope"
    assert result["certificate_promotion"]["state"] == "blocked"
    assert "semantic_correspondence_outside_scope" in result["blocking_reasons"]


def test_canonical_report_missing_atom_or_malformed_report_fails_closed():
    with pytest.raises(ValueError, match="does not disclose atom"):
        make_anchor_evidence(canonical_report={"schema": "mumei.canonical-contract-report/v1", "atoms": []})
    malformed = copy.deepcopy(load_canonical_pilot())
    malformed["atoms"][0]["canonical_contract_hash"] = "not-a-hash"
    with pytest.raises(ValueError, match="invalid canonical contract report"):
        make_anchor_evidence(canonical_report=malformed)


def test_semantic_anchor_and_canonical_contract_must_appear_together():
    evidence = make_anchor_evidence()
    pair = evidence["pairs"][0]
    pair.pop("semantic_anchor")
    problems = validate_replay_evidence(evidence)
    assert any("present together" in problem for problem in problems)
    with pytest.raises(jsonschema.ValidationError):
        _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)


@pytest.mark.parametrize(
    ("mutate", "expected"),
    [
        (lambda p: p.pop("pairs"), "missing keys"),
        (lambda p: p.update(schema="wrong"), "schema"),
        (lambda p: p.update(extra=True), "unexpected keys"),
        (lambda p: p["pairs"][0].pop("semantic_equivalence"), "missing keys"),
        (lambda p: p["pairs"][0].update(unknown=True), "unexpected keys"),
        (lambda p: p["pairs"][0]["input"].update(logic_fragment_tags="linear"), "logic_fragment_tags"),
        (lambda p: p["pairs"][0]["input_digest"].update(algorithm="sha256"), "algorithm"),
        (lambda p: p["pairs"][0]["acceptance_inputs"]["kernel"].update(status="yes"), "kernel"),
        (lambda p: p["pairs"][0]["proof_origin"].update(kind="trusted"), "proof_origin.kind"),
        (lambda p: p["pairs"][0]["proof_origin"].update(script_sha256="nothex"), "script_sha256"),
        (lambda p: p["pairs"][0]["proof_origin"].update(attempts=True), "attempts"),
        (lambda p: p["translator"]["bridge_inventories"].append({"path": "x", "inventory_id": "i", "inventory_version": "v1", "sha256": "bad"}), "sha256"),
        (lambda p: p["omitted"].append({"atom": "a"}), "missing keys"),
        (lambda p: p["pairs"][0].update(pair_id="nothex"), "pair_id"),
    ],
)
def test_validate_replay_evidence_rejects_malformed_shapes(mutate, expected):
    evidence = make_evidence()
    mutate(evidence)
    problems = validate_replay_evidence(evidence)
    assert problems
    assert any(expected in problem for problem in problems)


def test_validate_replay_evidence_rejects_duplicate_pair_ids():
    evidence = make_evidence()
    evidence["pairs"].append(copy.deepcopy(evidence["pairs"][0]))
    problems = validate_replay_evidence(evidence)
    assert any("duplicate pair id" in problem for problem in problems)


def test_validate_replay_evidence_requires_semantic_evidence_object_when_established():
    evidence = make_evidence()
    evidence["pairs"][0]["semantic_equivalence"]["status"] = "established"
    problems = validate_replay_evidence(evidence)
    assert any("semantic_equivalence.evidence" in problem for problem in problems)
    with pytest.raises(jsonschema.ValidationError):
        _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)


def test_integer_bridge_inventory_matches_schema_shape_and_boundary():
    inventory = _load_json(INTEGER_INVENTORY_PATH)
    assert inventory["schema"] == BRIDGE_INVENTORY_SCHEMA
    assert inventory["lane"] == "inventory_only"
    assert "do not establish production translator correctness" in inventory["boundary"]
    _schema_validator(INVENTORY_SCHEMA_PATH).validate(inventory)
    assert inventory["inventory_id"] == "integer_bounds"
    assert inventory["inventory_version"] == "v1"
    assert len(inventory["entries"]) == 8


def test_integer_inventory_entries_exist_in_committed_lean_modules():
    inventory = _load_json(INTEGER_INVENTORY_PATH)
    seen = set()
    for entry in inventory["entries"]:
        assert entry["theorem"] not in seen
        seen.add(entry["theorem"])
        module_path = REPO_ROOT / Path(*entry["module"].split(".")).with_suffix(".lean")
        assert module_path.exists()
        text = module_path.read_text(encoding="utf-8")
        assert f"theorem {entry['name']}" in text
        assert "not production translator correctness" in entry["boundary"]
        assert entry["evidence"]["kernel"]["state"] == "kernel_checked_by_library_build"
        assert entry["evidence"]["semantic_equivalence"]["state"] == "not_established"
        assert entry["evidence"]["axiom_audit"]["state"] == "not_run"


def test_integer_inventory_exactly_covers_arithmetic_bridge_catalog_lemmas():
    catalog = _load_json(REPO_ROOT / "bridge_lemma_catalog.json")
    expected = set(catalog["obligation_classes"]["arithmetic_obligation"])
    actual = {entry["theorem"] for entry in _load_json(INTEGER_INVENTORY_PATH)["entries"]}
    assert actual == expected


def test_integer_inventory_v1_has_no_semantic_or_axiom_overclaim():
    inventory = _load_json(INTEGER_INVENTORY_PATH)
    for entry in inventory["entries"]:
        assert entry["evidence"]["semantic_equivalence"]["state"] == "not_established"
        assert entry["evidence"]["axiom_audit"]["state"] == "not_run"
        assert "production translator correctness" in entry["boundary"]


def test_write_replay_evidence_round_trip_validates(tmp_path):
    atom = make_atom()
    target = tmp_path / "evidence.json"
    payload = write_replay_evidence(
        target,
        [atom],
        "Generated",
        acceptance_inputs=passing_inputs(atom),
        inventory_files=[INTEGER_INVENTORY_PATH],
        repo_root=REPO_ROOT,
    )
    loaded = json.loads(target.read_text(encoding="utf-8"))
    assert loaded == payload
    assert validate_replay_evidence(loaded) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(loaded)



def test_replay_acceptance_inputs_distinguish_lake_missing_not_run():
    atom = make_atom()
    metadata = {atom.name: {"manual_lemma_reason": None, "axiom_audit": "error"}}
    inputs = _replay_acceptance_inputs(
        [[atom]],
        [[atom.name]],
        [[atom.name]],
        [metadata],
        kernel_status_override="not_run",
    )
    assert inputs[(atom.module_key, atom.name)] == {
        "kernel": {"status": "not_run"},
        "axiom_audit": {"status": "error"},
        "manual_lemma_required": False,
        "partial_translation": False,
    }


def test_replay_acceptance_inputs_preserve_metadata_manual_state():
    atom = make_atom()
    metadata = {atom.name: {"manual_lemma_reason": "needs_manual", "axiom_audit": "passed"}}
    inputs = _replay_acceptance_inputs(
        [[atom]],
        [[atom.name]],
        [[]],
        [metadata],
    )
    assert inputs[(atom.module_key, atom.name)]["kernel"] == {"status": "passed"}
    assert inputs[(atom.module_key, atom.name)]["manual_lemma_required"] is True
    assert inputs[(atom.module_key, atom.name)]["axiom_audit"] == {"status": "passed"}


def test_bridge_no_build_writes_replayable_evidence_with_inventory_reference(tmp_path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps({
            "version": "1.0",
            "timestamp": "2026-12-19T00:00:00Z",
            "mumei_version": "test",
            "z3_version": "test",
            "file": "std/math.mm",
            "atoms": [{
                "name": "open_obligation",
                "requires": "x > 0",
                "ensures": "result >= x",
                "z3_check_result": "unknown",
                "z3_result_class": "unknown",
                "status": "unknown",
                "escalation_reason": "z3_unknown",
                "content_hash": "h",
                "proof_hash": "p",
                "dependencies": [],
                "effects": [],
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
            }],
            "package_name": "test",
            "package_version": "0",
            "certificate_hash": "",
            "all_verified": False,
        }),
        encoding="utf-8",
    )
    fake_repo = tmp_path / "repo"
    inventory_dir = fake_repo / "bridge_inventory"
    inventory_dir.mkdir(parents=True)
    (inventory_dir / "integer_bounds.v1.json").write_bytes(INTEGER_INVENTORY_PATH.read_bytes())
    out_dir = tmp_path / "generated"
    evidence_path = tmp_path / "replay.json"

    rc = bridge_main([
        "--cert", str(cert_path),
        "--out-dir", str(out_dir),
        "--module-prefix", "Gen",
        "--no-build",
        "--no-export",
        "--repo-dir", str(fake_repo),
        "--replay-evidence", str(evidence_path),
    ])

    assert rc == 0
    evidence = json.loads(evidence_path.read_text(encoding="utf-8"))
    assert validate_replay_evidence(evidence) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)
    assert len(evidence["pairs"]) == 1
    pair = evidence["pairs"][0]
    assert pair["atom"] == "open_obligation"
    assert pair["acceptance_inputs"]["kernel"] == {"status": "not_run"}
    assert pair["acceptance_inputs"]["axiom_audit"] == {"status": "not_run"}
    assert pair["acceptance_inputs"]["partial_translation"] is False
    assert pair["semantic_equivalence"]["status"] == "not_established"
    assert evidence["translator"]["bridge_inventories"][0]["path"] == "bridge_inventory/integer_bounds.v1.json"
    assert "theorem open_obligation_correct" in pair["output"]["theorem_source"]


def test_write_replay_evidence_fails_before_writing_invalid_inventory_reference(tmp_path):
    bad_inventory = tmp_path / "bad-inventory.json"
    bad_inventory.write_text(json.dumps({"inventory_id": "", "inventory_version": ""}), encoding="utf-8")
    target = tmp_path / "evidence.json"
    with pytest.raises(ValueError, match="invalid replay evidence"):
        write_replay_evidence(target, [], "Generated", inventory_files=[bad_inventory])
    assert not target.exists()


def run_cli(*args: object) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "check_translator_acceptance.py"), *map(str, args)],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        check=False,
    )


def test_acceptance_cli_passes_clean_evidence_and_emits_schema_valid_report(tmp_path):
    evidence_path = tmp_path / "evidence.json"
    evidence_path.write_text(json.dumps(make_evidence()), encoding="utf-8")
    report_path = tmp_path / "report.json"
    proc = run_cli(evidence_path, "--output", report_path)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == ""
    report = json.loads(report_path.read_text(encoding="utf-8"))
    _schema_validator(REPORT_SCHEMA_PATH).validate(report)
    assert report["summary"]["certificate_promotion_permitted"] == 1
    assert report["results"][0]["production_correctness_claim"] == "not_established"


@pytest.mark.parametrize(
    ("kernel", "report_only", "exit_code", "outcome"),
    [
        ("passed", False, 0, "passed"),
        ("failed", False, 1, "failed"),
        ("failed", True, 0, "failed"),
        ("not_run", False, 1, "inconclusive"),
        ("error", True, 0, "inconclusive"),
    ],
)
def test_external_claim_reports_exact_run_bytes(tmp_path, kernel, report_only, exit_code, outcome):
    evidence = make_evidence()
    evidence["pairs"][0]["acceptance_inputs"]["kernel"]["status"] = kernel
    artifact = tmp_path / "evidence.json"
    artifact.write_bytes(json.dumps(evidence, indent=1).encode() + b"\r\n")
    bundle = tmp_path / "run"
    options = ["--report-only"] if report_only else []
    proc = run_cli(artifact, "--claim-dir", bundle, *options)
    assert proc.returncode == exit_code, proc.stderr
    assert proc.stdout == ""
    claim = _load_json(bundle / "claim.json")
    _schema_validator(REPO_ROOT / "schema/external-check-claim.schema.json").validate(claim)
    assert claim["reported_outcome"] == outcome
    assert _load_json(bundle / "options.json") == {"report_only": report_only}
    assert claim["freshness_key"] == {
        f"{name}_sha256": hashlib.sha256(path.read_bytes()).hexdigest()
        for name, path in [
            ("artifact", artifact),
            *((name, bundle / f"{name}.json") for name in ("toolchain", "options", "profile")),
        ]
    }
    report = bundle / "report.json"
    assert claim["provenance"]["report_sha256"] == hashlib.sha256(report.read_bytes()).hexdigest()
    assert _load_json(report)["evidence_sha256"] == claim["freshness_key"]["artifact_sha256"]
    assert report.read_bytes() == run_cli(artifact, *options).stdout.encode()


def test_external_claim_is_not_updated_on_non_claim_or_invalid_runs(tmp_path):
    artifact = tmp_path / "evidence.json"
    artifact.write_text(json.dumps(make_evidence()), encoding="utf-8")
    bundle = tmp_path / "run"
    assert run_cli(artifact, "--claim-dir", bundle).returncode == 0
    original = {p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in bundle.iterdir()}
    assert run_cli("--help").returncode == 0
    assert run_cli(artifact).returncode == 0
    assert run_cli(artifact, "--claim-dir", bundle).returncode == 2
    assert run_cli(artifact, "--claim-dir", bundle, "--output", tmp_path / "report").returncode == 2
    unused = tmp_path / "unused"
    sentinel = "FAKE_SECRET_NEVER_EMIT"
    for malformed in (
        f'{{"{sentinel}": 1, "{sentinel}": 2}}',
        json.dumps({**make_evidence(), sentinel: True}),
        json.dumps(make_evidence()).replace('"sample_atom"', r'"\ud800"'),
    ):
        artifact.write_text(malformed, encoding="utf-8")
        proc = run_cli(artifact, "--claim-dir", unused)
        assert proc.returncode == 2
        assert not proc.stdout
        assert sentinel not in proc.stderr
    assert not unused.exists()
    assert {p.name: (p.read_bytes(), p.stat().st_mtime_ns) for p in bundle.iterdir()} == original


@pytest.mark.parametrize("status", ["established", "not_established"])
@pytest.mark.parametrize("invalid_evidence", [None, []], ids=["null", "array"])
def test_external_claim_rejects_non_object_semantic_evidence(tmp_path, status, invalid_evidence):
    payload = make_evidence()
    payload["pairs"][0]["semantic_equivalence"] = {"status": status, "evidence": invalid_evidence}
    with pytest.raises(jsonschema.ValidationError):
        _schema_validator(EVIDENCE_SCHEMA_PATH).validate(payload)
    assert any("semantic_equivalence.evidence: expected object" in problem
               for problem in validate_replay_evidence(payload))
    artifact = tmp_path / "evidence.json"
    artifact.write_text(json.dumps(payload), encoding="utf-8")
    bundle = tmp_path / "run"
    proc = run_cli(artifact, "--claim-dir", bundle)
    assert proc.returncode == 2, proc.stderr
    assert not bundle.exists()


def test_external_claim_updates_outcome_only_after_rerun(tmp_path):
    evidence = make_evidence()
    artifact = tmp_path / "evidence.json"
    artifact.write_text(json.dumps(evidence), encoding="utf-8")
    initial = tmp_path / "initial"
    assert run_cli(artifact, "--claim-dir", initial).returncode == 0
    old_claim = (initial / "claim.json").read_bytes()
    evidence["pairs"][0]["acceptance_inputs"]["axiom_audit"]["status"] = "rejected"
    artifact.write_text(json.dumps(evidence), encoding="utf-8")
    assert (initial / "claim.json").read_bytes() == old_claim
    rerun = tmp_path / "rerun"
    assert run_cli(artifact, "--claim-dir", rerun).returncode == 1
    new_claim = _load_json(rerun / "claim.json")
    assert new_claim["reported_outcome"] == "failed"
    assert new_claim["freshness_key"]["artifact_sha256"] != json.loads(old_claim)["freshness_key"]["artifact_sha256"]
    assert (initial / "claim.json").read_bytes() == old_claim


def test_external_claim_binds_manifest_inputs_to_run(tmp_path, monkeypatch):
    import check_translator_acceptance
    import external_check_claim

    artifact = tmp_path / "evidence.json"
    artifact.write_text(json.dumps(make_anchor_evidence()), encoding="utf-8")

    def run(name, expected_code, *options):
        bundle = tmp_path / name
        monkeypatch.setattr(sys, "argv", ["checker", str(artifact), "--claim-dir", str(bundle), *options])
        assert check_translator_acceptance.main() == expected_code
        return _load_json(bundle / "claim.json"), _load_json(bundle / "report.json")

    original, _ = run("original", 0)
    manifest = _load_json(tmp_path / "original" / "toolchain.json")
    assert manifest["integer_inventory_sha256"] == hashlib.sha256(INTEGER_INVENTORY_PATH.read_bytes()).hexdigest()

    def assert_changed(claim, dimension):
        assert [
            key for key in original["freshness_key"]
            if original["freshness_key"][key] != claim["freshness_key"][key]
        ] == [f"{dimension}_sha256"]

    changed, _ = run("options", 0, "--report-only")
    assert_changed(changed, "options")
    with monkeypatch.context() as patch:
        patch.setattr(external_check_claim, "PROFILE_VERSION", "translator-acceptance/v2")
        changed, _ = run("profile", 0)
        assert_changed(changed, "profile")
    monkeypatch.setattr(check_translator_acceptance, "TRANSLATOR_VERSION", "different-version")
    changed, report = run("toolchain", 1)
    assert_changed(changed, "toolchain")
    assert changed["reported_outcome"] == "failed"
    assert "stale_translator_or_bridge_inventory" in report["results"][0]["blocking_reasons"]


def test_external_claim_round_trips_through_rust_consumer(tmp_path):
    consumer = os.environ.get("MUMEI_EXTERNAL_CLAIM_TEST_CORE")
    if not consumer:
        pytest.skip("set MUMEI_EXTERNAL_CLAIM_TEST_CORE to the core checkout with a built debug CLI")
    core = Path(consumer)
    artifact = tmp_path / "evidence.json"
    artifact.write_text(json.dumps(make_evidence()), encoding="utf-8")
    bundle = tmp_path / "run"
    assert run_cli(artifact, "--claim-dir", bundle).returncode == 0
    assert (core / "schema/external-check-claim.schema.json").read_bytes() == (
        REPO_ROOT / "schema/external-check-claim.schema.json"
    ).read_bytes()
    inputs = [artifact, *(bundle / f"{name}.json" for name in ("toolchain", "options", "profile"))]

    def project(paths):
        proc = subprocess.run(
            [str(core / "target/debug/mumei"), "claims", str(core / "std/contracts.mm"),
             "--external-check-claim", str(bundle / "claim.json"), *map(str, paths),
             "--out-dir", str(tmp_path), "--format", "json"],
            cwd=core, text=True, capture_output=True, check=False,
        )
        assert proc.returncode == 0, proc.stderr
        return _load_json(tmp_path / "claimbook.json")["external_check"]

    assert project(inputs)["status"] == "freshness_only"
    for index, dimension in enumerate(("artifact", "toolchain", "options", "profile")):
        changed = tmp_path / f"changed-{dimension}.json"
        changed.write_bytes(inputs[index].read_bytes() + b" ")
        paths = inputs.copy()
        paths[index] = changed
        assert project(paths) == {"status": "stale", "check": "translator_acceptance", "changed_dimensions": [dimension]}


def test_acceptance_cli_emits_bounded_integer_semantic_correspondence(tmp_path):
    evidence_path = tmp_path / "evidence.json"
    report_path = tmp_path / "report.json"
    evidence_path.write_text(json.dumps(make_anchor_evidence(), indent=2) + "\n", encoding="utf-8")

    completed = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "check_translator_acceptance.py"),
            str(evidence_path),
            "--output",
            str(report_path),
        ],
        text=True,
        capture_output=True,
        check=False,
    )

    assert completed.returncode == 0, completed.stderr
    report = json.loads(report_path.read_text())
    _schema_validator(REPORT_SCHEMA_PATH).validate(report)
    assert report["summary"]["semantic_correspondence_established"] == 1
    assert report["results"][0]["semantic_correspondence"]["established"] is True
    assert report["results"][0]["production_correctness_claim"] == "not_established"


def test_acceptance_cli_blocks_semantic_anchor_mismatch(tmp_path):
    evidence = make_anchor_evidence()
    evidence["pairs"][0]["semantic_anchor"]["status"] = "established"
    evidence["pairs"][0]["semantic_anchor"]["checks"][0]["result"] = "passed"
    evidence["pairs"][0]["canonical_contract"]["hash"] = "0" * 64
    evidence_path = tmp_path / "evidence.json"
    report_path = tmp_path / "report.json"
    evidence_path.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")

    completed = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "check_translator_acceptance.py"),
            str(evidence_path),
            "--output",
            str(report_path),
        ],
        text=True,
        capture_output=True,
        check=False,
    )

    assert completed.returncode == 1
    report = json.loads(report_path.read_text())
    assert "semantic_anchor_mismatch" in report["results"][0]["blocking_reasons"]


def test_acceptance_cli_blocks_failed_kernel_by_default_and_report_only_relaxes_exit(tmp_path):
    atom = make_atom()
    inputs = passing_inputs(atom)
    inputs[(atom.module_key, atom.name)]["kernel"]["status"] = "failed"
    evidence = build_replay_evidence([atom], "Generated", acceptance_inputs=inputs)
    evidence_path = tmp_path / "blocked.json"
    evidence_path.write_text(json.dumps(evidence), encoding="utf-8")

    proc = run_cli(evidence_path)
    assert proc.returncode == 1
    report = json.loads(proc.stdout)
    assert report["results"][0]["certificate_promotion"]["state"] == "blocked"

    report_only = run_cli(evidence_path, "--report-only")
    assert report_only.returncode == 0
    assert json.loads(report_only.stdout)["results"][0]["kernel_acceptance"]["state"] == "failed"


def test_acceptance_cli_fails_closed_when_pairs_are_omitted(tmp_path, monkeypatch):
    import translator_acceptance

    monkeypatch.setattr(translator_acceptance, "render_theorem", lambda atom: "")
    evidence = build_replay_evidence([make_atom()], "Generated")
    evidence_path = tmp_path / "omitted.json"
    evidence_path.write_text(json.dumps(evidence), encoding="utf-8")

    proc = run_cli(evidence_path)
    assert proc.returncode == 1
    report = json.loads(proc.stdout)
    assert report["summary"]["total_pairs"] == 0
    assert report["summary"]["omitted_pairs"] == 1
    assert run_cli(evidence_path, "--report-only").returncode == 0


def test_acceptance_cli_rejects_malformed_json_and_schema_violations(tmp_path):
    bad_json = tmp_path / "bad.json"
    bad_json.write_text("{not json", encoding="utf-8")
    assert run_cli(bad_json).returncode == 2

    duplicate_json = tmp_path / "duplicate.json"
    duplicate_json.write_text('{"schema":"x","schema":"x"}', encoding="utf-8")
    duplicate_proc = run_cli(duplicate_json)
    assert duplicate_proc.returncode == 2
    assert "duplicate JSON object key" in duplicate_proc.stderr

    invalid = tmp_path / "invalid.json"
    invalid.write_text(json.dumps({"schema": REPLAY_EVIDENCE_SCHEMA}), encoding="utf-8")
    proc = run_cli(invalid)
    assert proc.returncode == 2
    assert "missing keys" in proc.stderr


def test_bridge_cli_exposes_replay_evidence_with_boundary_wording():
    parser = build_parser()
    actions = {action.dest: action for action in parser._actions}
    assert "replay_evidence" in actions
    help_text = actions["replay_evidence"].help or ""
    assert "not production translator correctness evidence" in help_text


def test_empty_replay_evidence_is_valid_but_has_no_promoted_pairs():
    evidence = build_replay_evidence([], "Generated")
    assert validate_replay_evidence(evidence) == []
    _schema_validator(EVIDENCE_SCHEMA_PATH).validate(evidence)
    report = evaluate_replay_evidence(evidence)
    assert report["summary"]["total_pairs"] == 0
    assert report["summary"]["certificate_promotion_blocked"] == 0
