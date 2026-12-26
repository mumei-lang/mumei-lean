"""Tests for N2 ``kernel_statement`` metadata capture and export.

Covers profile ``mumei.kernel-statement-correspondence.int-scalar/v1``:
- byte-exact capture on the default Int render path (body-semantics and
  contract-only fallback, including binder mapping),
- omission on every non-default path (bv64, smart-contract trace, sort/swap/
  induction bridges, finite-field, loop-VC, task_group:any, known witness,
  external/AI proof, open Classical / noncomputable defs),
- threading through ``write_modules`` -> ``bridge.py`` -> ``export_cert.py``
  for both ``unknown -> lean_verified`` (``lean_metadata`` /
  ``lean_result_metadata``) and ``--dual-check`` (``lean_dual_check``),
- non-promoting / evidence-metadata-only behavior and existing certificate
  hash/verdict invariants.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

import bridge
import export_cert
from expr_translator import (
    BRIDGE_LEMMA_HASH,
    OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
    TRANSLATOR_VERSION,
)
from external_proof import AI_GENERATED_PROOF, ExternalProof
from ingest_cert import (
    collect_unknown_atoms,
    render_module,
    render_theorem,
    render_theorem_with_statement,
    write_modules,
)
from tests.evidence_fixtures import evidence_generation


FIXTURES = Path(__file__).resolve().parent / "fixtures"
GUARD_TRACE_FIXTURE = FIXTURES / "guard_trace_demo.proof-cert.json"
ACCESS_CONTROL_FIXTURE = FIXTURES / "access_control_demo.proof-cert.json"
CEI_FIXTURE = FIXTURES / "cei_demo.proof-cert.json"
EXISTS_PIVOT_FIXTURE = FIXTURES / "std_list_exists_pivot_partition.proof-cert.json"
SUM_NONNEG_FIXTURE = FIXTURES / "std_math_patterns_sum_nonneg.proof-cert.json"
FF_COMMUTATIVITY_FIXTURE = FIXTURES / "std_algebra_finite_field_ff_mul_commutative.proof-cert.json"
FF_ASSOCIATIVITY_FIXTURE = FIXTURES / "std_algebra_finite_field_ff_mul_associative.proof-cert.json"


EXPECTED_CLAMP_INC_STATEMENT = (
    "def clampIncResult (x y : Int) : Int :=\n"
    "  if x > y then x + y * 2 else x - y - 1\n\n"
    "theorem clamp_inc_correct (x y : Int) (result : Int) "
    "(h_body : result = clampIncResult x y) :\n"
    "    (x ≥ 0 ∧ y ≠ 3) → (result ≥ x ∨ result = 0 - y)"
)

EXPECTED_KEYWORD_BIND_STATEMENT = (
    "theorem keyword_bind_correct (fun_binder result : Int) :\n"
    "    (True) → (fun_binder ≥ fun_binder)"
)


def _base_atom(
    name: str,
    *,
    requires: str = "true",
    ensures: str = "result >= 0",
    body_expr: str = "",
    z3_check_result: str = "unknown",
    encoding: str = "int",
    binder_mapping: dict[str, str] | None = None,
    translator_ir: dict | None = None,
) -> dict:
    atom: dict = {
        "name": name,
        "requires": requires,
        "ensures": ensures,
        "body_expr": body_expr,
        "body_summary": body_expr,
        "z3_check_result": z3_check_result,
        "z3_result_class": z3_check_result,
        "status": "verified" if z3_check_result == "unsat" else "unknown",
        "content_hash": f"ch-{name}",
        "proof_hash": f"ph-{name}",
        "dependencies": [],
        "effects": [],
        "encoding": encoding,
        "evidence_generation": evidence_generation(integer_encoding=encoding),
        "translator_version": TRANSLATOR_VERSION,
        "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
    }
    if binder_mapping is not None:
        atom["binder_mapping"] = binder_mapping
    if translator_ir is not None:
        atom["translator_ir"] = translator_ir
    return atom


def _clamp_inc_atom(*, z3_check_result: str = "unknown") -> dict:
    return _base_atom(
        "clamp_inc",
        requires="x >= 0 && y != 3",
        ensures="result >= x || result == 0 - y",
        body_expr="{ if x > y { x + y * 2 } else { x - y - 1 } }",
        z3_check_result=z3_check_result,
        binder_mapping={"x": "x", "y": "y", "result": "result"},
        translator_ir={
            "sort": "contract_obligation",
            "binders": [
                {
                    "mumei_name": "x",
                    "lean_name": "x",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "param",
                },
                {
                    "mumei_name": "y",
                    "lean_name": "y",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "param",
                },
                {
                    "mumei_name": "result",
                    "lean_name": "result",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "result",
                },
            ],
            "theorem_goal": "(x >= 0 && y != 3) -> (result >= x || result == 0 - y)",
            "lowering_rules": ["contract_lowering", "type_system_mapping"],
            "semantic_gap_notes": [],
            "proof_trace_hints": [],
            "requires_bridge_lemmas": [],
        },
    )


def _keyword_bind_atom(*, z3_check_result: str = "unknown") -> dict:
    return _base_atom(
        "keyword_bind",
        requires="true",
        ensures="fun >= fun",
        body_expr="{ fun }",
        z3_check_result=z3_check_result,
        binder_mapping={"fun": "fun_binder", "result": "result"},
        translator_ir={
            "sort": "contract_obligation",
            "binders": [
                {
                    "mumei_name": "fun",
                    "lean_name": "fun_binder",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "param",
                },
                {
                    "mumei_name": "result",
                    "lean_name": "result",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "result",
                },
            ],
            "theorem_goal": "(true) -> (fun >= fun)",
            "lowering_rules": ["contract_lowering", "type_system_mapping"],
            "semantic_gap_notes": [],
            "proof_trace_hints": [],
            "requires_bridge_lemmas": [],
        },
    )


def _cert(file: str, atoms: list[dict], *, certificate_hash: str = "abc123") -> dict:
    return {
        "version": "1.1",
        "timestamp": "1970-01-01T00:00:00Z",
        "mumei_version": "synthetic-v1-consumer-fixture",
        "z3_version": "synthetic-v1-consumer-fixture",
        "file": file,
        "atoms": atoms,
        "certificate_hash": certificate_hash,
        "all_verified": False,
    }


def _collect_single(atom_dict: dict, *, file: str = "p.mm"):
    atoms = collect_unknown_atoms(_cert(file, [atom_dict]))
    assert len(atoms) == 1
    return atoms[0]


def test_render_theorem_with_statement_clamp_inc_byte_exact():
    atom = _collect_single(_clamp_inc_atom())
    rendered = render_theorem_with_statement(atom)
    assert rendered.source == render_theorem(atom)
    assert rendered.kernel_statement == EXPECTED_CLAMP_INC_STATEMENT
    assert " := by" not in rendered.kernel_statement
    def_part, thm_part = rendered.kernel_statement.split("\n\n", 1)
    assert f"{def_part}\n\n" in rendered.source
    assert f"{thm_part} := by\n" in rendered.source


def test_render_theorem_with_statement_keyword_bind_byte_exact():
    atom = _collect_single(_keyword_bind_atom())
    rendered = render_theorem_with_statement(atom)
    assert rendered.source == render_theorem(atom)
    assert rendered.kernel_statement == EXPECTED_KEYWORD_BIND_STATEMENT
    assert " := by" not in rendered.kernel_statement
    assert f"{rendered.kernel_statement} := by\n" in rendered.source


def test_render_theorem_with_statement_omitted_for_bv64():
    atom = _collect_single(
        _base_atom(
            "bv_add",
            requires="x >= 0",
            ensures="result == x + 1",
            body_expr="{ x + 1 }",
            encoding="bv64",
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert rendered.source == render_theorem(atom)
    assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_smart_contract_traces():
    for fixture in (GUARD_TRACE_FIXTURE, ACCESS_CONTROL_FIXTURE, CEI_FIXTURE):
        atoms = collect_unknown_atoms(json.loads(fixture.read_text()))
        assert atoms
        for atom in atoms:
            rendered = render_theorem_with_statement(atom)
            assert rendered.source == render_theorem(atom)
            assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_bridges():
    sort_atom = _collect_single(
        _base_atom(
            "insertion_sort_ascending",
            requires="n >= 0",
            ensures="forall(i, 0, n - 1, arr[i] <= arr[i + 1])",
        )
    )
    assert render_theorem_with_statement(sort_atom).kernel_statement is None

    for fixture in (EXISTS_PIVOT_FIXTURE, SUM_NONNEG_FIXTURE):
        [atom] = collect_unknown_atoms(json.loads(fixture.read_text()))
        rendered = render_theorem_with_statement(atom)
        assert rendered.source == render_theorem(atom)
        assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_known_witness_delegate():
    atom = _collect_single(
        _base_atom(
            "abs_saturating",
            requires="true",
            ensures="result >= 0",
            body_expr="",
        ),
        file="std/math/abs.mm",
    )
    rendered = render_theorem_with_statement(atom)
    assert "MumeiLean.StdMathAbs.abs_saturating_correct" in rendered.source
    assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_finite_field():
    for fixture in (FF_COMMUTATIVITY_FIXTURE, FF_ASSOCIATIVITY_FIXTURE):
        [atom] = collect_unknown_atoms(json.loads(fixture.read_text()))
        rendered = render_theorem_with_statement(atom)
        assert rendered.source == render_theorem(atom)
        assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_loop_vc():
    atom = _collect_single(
        _base_atom(
            "count_up",
            requires="n >= 0",
            ensures="result == n",
            body_expr=(
                "{ let i = 0; while i < n invariant: i >= 0 && i <= n "
                "decreases: n - i { i = i + 1 }; i }"
            ),
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert "∀ i : Int" in rendered.source
    assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_any_group():
    atom = _collect_single(
        _base_atom(
            "pick_any",
            requires="x >= 0",
            ensures="result >= x",
            body_expr="{ task_group:any { task { x }; task { x + 1 } } }",
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert "∈" in rendered.source
    assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_external_ai_proof():
    atom = _collect_single(_clamp_inc_atom())
    atom.external_proof = ExternalProof(
        atom="clamp_inc",
        tactic_script="omega",
        source=AI_GENERATED_PROOF,
    )
    rendered = render_theorem_with_statement(atom)
    assert "external_proof:" in rendered.source
    assert rendered.kernel_statement is None


def test_render_theorem_with_statement_omitted_for_noncomputable_prop_def():
    atom = _collect_single(
        _base_atom(
            "flag_choose",
            requires="true",
            ensures="result >= 0",
            body_expr="{ if flag { 1 } else { 0 } }",
            translator_ir={
                "binders": [
                    {
                        "mumei_name": "flag",
                        "lean_name": "flag",
                        "mumei_type": "bool",
                        "lean_type": "Prop",
                        "role": "param",
                    },
                    {
                        "mumei_name": "result",
                        "lean_name": "result",
                        "mumei_type": "i64",
                        "lean_type": "Int",
                        "role": "result",
                    },
                ]
            },
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert "open Classical in\nnoncomputable def " in rendered.source
    assert rendered.kernel_statement is None


def test_write_modules_captures_exact_statements_and_clears_stale(tmp_path: Path):
    atoms = collect_unknown_atoms(
        _cert(
            "p.mm",
            [
                _clamp_inc_atom(),
                _keyword_bind_atom(),
                _base_atom("bv_add", encoding="bv64"),
            ],
        )
    )
    captured: dict[tuple[str, str], str] = {("p", "bv_add"): "stale"}
    written = write_modules(atoms, tmp_path, "Generated", kernel_statements=captured)
    assert len(written) == 1
    lean_text = written[0].read_text()

    assert captured == {
        ("p", "clamp_inc"): EXPECTED_CLAMP_INC_STATEMENT,
        ("p", "keyword_bind"): EXPECTED_KEYWORD_BIND_STATEMENT,
    }
    def_part, thm_part = EXPECTED_CLAMP_INC_STATEMENT.split("\n\n", 1)
    assert f"{def_part}\n\n" in lean_text
    assert f"{thm_part} := by\n" in lean_text
    assert f"{EXPECTED_KEYWORD_BIND_STATEMENT} := by\n" in lean_text

    # render_module without kernel_statements stays backward-compatible.
    assert render_module("p", "Generated", atoms) == lean_text


def test_export_cert_preserves_and_omits_kernel_statement_without_promoting():
    cert = _cert("p.mm", [_clamp_inc_atom(), _keyword_bind_atom()])
    upgraded = export_cert.upgrade_certificate(
        cert=cert,
        proved_atoms=["clamp_inc", "keyword_bind"],
        failed_atoms=[],
        lean_version="4.15.0",
        atom_metadata={
            "clamp_inc": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "kernel_statement": EXPECTED_CLAMP_INC_STATEMENT,
            },
            "keyword_bind": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "kernel_statement": EXPECTED_KEYWORD_BIND_STATEMENT,
            },
        },
    )
    assert "certificate_hash" not in upgraded
    by_name = {a["name"]: a for a in upgraded["atoms"]}
    assert by_name["clamp_inc"]["z3_check_result"] == "lean_verified"
    assert (
        by_name["clamp_inc"]["lean_result_metadata"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert (
        by_name["clamp_inc"]["lean_metadata"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert (
        by_name["keyword_bind"]["lean_result_metadata"]["kernel_statement"]
        == EXPECTED_KEYWORD_BIND_STATEMENT
    )
    assert (
        by_name["keyword_bind"]["lean_metadata"]["kernel_statement"]
        == EXPECTED_KEYWORD_BIND_STATEMENT
    )

    # Non-promoting: kernel_statement alone does not promote a failed atom.
    failed_cert = export_cert.upgrade_certificate(
        cert=cert,
        proved_atoms=["clamp_inc"],
        failed_atoms=["clamp_inc"],
        lean_version="4.15.0",
        atom_metadata={
            "clamp_inc": {
                "status": "manual_lemma_required",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "kernel_statement": EXPECTED_CLAMP_INC_STATEMENT,
            },
        },
    )
    failed_atom = {a["name"]: a for a in failed_cert["atoms"]}["clamp_inc"]
    assert failed_atom["z3_check_result"] == "unknown"
    assert failed_atom["status"] == "unknown"

    # Known-witness metadata never exposes kernel_statement, and None is omitted.
    kw_cert = _cert(
        "std/math.mm",
        [
            _base_atom("abs_saturating", requires="true", ensures="result >= 0"),
            _base_atom("plain_none", requires="true", ensures="result >= 0"),
        ],
    )
    kw_upgraded = export_cert.upgrade_certificate(
        cert=kw_cert,
        proved_atoms=["abs_saturating", "plain_none"],
        failed_atoms=[],
        lean_version="4.15.0",
        known_witness_override=["abs_saturating"],
        atom_metadata={
            "abs_saturating": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "known_witness_used": True,
                "kernel_statement": "should-be-stripped",
            },
            "plain_none": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "kernel_statement": None,
            },
        },
    )
    kw_by_name = {a["name"]: a for a in kw_upgraded["atoms"]}
    assert "kernel_statement" not in kw_by_name["abs_saturating"]["lean_result_metadata"]
    assert "kernel_statement" not in kw_by_name["plain_none"]["lean_result_metadata"]


def test_export_cert_dual_check_preserves_kernel_statement():
    cert = _cert(
        "p.mm",
        [
            _clamp_inc_atom(z3_check_result="unsat"),
            _keyword_bind_atom(z3_check_result="unsat"),
        ],
    )
    upgraded = export_cert.upgrade_certificate(
        cert=cert,
        proved_atoms=["clamp_inc", "keyword_bind"],
        failed_atoms=[],
        lean_version="4.15.0",
        dual_check=True,
        atom_metadata={
            "clamp_inc": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "axiom_audit": "passed",
                "kernel_axioms": ["propext"],
                "kernel_statement": EXPECTED_CLAMP_INC_STATEMENT,
            },
            "keyword_bind": {
                "status": "lean_verified",
                "translator_version": TRANSLATOR_VERSION,
                "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
                "axiom_audit": "passed",
                "kernel_axioms": [],
                "kernel_statement": EXPECTED_KEYWORD_BIND_STATEMENT,
            },
        },
    )
    assert "certificate_hash" not in upgraded
    by_name = {a["name"]: a for a in upgraded["atoms"]}
    assert by_name["clamp_inc"]["z3_check_result"] == "unsat"
    assert (
        by_name["clamp_inc"]["lean_dual_check"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert by_name["keyword_bind"]["z3_check_result"] == "unsat"
    assert (
        by_name["keyword_bind"]["lean_dual_check"]["kernel_statement"]
        == EXPECTED_KEYWORD_BIND_STATEMENT
    )


def _mock_passing_lake_and_audit(monkeypatch):
    def fake_lake_build(repo_dir: Path, log_path: Path):
        log_path.write_text("Build completed successfully.\n")
        return 0, 0.12

    def fake_audit(
        atoms_per_payload,
        proved_per_payload,
        per_payload_failed,
        rc,
        repo_dir,
        out_dir,
        module_prefix,
    ):
        by_atom = {}
        results = {}
        for atoms in atoms_per_payload:
            for atom in atoms:
                key = bridge._atom_key(atom)
                thm = f"{module_prefix}.{atom.name}_correct"
                scoped = {
                    "axioms": [],
                    "effective_audit_status": "passed",
                    "raw_axiom_audit_status": "passed",
                    "scoped_allowance_applied": False,
                    "scoped_allowance_reason": None,
                    "axiom_audit_policy": "default",
                    "encoding": atom.encoding,
                }
                by_atom[key] = (thm, scoped)
                results[thm] = scoped
        return results, by_atom

    monkeypatch.setattr(bridge, "_run_lake_build", fake_lake_build)
    monkeypatch.setattr(bridge, "_audit_proved_atoms", fake_audit)
    monkeypatch.setattr(bridge, "_lake_command_prefix", lambda repo_dir: ["lake"])


def test_bridge_end_to_end_exports_kernel_statement_for_unknown_and_dual_check(
    tmp_path: Path, monkeypatch
):
    _mock_passing_lake_and_audit(monkeypatch)
    repo_dir = tmp_path / "repo"
    (repo_dir / "generated" / "Generated").mkdir(parents=True)

    # 1. unknown -> lean_verified path
    unknown_cert = tmp_path / "unknown.proof-cert.json"
    unknown_out = tmp_path / "unknown.lean-cert.json"
    unknown_cert.write_text(
        json.dumps(
            _cert(
                "p.mm",
                [
                    _clamp_inc_atom(z3_check_result="unknown"),
                    _keyword_bind_atom(z3_check_result="unknown"),
                    _base_atom(
                        "bv_add",
                        requires="x >= 0",
                        ensures="result == x + 1",
                        body_expr="{ x + 1 }",
                        encoding="bv64",
                    ),
                    _base_atom(
                        "sc_guard",
                        translator_ir={
                            "obligation_class": OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
                            "guard_trace": {
                                "ops": ["enter", "exit"],
                                "expected_outcome": "some",
                            },
                        },
                    ),
                ],
            )
        )
    )
    rc = bridge.main(
        [
            "--cert",
            str(unknown_cert),
            "--out-dir",
            str(tmp_path / "gen_unknown"),
            "--lean-cert-out",
            str(unknown_out),
            "--repo-dir",
            str(repo_dir),
            "--no-tactic-search",
        ]
    )
    assert rc == 0
    exported = json.loads(unknown_out.read_text())
    by_name = {a["name"]: a for a in exported["atoms"]}
    assert by_name["clamp_inc"]["z3_check_result"] == "lean_verified"
    assert (
        by_name["clamp_inc"]["lean_result_metadata"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert (
        by_name["clamp_inc"]["lean_metadata"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert by_name["keyword_bind"]["z3_check_result"] == "lean_verified"
    assert (
        by_name["keyword_bind"]["lean_result_metadata"]["kernel_statement"]
        == EXPECTED_KEYWORD_BIND_STATEMENT
    )
    assert "kernel_statement" not in by_name["bv_add"]["lean_result_metadata"]
    assert "kernel_statement" not in by_name["sc_guard"]["lean_result_metadata"]

    # 2. --dual-check path for Z3-unsat atoms
    dual_cert = tmp_path / "dual.proof-cert.json"
    dual_out = tmp_path / "dual.lean-cert.json"
    dual_cert.write_text(
        json.dumps(
            _cert(
                "p.mm",
                [
                    _clamp_inc_atom(z3_check_result="unsat"),
                    _keyword_bind_atom(z3_check_result="unsat"),
                ],
            )
        )
    )
    rc_dual = bridge.main(
        [
            "--cert",
            str(dual_cert),
            "--dual-check",
            "--out-dir",
            str(tmp_path / "gen_dual"),
            "--lean-cert-out",
            str(dual_out),
            "--repo-dir",
            str(repo_dir),
            "--no-tactic-search",
        ]
    )
    assert rc_dual == 0
    exported_dual = json.loads(dual_out.read_text())
    dual_by_name = {a["name"]: a for a in exported_dual["atoms"]}
    assert dual_by_name["clamp_inc"]["z3_check_result"] == "unsat"
    assert (
        dual_by_name["clamp_inc"]["lean_dual_check"]["kernel_statement"]
        == EXPECTED_CLAMP_INC_STATEMENT
    )
    assert dual_by_name["keyword_bind"]["z3_check_result"] == "unsat"
    assert (
        dual_by_name["keyword_bind"]["lean_dual_check"]["kernel_statement"]
        == EXPECTED_KEYWORD_BIND_STATEMENT
    )


def _chained_bounds_atom(*, z3_check_result: str = "unknown") -> dict:
    return _base_atom(
        "bounded_inc",
        requires="0 <= x < 10",
        ensures="1 <= result <= 10",
        body_expr="{ x + 1 }",
        z3_check_result=z3_check_result,
        binder_mapping={"x": "x", "result": "result"},
        translator_ir={
            "sort": "contract_obligation",
            "binders": [
                {
                    "mumei_name": "x",
                    "lean_name": "x",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "param",
                },
                {
                    "mumei_name": "result",
                    "lean_name": "result",
                    "mumei_type": "i64",
                    "lean_type": "Int",
                    "role": "result",
                },
            ],
            "theorem_goal": "(0 <= x < 10) -> (1 <= result <= 10)",
            "lowering_rules": ["contract_lowering", "type_system_mapping"],
            "semantic_gap_notes": [],
            "proof_trace_hints": [],
            "requires_bridge_lemmas": [],
        },
    )


EXPECTED_CHAINED_BOUNDS_STATEMENT = (
    "def boundedIncResult (x : Int) : Int :=\n"
    "  x + 1\n\n"
    "theorem bounded_inc_correct (x : Int) (result : Int) "
    "(h_body : result = boundedIncResult x) :\n"
    "    (( 0 ≤ x ∧ x < 10 )) → (( 1 ≤ result ∧ result ≤ 10 ))"
)


def test_render_theorem_with_statement_chained_comparison_two_link():
    atom = _collect_single(_chained_bounds_atom())
    rendered = render_theorem_with_statement(atom)
    assert rendered.source == render_theorem(atom)
    assert rendered.kernel_statement == EXPECTED_CHAINED_BOUNDS_STATEMENT
    assert "0 ≤ x < 10" not in rendered.source
    assert "1 ≤ result ≤ 10" not in rendered.source


def test_render_theorem_with_statement_chained_comparison_three_link_and_body_if():
    atom = _collect_single(
        _base_atom(
            "ordered_clamp",
            requires="0 <= a <= b < c",
            ensures="0 <= result <= c",
            body_expr="{ if 0 <= a < b { a + 1 } else { b } }",
            binder_mapping={"a": "a", "b": "b", "c": "c", "result": "result"},
            translator_ir={
                "sort": "contract_obligation",
                "binders": [
                    {
                        "mumei_name": name,
                        "lean_name": name,
                        "mumei_type": "i64",
                        "lean_type": "Int",
                        "role": "result" if name == "result" else "param",
                    }
                    for name in ("a", "b", "c", "result")
                ],
            },
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert rendered.source == render_theorem(atom)
    assert rendered.kernel_statement == (
        "def orderedClampResult (a b c : Int) : Int :=\n"
        "  if ( 0 ≤ a ∧ a < b ) then a + 1 else b\n\n"
        "theorem ordered_clamp_correct (a b c : Int) (result : Int) "
        "(h_body : result = orderedClampResult a b c) :\n"
        "    (( ( 0 ≤ a ∧ a ≤ b ) ∧ b < c )) → (( 0 ≤ result ∧ result ≤ c ))"
    )


def test_render_theorem_with_statement_chained_comparison_binder_mapping_and_arith_middle():
    atom = _collect_single(
        _base_atom(
            "shift_window",
            requires="0 <= x + 1 < limit",
            ensures="0 <= result < limit",
            body_expr="{ x + 1 }",
            binder_mapping={"x": "x_mapped", "limit": "limit", "result": "result"},
            translator_ir={
                "sort": "contract_obligation",
                "binders": [
                    {
                        "mumei_name": "x",
                        "lean_name": "x_mapped",
                        "mumei_type": "i64",
                        "lean_type": "Int",
                        "role": "param",
                    },
                    {
                        "mumei_name": "limit",
                        "lean_name": "limit",
                        "mumei_type": "i64",
                        "lean_type": "Int",
                        "role": "param",
                    },
                    {
                        "mumei_name": "result",
                        "lean_name": "result",
                        "mumei_type": "i64",
                        "lean_type": "Int",
                        "role": "result",
                    },
                ],
            },
        )
    )
    rendered = render_theorem_with_statement(atom)
    assert rendered.kernel_statement == (
        "def shiftWindowResult (x_mapped limit : Int) : Int :=\n"
        "  x_mapped + 1\n\n"
        "theorem shift_window_correct (x_mapped limit : Int) (result : Int) "
        "(h_body : result = shiftWindowResult x_mapped limit) :\n"
        "    (( 0 ≤ x_mapped + 1 ∧ x_mapped + 1 < limit )) → "
        "(( 0 ≤ result ∧ result < limit ))"
    )


def test_bridge_exports_chained_comparison_kernel_statement(tmp_path: Path, monkeypatch):
    _mock_passing_lake_and_audit(monkeypatch)
    repo_dir = tmp_path / "repo"
    (repo_dir / "generated" / "Generated").mkdir(parents=True)

    cert_path = tmp_path / "chained.proof-cert.json"
    out_path = tmp_path / "chained.lean-cert.json"
    cert_path.write_text(json.dumps(_cert("p.mm", [_chained_bounds_atom()])))

    rc = bridge.main(
        [
            "--cert",
            str(cert_path),
            "--out-dir",
            str(tmp_path / "gen"),
            "--lean-cert-out",
            str(out_path),
            "--repo-dir",
            str(repo_dir),
            "--no-tactic-search",
        ]
    )
    assert rc == 0
    exported = json.loads(out_path.read_text())
    [atom] = exported["atoms"]
    assert atom["z3_check_result"] == "lean_verified"
    assert atom["lean_result_metadata"]["kernel_statement"] == EXPECTED_CHAINED_BOUNDS_STATEMENT
    assert atom["lean_metadata"]["kernel_statement"] == EXPECTED_CHAINED_BOUNDS_STATEMENT


@pytest.mark.lake_available
def test_chained_comparison_kernel_statement_lake_available(tmp_path: Path):
    """Live Lean kernel check that lowered chained comparisons compile and prove."""
    if os.environ.get("MUMEI_LEAN_SKIP_LIVE") == "1":
        pytest.skip("MUMEI_LEAN_SKIP_LIVE=1")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    if not Path(lake).exists():
        pytest.skip("lake toolchain not available")

    repo_root = Path(__file__).resolve().parents[1]
    atoms = collect_unknown_atoms(
        _cert(
            "chained_live.mm",
            [
                _chained_bounds_atom(),
                _base_atom(
                    "ordered_clamp",
                    requires="0 <= a <= b < c",
                    ensures="0 <= result <= c",
                    body_expr="{ if 0 <= a < b { a + 1 } else { b } }",
                    binder_mapping={"a": "a", "b": "b", "c": "c", "result": "result"},
                ),
                _base_atom(
                    "eq_chain_shift",
                    requires="a == b == c && 0 <= a + 1 < n",
                    ensures="0 <= result < n",
                    body_expr="{ c + 1 }",
                    binder_mapping={"a": "a", "b": "b", "c": "c", "n": "n", "result": "result"},
                ),
            ],
        )
    )
    captured: dict[tuple[str, str], str] = {}
    lean_source = render_module(
        "chained_live", "Generated", atoms, kernel_statements=captured
    )
    assert len(captured) == 3
    probe = tmp_path / "ChainedLive.lean"
    probe.write_text(lean_source, encoding="utf-8")

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    proc = subprocess.run(
        [lake, "env", "lean", str(probe)],
        cwd=repo_root,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}\nsource:\n{lean_source}"
    assert "sorry" not in proc.stdout.lower() and "sorry" not in proc.stderr.lower()
