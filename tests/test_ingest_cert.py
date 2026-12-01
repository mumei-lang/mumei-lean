"""Tests for ``scripts.ingest_cert``."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ingest_cert import (
    _classify_input,
    _translator_ir_payload,
    _module_to_lean_namespace,
    _translate_expr,
    collect_unknown_atoms,
    render_module,
    render_theorem,
    write_modules,
)

FIXTURES = Path(__file__).resolve().parent / "fixtures"
GUARD_TRACE_FIXTURE = FIXTURES / "guard_trace_demo.proof-cert.json"
ACCESS_CONTROL_FIXTURE = FIXTURES / "access_control_demo.proof-cert.json"
CEI_FIXTURE = FIXTURES / "cei_demo.proof-cert.json"


def _make_atom(
    name: str,
    requires: str = "",
    ensures: str = "",
    z3: str = "unknown",
    status: str = "unknown",
    body_expr: str = "",
    body_summary: str = "",
) -> dict:
    atom = {
        "name": name,
        "requires": requires,
        "ensures": ensures,
        "z3_check_result": z3,
        "status": status,
        "content_hash": "",
        "proof_hash": "",
        "dependencies": [],
        "effects": [],
    }
    if body_expr:
        atom["body_expr"] = body_expr
    if body_summary:
        atom["body_summary"] = body_summary
    return atom


def _make_certificate(file: str, atoms: list) -> dict:
    return {
        "version": "1.0",
        "timestamp": "2026-04-28T00:00:00Z",
        "mumei_version": "0.6.12",
        "z3_version": "4.12.2",
        "file": file,
        "atoms": atoms,
        "package_name": "test",
        "package_version": "0.0.0",
        "certificate_hash": "",
        "all_verified": False,
    }


def test_classify_input_recognises_certificate_and_bundle():
    cert = _make_certificate("a.mm", [_make_atom("a")])
    assert _classify_input(cert) == "certificate"

    bundle = {
        "bundle_version": "1.0",
        "modules": {"std/core": cert},
        "summary": {},
    }
    assert _classify_input(bundle) == "bundle"

    with pytest.raises(ValueError):
        _classify_input({"unrelated": True})


def test_collect_unknown_atoms_filters_by_z3_check_result():
    cert = _make_certificate(
        "math.mm",
        [
            _make_atom("a", z3="unknown"),
            _make_atom("b", z3="unsat"),
            _make_atom("c", z3="unknown"),
        ],
    )
    atoms = collect_unknown_atoms(cert)
    assert [a.name for a in atoms] == ["a", "c"]


def test_collect_unknown_atoms_includes_only_opted_in_verified_unsat_atoms():
    cert = _make_certificate(
        "math.mm",
        [
            _make_atom("unknown"),
            _make_atom("unsat_verified", z3="unsat", status="verified"),
            _make_atom("unsat_trusted", z3="unsat", status="trusted"),
        ],
    )

    assert [atom.name for atom in collect_unknown_atoms(cert)] == ["unknown"]
    assert [
        atom.name
        for atom in collect_unknown_atoms(cert, include_z3_unsat=True)
    ] == ["unknown", "unsat_verified"]


@pytest.mark.parametrize(
    "envelope",
    [
        lambda cert: {"bundle_version": "1.0", "modules": {"std/math": cert}},
        lambda cert: {"file": cert["file"], "candidates": cert["atoms"]},
    ],
)
def test_collect_unknown_atoms_dual_check_supports_bundle_envelopes(envelope):
    cert = _make_certificate(
        "math.mm",
        [_make_atom("unsat_verified", z3="unsat", status="verified")],
    )

    [atom] = collect_unknown_atoms(envelope(cert), include_z3_unsat=True)
    assert atom.name == "unsat_verified"


def test_collect_unknown_atoms_accepts_unknown_result_class_only():
    cert = _make_certificate(
        "math.mm",
        [
            {
                **_make_atom("class_unknown", z3="timeout", status="pending"),
                "z3_result_class": "unknown",
            },
            _make_atom("status_unknown", z3="timeout", status="unknown"),
            {
                **_make_atom("escalated_timeout", z3="timeout", status="pending"),
                "escalation_reason": "z3_timeout_or_resource_limit",
            },
            _make_atom("sat", z3="sat", status="failed"),
        ],
    )
    atoms = collect_unknown_atoms(cert)
    assert [a.name for a in atoms] == ["class_unknown"]


def test_collect_unknown_atoms_handles_escalation_bundle():
    bundle = {
        "version": "1.0",
        "file": "std/math.mm",
        "summary": {},
        "candidates": [
            {
                **_make_atom("nla", z3="timeout"),
                "z3_result_class": "unknown",
                "escalation_reason": "z3_timeout_or_resource_limit",
                "logic_fragment_tag": "nonlinear_arithmetic",
                "logic_fragment_tags": ["nonlinear_arithmetic"],
            }
        ],
    }
    assert _classify_input(bundle) == "escalation_bundle"
    [atom] = collect_unknown_atoms(bundle)
    assert atom.name == "nla"
    assert atom.module_key == "std/math"
    assert atom.z3_result_class == "unknown"
    assert atom.escalation_reason == "z3_timeout_or_resource_limit"
    assert atom.logic_fragment_tag == "nonlinear_arithmetic"
    assert atom.logic_fragment_tags == ["nonlinear_arithmetic"]


def test_translate_expr_forall_pattern():
    result = _translate_expr("forall(i, 0, n, arr[i] >= 0)")

    assert "∀ i : Int" in result.lean_expr
    assert "0 ≤ i" in result.lean_expr
    assert "i < n" in result.lean_expr
    assert "arr.get! i.toNat ≥ 0" in result.lean_expr
    assert "i" not in result.identifiers
    assert result.is_partial is False


def test_collect_unknown_atoms_handles_bundle():
    cert_a = _make_certificate("std/core.mm", [_make_atom("ax", z3="unknown")])
    cert_b = _make_certificate(
        "std/list.mm",
        [_make_atom("bx", z3="unsat"), _make_atom("cx", z3="unknown")],
    )
    bundle = {
        "bundle_version": "1.0",
        "modules": {"std/core": cert_a, "std/list": cert_b},
        "summary": {},
    }
    atoms = collect_unknown_atoms(bundle)
    names = sorted(a.name for a in atoms)
    assert names == ["ax", "cx"]
    keys = {a.module_key for a in atoms}
    assert keys == {"std/core", "std/list"}


def test_module_to_lean_namespace_capitalises_and_sanitises():
    assert _module_to_lean_namespace("std/core", "Generated") == "Generated.Std.Core"
    assert _module_to_lean_namespace("std/sub-mod/0name", "G") == "G.Std.Sub_mod.M0name"


def test_render_theorem_includes_atom_name_and_mumei_arith_body():
    # Generated obligations use automation directly; remaining subgoals
    # are reported as Lean build failures rather than masked by ``sorry``.
    cert = _make_certificate(
        "m.mm",
        [_make_atom("inc", requires="x > 0", ensures="result >= x")],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "theorem inc_correct" in rendered
    assert "mumei_arith" in rendered
    assert "sorry" not in rendered
    # both x and result should appear in the params declaration
    assert "x" in rendered
    assert "result" in rendered


def test_render_theorem_includes_escalation_traceability_comments():
    cert = _make_certificate(
        "m.mm",
        [
            {
                **_make_atom("nla", requires="x > 0", ensures="result >= x", z3="timeout"),
                "z3_result_class": "unknown",
                "escalation_reason": "z3_timeout_complex_fragment",
                "logic_fragment_tags": ["nonlinear_arithmetic"],
            }
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "-- mumei_escalation_reason: z3_timeout_complex_fragment" in rendered
    assert "-- mumei_logic_fragment_tags: nonlinear_arithmetic" in rendered
    assert "-- mumei_z3_result_class: unknown" in rendered


def test_render_theorem_injects_body_semantics_for_simple_body():
    cert = _make_certificate(
        "std/math/abs.mm",
        [
            _make_atom(
                "abs_auto",
                requires="true",
                ensures="result >= 0",
                body_expr="if x >= 0 then x else -x",
                body_summary="absolute value",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    assert atom.body_expr == "if x >= 0 then x else -x"
    rendered = render_theorem(atom)
    assert "def absAutoResult (x : Int) : Int :=" in rendered
    assert "if x ≥ 0 then x else - x" in rendered
    assert "(h_body : result = absAutoResult x)" in rendered
    assert "rw [h_body]" in rendered
    assert "unfold absAutoResult" in rendered
    assert "mumei_arith_deep" in rendered
    assert "sorry" not in rendered


def test_render_theorem_prefers_generated_body_semantics_for_known_abs_witness():
    cert = _make_certificate(
        "std/math/abs.mm",
        [
            _make_atom(
                "abs_saturating",
                requires="true",
                ensures="result >= 0",
                body_expr="if x >= 0 then x else -x",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "known_witness_used=true" not in rendered
    assert "def absSaturatingResult (x : Int) : Int :=" in rendered
    assert "(h_body : result = absSaturatingResult x)" in rendered
    assert "exact MumeiLean.StdMathAbs.abs_saturating_correct" not in rendered
    assert "mumei_arith_deep" in rendered
    assert "sorry" not in rendered


def test_render_theorem_keeps_known_abs_witness_without_body_semantics():
    cert = _make_certificate(
        "std/math/abs.mm",
        [
            _make_atom(
                "abs_saturating",
                requires="true",
                ensures="result >= 0",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "known_witness_used=true" in rendered
    assert "MumeiLean.StdMathAbs.absSaturatingResult" in rendered
    assert "exact MumeiLean.StdMathAbs.abs_saturating_correct" in rendered
    assert "sorry" not in rendered


def test_render_theorem_applies_translator_ir_binder_names_to_goal():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "reserved_binder",
                requires="theorem > 0",
                ensures="result >= theorem",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "(theorem_binder result : Int)" in rendered
    assert "(theorem_binder > 0)" in rendered
    assert "(result ≥ theorem_binder)" in rendered


def test_render_theorem_applies_binder_mapping_to_body_semantics():
    raw_atom = _make_atom(
        "mapped_body",
        requires="true",
        ensures="result >= x",
        body_expr="x + 1",
    )
    raw_atom["binder_mapping"] = {"x": "x_lean"}
    cert = _make_certificate("m.mm", [raw_atom])
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def mappedBodyResult (x_lean : Int) : Int :=" in rendered
    assert "x_lean + 1" in rendered
    assert "(result : Int)" in rendered
    assert "(h_body : result = mappedBodyResult x_lean)" in rendered
    assert "(result ≥ x_lean)" in rendered


def test_render_theorem_injects_list_body_semantics():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "list_body",
                requires="true",
                ensures="result[0] == x",
                body_expr="[x, y]",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def listBodyResult (x y : Int) : List Int :=" in rendered
    assert "[x, y]" in rendered
    assert "(result : List Int)" in rendered
    assert "(h_body : result = listBodyResult x y)" in rendered
    assert "body semantics unsupported" not in rendered


def test_render_theorem_applies_body_def_in_declared_binder_order():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "item_handler",
                requires="parts[0] == n && n >= 3",
                ensures="n >= 3 => result == n",
                body_expr="n",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def itemHandlerResult (n : Int) (parts : List Int) : Int :=" in rendered
    assert "(h_body : result = itemHandlerResult n parts)" in rendered
    assert "(n ≥ 3 → result = n)" in rendered
    assert "=>" not in rendered


def test_render_theorem_renames_lean_keyword_binders():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "can_move",
                requires="from >= 0 && to >= 0 && msg.from == 1",
                ensures="result == (from == 0 && to == 1)",
                body_expr="(from == 0 && to == 1)",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "msg.from" in atom.raw_requires
    assert "def canMoveResult (from_binder to_binder msg_from : Int)" in rendered
    assert "(result = ( from_binder = 0 ∧ to_binder = 1 ))" in rendered


@pytest.mark.parametrize(
    ("body_expr", "requires", "ensures", "expected_def"),
    [
        ('{ "Mumei" }', 'starts_with(result, "M")', 'starts_with(result, "M")', "def wrappedResult : String :="),
        ("{ [x, y] }", "true", "result[0] == x", "def wrappedResult (x y : Int) : List Int :="),
        ("{ true }", "true", "result", "def wrappedResult : Prop :="),
        ("{ forall(i, 0, n, i >= 0) }", "n >= 0", "result", "def wrappedResult (n : Int) : Prop :="),
    ],
)
def test_render_theorem_infers_result_type_through_block_body(
    body_expr, requires, ensures, expected_def
):
    # A single-expression block `{ e }` has the value (and type) of `e`.
    cert = _make_certificate(
        "m.mm",
        [_make_atom("wrapped", requires=requires, ensures=ensures, body_expr=body_expr)],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert expected_def in rendered, rendered
    assert ": Int :=" not in rendered.split(expected_def)[0], rendered


@pytest.mark.parametrize(
    ("body_expr", "ensures", "expected_def"),
    [
        ('{ if x == 0 { "a" } else { "b" } }', 'starts_with(result, "a")', "def condResult (x : Int) : String :="),
        ("{ if x > 0 { [x] } else { [0] } }", "result[0] >= 0", "def condResult (x : Int) : List Int :="),
        ("{ if x > 0 { true } else { false } }", "result", "def condResult (x : Int) : Prop :="),
        ("{ if x > 0 { x } else { 0 } }", "result >= 0", "def condResult (x : Int) : Int :="),
    ],
)
def test_render_theorem_types_conditional_body_from_its_branches(body_expr, ensures, expected_def):
    cert = _make_certificate(
        "m.mm",
        [_make_atom("cond", requires="true", ensures=ensures, body_expr=body_expr)],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert expected_def in rendered, rendered
    assert "body semantics unsupported" not in rendered


@pytest.mark.parametrize(
    ("result_mumei_type", "result_lean_type", "expected_type"),
    [
        ("[i64]", "List Int", "List Int"),
        ("array<i64>", "List Int", "List Int"),
        # No declared ``lean_type``: the ``mumei_type`` maps through
        # ``declared_lean_type`` — including non-``Int`` element types.
        ("[i64]", None, "List Int"),
        ("array<bool>", None, "List Bool"),
        # An unmappable element type still resolves ``List Int`` through
        # the declared-array-name partition, matching parameter typing.
        ("[foo]", None, "List Int"),
    ],
)
def test_render_theorem_loop_vc_result_uses_declared_list_type(
    result_mumei_type, result_lean_type, expected_type
):
    # Spec §4.8: a while-loop atom whose declared return type is
    # ``[i64]``/``array<i64>`` quantifies the post-conjunct ``result`` at
    # ``List Int`` (the certificate's declared binder type is
    # authoritative), so ``len(result)`` in ``ensures`` elaborates
    # instead of staying ``unknown`` on an ill-typed ``Int`` binder.
    raw = _make_atom(
        "copy_prefix",
        requires="n >= 0 && len(arr) >= n",
        ensures="len(result) >= 0",
        body_expr=(
            "{ let out = arr; let i = 0; while i < n "
            "invariant: i >= 0 && i <= n decreases: n - i "
            "{ i = i + 1 }; out }"
        ),
    )
    raw["translator_ir"] = {
        "sort": "contract_obligation",
        "theorem_goal": "",
        "binders": [
            {
                "mumei_name": "arr",
                "lean_name": "arr",
                "mumei_type": "array<i64>",
                "lean_type": "List Int",
                "role": "param",
            },
            {
                "mumei_name": "n",
                "lean_name": "n",
                "mumei_type": "i64",
                "lean_type": "Int",
                "role": "param",
            },
            {
                key: value
                for key, value in {
                    "mumei_name": "result",
                    "lean_name": "result",
                    "mumei_type": result_mumei_type,
                    "lean_type": result_lean_type,
                    "role": "result",
                }.items()
                if value is not None
            },
        ],
        "lowering_rules": ["contract_lowering", "type_system_mapping"],
    }
    [atom] = collect_unknown_atoms(_make_certificate("m.mm", [raw]))
    rendered = render_theorem(atom)
    assert f"∀ (result : {expected_type})" in rendered, rendered
    assert "result = (arr)" in rendered
    assert "result.length : Int" in rendered
    # The scalar ``Int`` binder for ``result`` is gone entirely — the
    # signature binds no ``result`` parameter either (loop-VC shape).
    assert "(result : Int)" not in rendered
    assert "h_body" not in rendered
    assert "def " not in rendered


def test_render_theorem_loop_vc_result_defaults_to_int():
    # Without a declared ``role: "result"`` binder type the post conjunct
    # keeps the scalar ``Int`` binder (the prior shape).
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "sum_loop",
                requires="n >= 0",
                ensures="result >= 0",
                body_expr=(
                    "{ let s = 0; let i = 0; while i < n "
                    "invariant: i >= 0 && i <= n && s >= 0 "
                    "decreases: n - i { s = s + i; i = i + 1 }; s }"
                ),
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "∀ (result : Int)" in rendered, rendered
    assert "result = (s)" in rendered


def test_render_theorem_does_not_type_mismatched_conditional_body():
    cert = _make_certificate(
        "m.mm",
        [_make_atom("cond", requires="true", ensures="result >= 0", body_expr='{ if x == 0 { "a" } else { 0 } }')],
    )
    [atom] = collect_unknown_atoms(cert)
    assert atom.body_translation is not None
    assert atom.body_translation.is_partial is True
    assert atom.is_partial_translation is True
    rendered = render_theorem(atom)
    assert "def condResult" not in rendered, rendered


def test_certificate_binder_for_lowered_builtin_name_is_normalised_to_int():
    # The certificate ships a stale `Nat` binder for `max`, which the
    # translator lowers as a bare helper name to an `Int` binder.
    raw = _make_atom("bare", requires="max >= 0", ensures="result >= max")
    raw["translator_ir"] = {
        "sort": "contract_obligation",
        "theorem_goal": "True",
        "binders": [
            {"mumei_name": "max", "lean_name": "max", "mumei_type": "nat", "lean_type": "Nat"},
            {"mumei_name": "result", "lean_name": "result", "mumei_type": "i64", "lean_type": "Int"},
        ],
        "lowering_rules": ["type_system_mapping"],
    }
    [atom] = collect_unknown_atoms(_make_certificate("m.mm", [raw]))
    max_binders = [b for b in atom.translator_ir["binders"] if b["mumei_name"] == "max"]
    assert len(max_binders) == 1
    assert (max_binders[0]["mumei_type"], max_binders[0]["lean_type"]) == ("i64", "Int")
    rendered = render_theorem(atom)
    assert "(max result : Int)" in rendered, rendered
    assert "Nat" not in rendered, rendered

    # A certificate binder under another lean_name is not duplicated either.
    raw["translator_ir"]["binders"][0]["lean_name"] = "max_"
    [renamed] = collect_unknown_atoms(_make_certificate("m.mm", [raw]))
    max_binders = [b for b in renamed.translator_ir["binders"] if b["mumei_name"] == "max"]
    assert len(max_binders) == 1
    assert max_binders[0]["lean_type"] == "Int"
    assert "Nat" not in render_theorem(renamed)


def test_builtin_name_binder_conflict_syncs_translator_ir():
    cert = _make_certificate(
        "m.mm",
        [_make_atom("clash", requires="max(a, b) > 0", ensures="result <= max")],
    )
    [atom] = collect_unknown_atoms(cert)
    assert atom.translator_ir["sort"] == "manual_lemma_required"
    assert "builtin_name_binder_conflict:max" in atom.translator_ir["manual_lemma_reason"]

    # A certificate that ships its own (stale, complete-looking) IR is
    # overridden for translator-detected conflicts.
    raw = _make_atom("clash", requires="max(a, b) > 0", ensures="result <= max")
    raw["translator_ir"] = {"sort": "contract_obligation", "theorem_goal": "True"}
    [with_ir] = collect_unknown_atoms(_make_certificate("m.mm", [raw]))
    assert with_ir.translator_ir["sort"] == "manual_lemma_required"
    assert "builtin_name_binder_conflict:max" in with_ir.translator_ir["manual_lemma_reason"]


def test_render_theorem_injects_string_body_semantics():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "string_body",
                requires='starts_with(result, "M")',
                ensures='starts_with(result, "M")',
                body_expr='"Mumei"',
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def stringBodyResult : String :=" in rendered
    assert '"Mumei"' in rendered
    assert "(result : String)" in rendered
    assert "(h_body : result = stringBodyResult)" in rendered
    assert "body semantics unsupported" not in rendered


def test_render_theorem_injects_quantified_body_semantics():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "quant_body",
                requires="true",
                ensures="result == true",
                body_expr="forall(i, 0, n, arr[i] >= 0)",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def quantBodyResult (n : Int) (arr : List Int) : Prop :=" in rendered
    assert "∀ i : Int" in rendered
    assert "arr.get! i.toNat ≥ 0" in rendered
    assert "(h_body : result = quantBodyResult n arr)" in rendered
    assert "body semantics unsupported" not in rendered


def test_render_theorem_falls_back_for_complex_body():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "custom",
                requires="true",
                ensures="result >= 0",
                body_expr="custom_fn(x)",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def customResult" not in rendered
    assert "body semantics unsupported" in rendered
    assert "mumei_arith" in rendered
    assert "sorry" not in rendered


def test_render_theorem_falls_back_when_body_references_result():
    cert = _make_certificate(
        "m.mm",
        [
            _make_atom(
                "self_ref",
                requires="true",
                ensures="result >= 0",
                body_expr="result + 1",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def selfRefResult" not in rendered
    assert "body semantics unsupported" in rendered
    assert "mumei_arith" in rendered
    assert "sorry" not in rendered


def test_render_theorem_does_not_add_result_param_for_substring_matches():
    # Identifier ``results`` must not trigger a spurious ``result : Int``
    # parameter in the emitted theorem signature.
    import re

    cert = _make_certificate(
        "m.mm",
        [_make_atom("count_pos", requires="results > 0", ensures="results >= 0")],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "theorem count_pos_correct" in rendered
    # ``results`` is the free identifier; ``result`` (whole word) must
    # NOT appear in the parameter list.
    assert "results" in rendered
    # Match the parameter list ``(... : Int)`` and check that ``result``
    # is not one of the bound identifiers.
    params_match = re.search(r"\(([^)]*) : Int\)", rendered)
    assert params_match is not None
    bound_idents = params_match.group(1).split()
    assert "result" not in bound_idents
    assert "results" in bound_idents

    cert2 = _make_certificate(
        "m.mm",
        [_make_atom("nr", requires="no_result > 0", ensures="no_result == 1")],
    )
    [atom2] = collect_unknown_atoms(cert2)
    rendered2 = render_theorem(atom2)
    params_match2 = re.search(r"\(([^)]*) : Int\)", rendered2)
    assert params_match2 is not None
    bound_idents2 = params_match2.group(1).split()
    assert "result" not in bound_idents2
    assert "no_result" in bound_idents2


def test_render_theorem_adds_result_param_when_token_is_operator_adjacent():
    # ``result>=x`` (no whitespace) used to slip past the ``.split()``
    # check; ensure the tokenised path still picks it up.
    cert = _make_certificate(
        "m.mm",
        [_make_atom("inc", requires="x > 0", ensures="result>=x")],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "theorem inc_correct" in rendered
    assert "result" in rendered


def test_render_module_emits_namespace_header_and_imports():
    cert = _make_certificate(
        "math.mm",
        [_make_atom("inc", requires="x > 0", ensures="result >= x")],
    )
    atoms = collect_unknown_atoms(cert)
    src = render_module("std/math", "Generated", atoms)
    assert "namespace Generated.Std.Math" in src
    assert "import MumeiLean" in src
    assert "end Generated.Std.Math" in src.strip().split("\n")[-1]


def test_guard_trace_fixture_renders_run_guard_theorems_and_imports(tmp_path: Path):
    payload = json.loads(GUARD_TRACE_FIXTURE.read_text())
    atoms = collect_unknown_atoms(payload)

    assert [atom.name for atom in atoms] == [
        "guarded_reentrancy_trace",
        "unguarded_reentrancy_trace",
    ]
    assert all(atom.is_partial_translation is False for atom in atoms)
    assert all(
        atom.translator_ir["obligation_class"]
        == "smart_contract_guard_trace_obligation"
        for atom in atoms
    )
    assert atoms[0].translator_ir["guard_trace_ops"] == [
        "lock",
        "externalCall",
        "unlock",
    ]
    assert atoms[1].translator_ir["guard_trace_expected_outcome"] == "none"

    rendered_guarded = render_theorem(atoms[0])
    rendered_unguarded = render_theorem(atoms[1])
    assert "/-- Auto-generated from mumei atom `guarded_reentrancy_trace`" in rendered_guarded
    assert "-- mumei_escalation_reason: sc" in rendered_guarded
    assert "-- mumei_logic_fragment_tags: smart_contract,guard_trace" in rendered_guarded
    assert "-- mumei_z3_result_class: unknown" in rendered_guarded
    assert "theorem guarded_reentrancy_trace_correct" in rendered_guarded
    assert "runGuard GuardState.Unlocked [GuardOp.lock, GuardOp.externalCall, GuardOp.unlock] = some GuardState.Unlocked := by" in rendered_guarded
    assert "decide" in rendered_guarded
    assert "theorem unguarded_reentrancy_trace_correct" in rendered_unguarded
    assert "runGuard GuardState.Unlocked [GuardOp.externalCall] = none := by" in rendered_unguarded

    out_dir = tmp_path / "generated"
    [written] = write_modules(atoms, out_dir, "Generated")
    src = written.read_text()
    assert "import MumeiLean.SmartContract" in src
    assert "open MumeiLean.SmartContract" in src
    assert "runGuard GuardState.Unlocked" in src
    assert "guarded_reentrancy_trace_correct" in src


def test_access_control_fixture_renders_run_access_theorems_and_imports(tmp_path: Path):
    payload = json.loads(ACCESS_CONTROL_FIXTURE.read_text())
    atoms = collect_unknown_atoms(payload)

    assert [atom.name for atom in atoms] == [
        "guarded_access_control_trace",
        "unguarded_access_control_trace",
    ]
    assert all(atom.is_partial_translation is False for atom in atoms)
    assert all(
        atom.translator_ir["obligation_class"]
        == "smart_contract_access_control_obligation"
        for atom in atoms
    )
    assert atoms[0].translator_ir["access_control_ops"] == [
        "authCheck",
        "stateWrite",
    ]
    assert atoms[1].translator_ir["access_control_expected_outcome"] == "none"

    rendered_guarded = render_theorem(atoms[0])
    rendered_unguarded = render_theorem(atoms[1])
    assert (
        "/-- Auto-generated from mumei atom `guarded_access_control_trace`"
        in rendered_guarded
    )
    assert "theorem guarded_access_control_trace_correct" in rendered_guarded
    assert (
        "runAccess AccessState.Unchecked [AccessOp.authCheck, AccessOp.stateWrite] "
        "= some AccessState.Checked := by" in rendered_guarded
    )
    assert "decide" in rendered_guarded
    assert "theorem unguarded_access_control_trace_correct" in rendered_unguarded
    assert (
        "runAccess AccessState.Unchecked [AccessOp.stateWrite] = none := by"
        in rendered_unguarded
    )

    out_dir = tmp_path / "generated"
    [written] = write_modules(atoms, out_dir, "Generated")
    src = written.read_text()
    assert "import MumeiLean.SmartContract" in src
    assert "open MumeiLean.SmartContract" in src
    assert "runAccess AccessState.Unchecked" in src
    assert "guarded_access_control_trace_correct" in src


def test_cei_fixture_renders_run_cei_theorems_and_imports(tmp_path: Path):
    payload = json.loads(CEI_FIXTURE.read_text())
    atoms = collect_unknown_atoms(payload)

    assert [atom.name for atom in atoms] == [
        "ordered_cei_trace",
        "violating_cei_trace",
    ]
    assert all(atom.is_partial_translation is False for atom in atoms)
    assert all(
        atom.translator_ir["obligation_class"] == "smart_contract_cei_obligation"
        for atom in atoms
    )
    assert atoms[0].translator_ir["cei_ops"] == ["effect", "interaction"]
    assert atoms[1].translator_ir["cei_expected_outcome"] == "none"

    rendered_ordered = render_theorem(atoms[0])
    rendered_violation = render_theorem(atoms[1])
    assert "theorem ordered_cei_trace_correct" in rendered_ordered
    assert (
        "runCei CeiState.Effects [CeiOp.effect, CeiOp.interaction] "
        "= some CeiState.Interacted := by" in rendered_ordered
    )
    assert "decide" in rendered_ordered
    assert "theorem violating_cei_trace_correct" in rendered_violation
    assert (
        "runCei CeiState.Effects [CeiOp.interaction, CeiOp.effect] = none := by"
        in rendered_violation
    )

    out_dir = tmp_path / "generated"
    [written] = write_modules(atoms, out_dir, "Generated")
    src = written.read_text()
    assert "import MumeiLean.SmartContract" in src
    assert "open MumeiLean.SmartContract" in src
    assert "runCei CeiState.Effects" in src
    assert "ordered_cei_trace_correct" in src


def test_write_modules_groups_by_module_key(tmp_path: Path):
    cert_a = _make_certificate("std/core.mm", [_make_atom("ax", z3="unknown")])
    cert_b = _make_certificate("std/list.mm", [_make_atom("bx", z3="unknown")])
    bundle = {
        "bundle_version": "1.0",
        "modules": {"std/core": cert_a, "std/list": cert_b},
        "summary": {},
    }
    atoms = collect_unknown_atoms(bundle)
    out_dir = tmp_path / "generated"
    written = write_modules(atoms, out_dir, "Generated")
    rels = sorted(p.relative_to(out_dir).as_posix() for p in written)
    assert rels == ["Generated/Std/Core.lean", "Generated/Std/List.lean"]
    for path in written:
        assert path.exists()
        assert "namespace Generated.Std." in path.read_text()


def test_render_theorem_forall_contract_uses_lean_quantifier_and_list_typing():
    # Integration check that ``forall`` / ``arr[i]`` lower into the
    # PR 4 surface end-to-end via render_theorem (not just the
    # translator in isolation).
    cert = _make_certificate(
        "math.mm",
        [
            _make_atom(
                "forall_atom",
                requires="n >= 0 && forall(i, 0, n, arr[i] >= 0)",
                ensures="forall(i, 0, n, arr[i] >= 0)",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    # Lean ``∀`` quantifier in the theorem body.
    assert "∀ i : Int" in rendered
    # ``arr`` is reported as a list, not a scalar Int.
    assert "(arr : List Int)" in rendered
    assert "(arr : Int)" not in rendered
    # ``arr.get! i.toNat`` lowering appears in the rendered body.
    # (List.get! takes ``Nat``; ``i`` is bound at ``Int`` by ``forall``.)
    assert "arr.get! i.toNat" in rendered
    # Default body now uses the mumei_arith automation.
    assert "mumei_arith" in rendered
    assert "sorry" not in rendered
    # No unproven marker — this contract is fully within the v2 surface.
    assert "TODO: unproven" not in rendered


def test_render_theorem_types_string_predicate_identifiers_as_string():
    cert = _make_certificate(
        "http.mm",
        [
            _make_atom(
                "secure_get",
                requires='starts_with(url, "https://")',
                ensures="result >= 0",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert '(mumei_starts_with url "https://")' in rendered
    assert "(url : String)" in rendered
    assert "(url : Int)" not in rendered
    assert "TODO: unproven" not in rendered


def test_render_theorem_lowers_unknown_obligation_as_manual():
    cert = _make_certificate(
        "math.mm",
        [
            _make_atom(
                "unknown_guard",
                requires="unknown_obligation(x)",
                ensures="result >= 0",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)

    assert "MumeiLean.AdvancedPatterns.mumei_unknown_obligation x" in rendered
    assert "manual_lemma_reason=unknown_obligation_requires_manual_lemma" in rendered
    assert "unknown_obligation_lowering" in str(atom.translator_ir)


def test_collect_unknown_atoms_prioritizes_sc_and_rtgs_domains():
    cert = _make_certificate(
        "settlement.mm",
        [
            _make_atom(
                "withdraw_preserves_other_balance",
                requires="balance >= amount",
                ensures="result >= 0",
            ),
            _make_atom(
                "trace_balance_conservation",
                requires="rtgs_validated(state)",
                ensures="rtgs_settled(next_state)",
            ),
        ],
    )
    atoms = collect_unknown_atoms(cert)

    assert atoms[0].unknown_obligation_domain == "smart_contract"
    assert atoms[0].escalation_reason == "sc"
    assert "smart_contract_lowering" in atoms[0].translator_ir["lowering_rules"]
    assert atoms[1].unknown_obligation_domain == "rtgs"
    assert atoms[1].escalation_reason == "rtgs"
    assert "rtgs_settlement_lowering" in atoms[1].translator_ir["lowering_rules"]


def test_main_writes_files(tmp_path: Path):
    from ingest_cert import main

    cert = _make_certificate(
        "math.mm",
        [_make_atom("inc", requires="x > 0", ensures="result >= x")],
    )
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(json.dumps(cert))
    out_dir = tmp_path / "out"
    rc = main([str(cert_path), "--out", str(out_dir), "--module-prefix", "Gen"])
    assert rc == 0
    expected = out_dir / "Gen" / "Math.lean"
    assert expected.exists()
    text = expected.read_text()
    assert "theorem inc_correct" in text


POLY_BOUND_FIXTURE = FIXTURES / "std_math_patterns_poly_bound.proof-cert.json"
EXISTS_PIVOT_FIXTURE = FIXTURES / "std_list_exists_pivot_partition.proof-cert.json"
SUM_NONNEG_FIXTURE = FIXTURES / "std_math_patterns_sum_nonneg.proof-cert.json"
FF_COMMUTATIVITY_FIXTURE = (
    FIXTURES / "std_algebra_finite_field_ff_mul_commutative.proof-cert.json"
)
FF_ASSOCIATIVITY_FIXTURE = (
    FIXTURES / "std_algebra_finite_field_ff_mul_associative.proof-cert.json"
)


def test_render_theorem_nonlinear_monic_uses_body_semantics():
    """PR3 path 6: single non-conjunction nonlinear predicate lowered through
    the generic body-semantics path and discharged by ``mumei_arith_deep``."""
    payload = json.loads(POLY_BOUND_FIXTURE.read_text())
    [atom] = collect_unknown_atoms(payload)
    assert atom.is_partial_translation is False
    rendered = render_theorem(atom)
    assert "def polyBoundMonotoneResult (x : Int) : Int :=" in rendered
    assert "x * x + 2 * x + 1" in rendered
    assert "theorem poly_bound_monotone_correct" in rendered
    assert "(result ≥ 0)" in rendered
    assert "mumei_arith_deep" in rendered
    assert "sorry" not in rendered


def test_render_theorem_forall_exists_swap_uses_backing_lemma():
    """PR3 path 7: ∀∃ alternation delegated to forall_exists_swap_of_finite."""
    payload = json.loads(EXISTS_PIVOT_FIXTURE.read_text())
    [atom] = collect_unknown_atoms(payload)
    assert atom.is_partial_translation is False
    assert atom.translator_ir["bridge_pattern"] == "forall_exists_swap"
    rendered = render_theorem(atom)
    assert "theorem exists_pivot_partition_correct" in rendered
    assert "∃ f : Int → Int, ∀ i : Int" in rendered
    assert (
        "MumeiLean.Quantifiers.forall_exists_swap_of_finite" in rendered
    )
    assert "sorry" not in rendered


def test_render_theorem_int_nonnegative_induction_uses_backing_lemma():
    """PR3 path 8: natural-number induction delegated to
    int_nonnegative_induction_pattern."""
    payload = json.loads(SUM_NONNEG_FIXTURE.read_text())
    [atom] = collect_unknown_atoms(payload)
    assert atom.is_partial_translation is False
    assert atom.translator_ir["bridge_pattern"] == "int_nonnegative_induction"
    rendered = render_theorem(atom)
    assert "theorem sum_nonneg_inductive_correct" in rendered
    assert (
        "MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern" in rendered
    )
    # Goal is the universally quantified statement matching the atom's
    # `forall(k, 0, n, k * (k + 1) >= 0)` ensures, not a single instance at `n`.
    assert "∀ k : Int, 0 ≤ k → 0 ≤ k * (k + 1)" in rendered
    assert "nlinarith" in rendered
    assert "sorry" not in rendered


def test_render_theorem_finite_field_commutativity_uses_bridge_lemma():
    """Live path 10: swapped finite-field operands are discharged by the
    ``ff_mul_comm_eq`` bridge lemma instead of a manual proof."""
    payload = json.loads(FF_COMMUTATIVITY_FIXTURE.read_text())
    [atom] = collect_unknown_atoms(payload)
    assert atom.is_partial_translation is False
    rendered = render_theorem(atom)
    assert "def ffMulCommutativeResult" in rendered
    assert "MumeiLean.Algebra.mumei_ff_mul a b p" in rendered
    assert "theorem ff_mul_commutative_correct" in rendered
    assert "exact MumeiLean.Algebra.ff_mul_comm_eq a b p" in rendered
    assert "mumei_escalation_reason: z3_unknown" in rendered
    assert "mumei_logic_fragment_tags: finite_field,nonlinear_arithmetic" in rendered
    assert "sorry" not in rendered


def test_render_theorem_finite_field_addition_commutativity_uses_bridge_lemma():
    """The same lowering covers ``ff_add`` with swapped operands."""
    payload = json.loads(FF_COMMUTATIVITY_FIXTURE.read_text())
    payload["atoms"][0]["body_expr"] = "{ ff_add(a, b, p) }"
    payload["atoms"][0]["body_summary"] = "{ ff_add(a, b, p) }"
    payload["atoms"][0]["ensures"] = "ff_eq(result, ff_add(b, a, p), p)"
    payload["atoms"][0]["translator_ir"]["theorem_goal"] = (
        "(p > 0) -> (ff_eq(result, ff_add(b, a, p), p))"
    )
    [atom] = collect_unknown_atoms(payload)
    rendered = render_theorem(atom)
    assert "exact MumeiLean.Algebra.ff_add_comm_eq a b p" in rendered
    assert "sorry" not in rendered


def test_render_theorem_finite_field_associativity_uses_bridge_lemma():
    """Live path 11: a re-associated finite-field product is discharged by the
    ``ff_mul_assoc_mod`` bridge lemma plus ``ff_eq`` reflexivity."""
    payload = json.loads(FF_ASSOCIATIVITY_FIXTURE.read_text())
    [atom] = collect_unknown_atoms(payload)
    assert atom.is_partial_translation is False
    assert atom.translator_ir["bridge_pattern"] == "finite_field_associativity"
    rendered = render_theorem(atom)
    assert "def ffMulAssociativeResult" in rendered
    assert "theorem ff_mul_associative_correct" in rendered
    assert "rw [MumeiLean.Algebra.ff_mul_assoc_mod]" in rendered
    assert "exact MumeiLean.Algebra.ff_eq_refl _ p" in rendered
    assert "mumei_arith" not in rendered
    assert "sorry" not in rendered


def test_render_theorem_finite_field_addition_associativity_uses_bridge_lemma():
    """The same lowering covers re-associated ``ff_add`` operands."""
    payload = json.loads(FF_ASSOCIATIVITY_FIXTURE.read_text())
    atom_payload = payload["atoms"][0]
    atom_payload["body_expr"] = "{ ff_add(ff_add(a, b, p), c, p) }"
    atom_payload["body_summary"] = atom_payload["body_expr"]
    atom_payload["ensures"] = "ff_eq(result, ff_add(a, ff_add(b, c, p), p), p)"
    atom_payload["translator_ir"]["theorem_goal"] = (
        "(p > 0) -> (ff_eq(result, ff_add(a, ff_add(b, c, p), p), p))"
    )
    [atom] = collect_unknown_atoms(payload)
    rendered = render_theorem(atom)
    assert "rw [MumeiLean.Algebra.ff_add_assoc_mod]" in rendered
    assert "sorry" not in rendered


def test_finite_field_associativity_requires_matching_operand_order():
    """Negative control: an ``ensures`` that is not the re-associated body must
    fall back to the generic body-semantics tactic instead of the assoc lemma."""
    payload = json.loads(FF_ASSOCIATIVITY_FIXTURE.read_text())
    atom_payload = payload["atoms"][0]
    atom_payload["ensures"] = "ff_eq(result, ff_mul(b, ff_mul(a, c, p), p), p)"
    atom_payload["translator_ir"]["theorem_goal"] = (
        "(p > 0) -> (ff_eq(result, ff_mul(b, ff_mul(a, c, p), p), p))"
    )
    [atom] = collect_unknown_atoms(payload)
    rendered = render_theorem(atom)
    assert "ff_mul_assoc_mod" not in rendered
    assert "mumei_arith_deep" in rendered


def test_module_prefix_rejects_path_traversal(tmp_path: Path):
    """``--module-prefix`` becomes a directory path; reject escapes."""
    cert = _make_certificate("std/list.mm", [_make_atom("a")])
    atoms = collect_unknown_atoms(cert)
    with pytest.raises(ValueError):
        write_modules(atoms, tmp_path, "..")
    with pytest.raises(ValueError):
        write_modules(atoms, tmp_path, "Generated/../../evil")
    with pytest.raises(ValueError):
        _module_to_lean_namespace("std/list", "a/b")
    [target] = write_modules(atoms, tmp_path, "Generated")
    assert target.is_relative_to(tmp_path)


def test_binder_type_injection_is_dropped():
    """A malicious ``lean_type`` in certificate binders must not reach the
    emitted theorem declaration."""
    cert = _make_certificate(
        "std/list.mm",
        [
            {
                **_make_atom("a", requires="x > 0", ensures="result >= x"),
                "translator_ir": {
                    "binders": [
                        {
                            "mumei_name": "x",
                            "lean_name": "x",
                            "lean_type": "Int",
                        },
                        {
                            "mumei_name": "evil",
                            "lean_name": "evil",
                            "lean_type": "Nat) : False := by exact (by contradiction) -- (",
                        },
                    ]
                },
            }
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "by contradiction" not in rendered
    assert "evil" not in rendered
    assert "x result : Int" in rendered


def test_binder_name_injection_is_dropped():
    cert = _make_certificate(
        "std/list.mm",
        [
            {
                **_make_atom("a", requires="x > 0", ensures="result >= x"),
                "translator_ir": {
                    "binders": [
                        {
                            "mumei_name": "x",
                            "lean_name": "x",
                            "lean_type": "Int",
                        },
                        {
                            "mumei_name": "evil",
                            "lean_name": "evil : False\ntheorem forged (",
                            "lean_type": "Int",
                        },
                    ]
                },
            }
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "forged" not in rendered


def test_comment_interpolation_cannot_break_out():
    """Certificate text rendered into comments must not close them or
    inject newlines that begin code lines."""
    cert = _make_certificate(
        "std/list.mm",
        [
            _make_atom(
                "a",
                requires='ok\n-/\ntheorem forged : False := by',
                ensures="result >= 0",
            )
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "\ntheorem forged" not in rendered
    assert rendered.count("-/") == rendered.count("/-")  # balanced markers


def test_guard_trace_ops_require_ctor_identifiers(tmp_path: Path):
    """Ops entries that are not Lean constructor identifiers are rejected
    instead of being interpolated into ``GuardOp.*`` terms."""
    cert = _make_certificate(
        "std/list.mm",
        [
            {
                **_make_atom("g"),
                "translator_ir": {
                    "obligation_class": "smart_contract_guard_trace_obligation",
                    "guard_trace": {
                        "ops": ["lock", "unlock ) , forged : False := by sorry -- ("],
                        "expected_outcome": "unlocked",
                    },
                },
            }
        ],
    )
    [atom] = collect_unknown_atoms(cert)
    with pytest.raises(ValueError):
        render_theorem(atom)
    rendered = render_module("std/list", "Generated", [atom])
    assert "omitted atom" in rendered
    assert "GuardOp." not in rendered


def _bool_binder_atom(name: str, ensures: str, body: str, params: list, result: str) -> dict:
    atom = _make_atom(name, requires="true", ensures=ensures, body_expr=body)
    atom["translator_ir"] = {
        "sort": "contract_obligation",
        "binders": [
            {"mumei_name": p, "lean_name": p, "mumei_type": t, "lean_type": "Bool" if t == "bool" else "Int", "role": "param"}
            for p, t in params
        ]
        + [{"mumei_name": "result", "lean_name": "result", "mumei_type": result,
            "lean_type": "Bool" if result == "bool" else "Int", "role": "result"}],
    }
    return atom


def test_render_theorem_declares_bool_binders_as_prop():
    cert = _make_certificate(
        "m.mm",
        [_bool_binder_atom("item_handler", "has_sku == false => result == 0",
                           "if has_sku { sku } else { 0 }", [("sku", "i64"), ("has_sku", "bool")], "i64")],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert (
        "open Classical in\nnoncomputable def itemHandlerResult (sku : Int) (has_sku : Prop) : Int :="
        in rendered
    )
    assert "(has_sku : Prop) (result : Int)" in rendered
    assert rendered.rstrip().endswith("all_goals simp_all")


def test_render_theorem_types_a_bool_result_as_prop():
    cert = _make_certificate(
        "m.mm",
        [_bool_binder_atom("is_over", "result == (a >= b)", "a >= b", [("a", "i64"), ("b", "i64")], "bool")],
    )
    [atom] = collect_unknown_atoms(cert)
    rendered = render_theorem(atom)
    assert "def isOverResult (a b : Int) : Prop :=" in rendered
    assert "(result : Prop)" in rendered
    assert "noncomputable" not in rendered and "simp_all" not in rendered


def test_dual_check_candidate_accepts_escalation_bundle_status():
    from ingest_cert import is_dual_check_candidate

    cert_style = {"z3_check_result": "unsat", "status": "verified"}
    bundle_style = {"z3_check_result": "unsat", "status": "escalation_candidate"}
    unknown = {"z3_check_result": "unknown", "status": "escalation_candidate"}
    assert is_dual_check_candidate(cert_style)
    assert is_dual_check_candidate(bundle_style)
    assert not is_dual_check_candidate(unknown)
