"""Unit tests for ``scripts.expr_translator``."""
from __future__ import annotations

import pytest

import expr_translator
from expr_translator import (
    OBLIGATION_CLASS_ARITHMETIC,
    OBLIGATION_CLASS_CRYPTO,
    OBLIGATION_CLASS_FINITE_FIELD,
    OBLIGATION_CLASS_GROUP_THEORY,
    OBLIGATION_CLASS_QUANTIFIER,
    OBLIGATION_CLASS_RTGS,
    OBLIGATION_CLASS_SMART_CONTRACT,
    OBLIGATION_CLASS_SMART_CONTRACT_CEI,
    OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE,
    OBLIGATION_CLASS_UNKNOWN,
    TranslatorIR,
    TranslatorIRBinder,
    cei_expected_to_lean,
    classify_obligation,
    contains_identifier,
    guard_trace_expected_to_lean,
    obligation_bridge_lemmas,
    normalize_cei_translator_ir,
    normalize_guard_trace_translator_ir,
    render_cei_theorem,
    render_guard_trace_theorem,
    translate_body,
    translate_contract,
    translate_finite_field,
    translate_group_theory,
    translate_quantifier,
    validate_translator_ir_compliance,
)


def test_trivial_contract_is_true():
    result = translate_contract("")
    assert result.lean_expr == "True"
    assert result.is_trivial is True
    assert result.is_partial is False
    assert result.identifiers == []

    result_true = translate_contract("true")
    assert result_true.lean_expr == "True"
    assert result_true.is_trivial is True


def test_simple_arithmetic_comparison():
    result = translate_contract("x > 0")
    assert result.lean_expr == "x > 0"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_logical_and_and_or_translate_to_unicode():
    result = translate_contract("x > 0 && y < 10")
    assert "∧" in result.lean_expr
    assert result.identifiers == ["x", "y"]

    result_or = translate_contract("x == 0 || y != 0")
    assert "∨" in result_or.lean_expr
    assert "=" in result_or.lean_expr
    assert "≠" in result_or.lean_expr


def test_result_is_reserved_and_not_listed_as_free_identifier():
    result = translate_contract("result >= x")
    assert "result" not in result.identifiers
    assert "x" in result.identifiers


def test_unknown_token_marks_partial():
    # ``@`` is outside the v1 surface and triggers an UNK token.
    result = translate_contract("x @ 0")
    assert result.is_partial is True


def test_array_access():
    # PR 4: arr[i] becomes ``arr.get! i.toNat`` (List.get! takes Nat;
    # ``i`` is bound as Int by the surrounding contract).
    result = translate_contract("arr[i] >= 0")
    assert "arr.get! i.toNat ≥ 0" in result.lean_expr, result.lean_expr
    # Both `arr` and `i` are free identifiers at this level.
    assert "arr" in result.identifiers
    assert "i" in result.identifiers
    # ``arr`` appears in array-access position, so it must be reported
    # separately so the renderer can type it ``List Int``.
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False


def test_result_array_access_marks_partial():
    # ``result`` is reserved (bound separately as the return value) and
    # cannot be re-typed as ``List Int``. If it appears in ``arr[i]``
    # position, we must flag the contract as partial rather than emit
    # ``result.get! i`` with a scalar ``result : Int`` binding.
    result = translate_contract("forall(i, 0, n, result[i] >= 0)")
    assert result.is_partial is True
    assert "result" not in result.array_identifiers


def test_forall_bound_name_reused_as_free_marks_partial():
    # Sharing a name between a forall binder and a free occurrence
    # outside the forall scope is ambiguous — flag as partial rather
    # than silently drop the free use (which would produce Lean that
    # references an undeclared identifier).
    result = translate_contract("i > 0 && forall(i, 0, n, arr[i] >= 0)")
    assert result.is_partial is True


def test_bare_comma_outside_forall_marks_partial():
    # The tokenizer accepts ``,`` for forall's sake, but a stray comma
    # outside any ``forall(..)`` / ``arr[..]`` is still outside the v1
    # surface and must be flagged so the generated theorem carries the
    # ``-- TODO: unproven`` marker.
    result = translate_contract("f(a, b)")
    assert result.is_partial is True


def test_array_access_with_arithmetic_index():
    # arr[i + 1] must produce ``arr.get! (i + 1).toNat`` — NOT
    # ``arr.get! i + 1``. ``List.get!`` takes ``Nat``, so the
    # compound expression needs both the outer parens (to bind the
    # whole sum) and a ``.toNat`` conversion at the end.
    result = translate_contract("arr[i + 1] > 0")
    assert "arr.get! (i + 1).toNat" in result.lean_expr, result.lean_expr
    # Defensive: the un-parenthesised / un-coerced forms are known
    # footguns and must not slip through.
    assert "arr.get! i + 1" not in result.lean_expr, result.lean_expr
    assert "arr.get! (i + 1) " not in result.lean_expr, result.lean_expr
    assert result.is_partial is False


def test_forall_basic():
    # PR 4: forall(i, 0, n, arr[i] >= 0) →
    #   (∀ i : Int, 0 ≤ i → i < n → arr.get! i.toNat ≥ 0)
    result = translate_contract("forall(i, 0, n, arr[i] >= 0)")
    assert "∀ i : Int" in result.lean_expr
    assert "0 ≤ i" in result.lean_expr
    assert "i < n" in result.lean_expr
    assert "arr.get! i.toNat ≥ 0" in result.lean_expr, result.lean_expr
    # The bound variable `i` must NOT appear as a free identifier.
    assert "i" not in result.identifiers
    # The non-bound names should still be free.
    assert "arr" in result.identifiers
    assert "n" in result.identifiers
    assert result.is_partial is False


def test_forall_with_logical_connective():
    # forall composed under && should still translate cleanly.
    result = translate_contract("n >= 0 && forall(i, 0, n, arr[i] >= 0)")
    assert "∧" in result.lean_expr
    assert "∀ i : Int" in result.lean_expr
    assert "n" in result.identifiers
    assert "arr" in result.identifiers
    assert "i" not in result.identifiers
    assert result.is_partial is False


def test_forall_arity_mismatch_marks_partial():
    # `forall` with the wrong number of args is partial, not a crash.
    result = translate_contract("forall(i, n)")
    assert result.is_partial is True


def test_unbounded_forall_colon_form():
    result = translate_contract("forall x: x >= 0")
    assert result.lean_expr == "(∀ x : Int, x ≥ 0)"
    assert result.identifiers == []
    assert result.is_partial is False


def test_unbounded_exists_colon_form():
    result = translate_contract("exists x: x == 0")
    assert result.lean_expr == "(∃ x : Int, x = 0)"
    assert result.identifiers == []
    assert result.is_partial is False


def test_quantifier_accepts_explicit_string_type():
    result = translate_contract('forall name : String: starts_with(name, "A")')
    assert result.lean_expr == '(∀ name : String, (mumei_starts_with name "A"))'
    assert result.identifiers == []
    assert result.string_identifiers == []
    assert result.is_partial is False


def test_nested_unbounded_quantifiers():
    result = translate_contract("forall i: forall j: i < j")
    assert result.lean_expr == "(∀ i : Int, (∀ j : Int, i < j))"
    assert result.identifiers == []
    assert result.is_partial is False


def test_nested_unbounded_quantifiers_comma_form():
    result = translate_contract("forall x, exists y, P(x, y)")
    assert result.lean_expr == "(∀ x : Int, (∃ y : Int, (P x y)))"
    assert result.identifiers == ["P"]
    assert result.predicate_identifiers == ["P"]
    assert result.predicate_arities == {"P": 2}
    assert result.is_partial is False


def test_nested_unbounded_quantifiers_typed_comma_form():
    result = translate_contract("forall x : T, forall y : T, P(x, y)")
    assert result.lean_expr == "(∀ x : Int, (∀ y : Int, (P x y)))"
    assert result.identifiers == ["P"]
    assert result.is_partial is False


def test_translate_quantifier_public_entrypoint_handles_nested_exists():
    result = translate_quantifier("forall i: exists(j, 0, n, j >= i)")
    assert result.lean_expr == "(∀ i : Int, (∃ j : Int, 0 ≤ j ∧ j < n ∧ j ≥ i))"
    assert result.identifiers == ["n"]
    assert result.is_partial is False


def test_unbounded_quantifier_with_logical_connective():
    result = translate_contract("forall x: x >= 0 && x < n")
    assert result.lean_expr == "(∀ x : Int, x ≥ 0 ∧ x < n)"
    assert result.identifiers == ["n"]
    assert result.is_partial is False


def test_stray_colon_marks_partial():
    result = translate_contract("x : 5")
    assert result.is_partial is True


def test_unbounded_quantifier_requires_immediate_colon():
    result = translate_contract("forall x exists y: y > x")
    assert result.is_partial is True
    assert result.lean_expr != "(∀ x : Int, y > x)"

    malformed = translate_contract("forall x + y: y > 0")
    assert malformed.is_partial is True
    assert "y" in malformed.identifiers


def test_exists_call_form():
    result = translate_contract("exists(x, x == 0)")
    assert result.lean_expr == "(∃ x : Int, x = 0)"
    assert result.identifiers == []
    assert result.is_partial is False


def test_exists_call_form_with_type_annotation():
    result = translate_contract('exists(name: String, starts_with(name, "M"))')
    assert result.lean_expr == '(∃ name : String, (mumei_starts_with name "M"))'
    assert result.identifiers == []
    assert result.string_identifiers == []
    assert result.is_partial is False


def test_bounded_forall_in_range_form():
    result = translate_contract("forall(x in 0..n, P(x))")
    assert result.lean_expr == "(∀ x : Int, 0 ≤ x → x < n → (P x))"
    assert result.identifiers == ["n", "P"]
    assert result.predicate_identifiers == ["P"]
    assert result.predicate_arities == {"P": 1}
    assert result.is_partial is False


def test_geq_and_leq_become_unicode():
    result_geq = translate_contract("x >= 0")
    assert "≥" in result_geq.lean_expr
    result_leq = translate_contract("x <= 10")
    assert "≤" in result_leq.lean_expr


def test_negation_is_translated():
    result = translate_contract("!flag")
    assert result.lean_expr.startswith("¬")
    assert result.identifiers == ["flag"]


def test_len_translation():
    # v3: len(arr) >= n → (mumei_len arr) ≥ n. ``len`` is not bound as a
    # free identifier, and ``arr`` remains scalar so mumei certificates can
    # pass an explicit length parameter.
    result = translate_contract("len(arr) >= n")
    assert "(mumei_len arr)" in result.lean_expr, result.lean_expr
    assert "len" not in result.identifiers
    assert "arr" in result.identifiers
    assert "n" in result.identifiers
    assert result.array_identifiers == []
    assert result.is_partial is False


def test_len_function_call():
    result = translate_contract("len(arr) >= n")
    assert "(mumei_len arr)" in result.lean_expr or "mumei_len" in result.lean_expr
    assert result.is_partial is False


def test_abs_function_call():
    result = translate_contract("abs(x) >= 0")
    assert "mumei_abs" in result.lean_expr
    assert result.is_partial is False


def test_min_max_function_call():
    result = translate_contract("min(a, b) <= a")
    assert "(min a b)" in result.lean_expr
    assert result.is_partial is False

    result_max = translate_contract("max(a, b) >= a")
    assert "(max a b)" in result_max.lean_expr
    assert result_max.is_partial is False


def test_old_function_call_lowers_to_old_identifier():
    result = translate_contract("old(balance) >= balance")
    assert "old_balance ≥ balance" in result.lean_expr, result.lean_expr
    assert "old_balance" in result.identifiers
    assert "balance" in result.identifiers
    assert result.is_partial is False


def test_old_does_not_trigger_scalar_type_conflicts():
    result = translate_contract("old(arr) >= 0 && arr[0] >= 0")
    assert "old_arr ≥ 0" in result.lean_expr, result.lean_expr
    assert "arr.get! 0" in result.lean_expr
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False

    string_result = translate_contract('old(name) >= 0 && starts_with(name, "Mr")')
    assert "old_name ≥ 0" in string_result.lean_expr, string_result.lean_expr
    assert '(mumei_starts_with name "Mr")' in string_result.lean_expr
    assert string_result.string_identifiers == ["name"]
    assert string_result.is_partial is False


def test_starts_with_function_call():
    result = translate_contract('starts_with(url, "https://")')
    assert result.lean_expr == '(mumei_starts_with url "https://")'
    assert result.identifiers == ["url"]
    assert result.string_identifiers == ["url"]
    assert result.is_partial is False


def test_ends_with_function_call():
    result = translate_contract('ends_with(path, ".json")')
    assert result.lean_expr == '(mumei_ends_with path ".json")'
    assert result.identifiers == ["path"]
    assert result.string_identifiers == ["path"]
    assert result.is_partial is False


def test_contains_function_call():
    result = translate_contract('contains(s, "hello")')
    assert result.lean_expr == '(mumei_contains s "hello")'
    assert result.identifiers == ["s"]
    assert result.string_identifiers == ["s"]
    assert result.is_partial is False


def test_not_contains_function_call():
    result = translate_contract('not_contains(path, "..")')
    assert result.lean_expr == '(mumei_not_contains path "..")'
    assert result.is_partial is False


def test_not_contains_string_identifiers():
    result = translate_contract('not_contains(path, "..")')
    assert "path" in result.string_identifiers


def test_sum_function_call():
    result = translate_contract("sum(arr, n)")
    assert result.lean_expr == "(mumei_sum arr n)"
    assert result.identifiers == ["arr", "n"]
    # ``arr`` is the ``List Int`` first argument of ``mumei_sum`` and
    # must be reported as an array identifier so the renderer types it
    # as ``List Int`` rather than the scalar-``Int`` default.
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False


def test_count_function_call():
    result = translate_contract("count(arr, 0)")
    assert result.lean_expr == "(mumei_count arr 0)"
    assert result.identifiers == ["arr"]
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False


def test_crypto_function_calls():
    result = translate_contract("mod(pow(signature, public_key), n) == message")
    assert (
        "(MumeiLean.CryptoHelpers.mumei_mod "
        "(MumeiLean.CryptoHelpers.mumei_pow signature public_key) n)"
        in result.lean_expr
    )
    assert "message" in result.identifiers
    assert result.is_partial is False

    phi_result = translate_contract("phi(n) > 0")
    assert phi_result.lean_expr == "(MumeiLean.CryptoHelpers.mumei_phi n) > 0"
    assert phi_result.identifiers == ["n"]
    assert phi_result.is_partial is False


def test_algebra_function_calls_lower_to_mumei_lean_algebra():
    result = translate_contract("ff_add(x, y, p) == z && group_identity() == e")
    assert "((x + y) % p) = z" in result.lean_expr
    assert "(MumeiLean.Algebra.mumei_group_identity) = e" in result.lean_expr
    assert result.identifiers == ["x", "y", "p", "z", "e"]
    assert result.is_partial is False

    prime_result = translate_contract("is_prime(p) && mod_eq(x, y, p)")
    assert "(MumeiLean.Algebra.mumei_is_prime p)" in prime_result.lean_expr
    assert "(MumeiLean.Algebra.mumei_mod_eq x y p)" in prime_result.lean_expr
    assert prime_result.is_partial is False


def test_finite_field_and_group_public_lowering_helpers():
    assert translate_finite_field("ff_in_field", ["x", "p"]) == "(0 ≤ x ∧ x < p)"
    assert translate_finite_field("ff_add", ["a", "b", "p"]) == "((a + b) % p)"
    assert translate_finite_field("ff_mul", ["a", "b", "p"]) == (
        "(MumeiLean.Algebra.mumei_ff_mul a b p)"
    )
    assert translate_group_theory("group_inv", ["g"]) == (
        "(MumeiLean.Algebra.mumei_group_inv g)"
    )
    assert translate_finite_field("ff_mul", ["a", "b"]) is None
    assert translate_group_theory("ff_mul", ["a", "b", "p"]) is None


def test_crypto_primitive_calls_lower_to_mumei_lean_crypto():
    result = translate_contract(
        "decrypt(encrypt(message, key, nonce), key, nonce) == message && "
        "signature_verify(signature, message, public_key, n)"
    )
    assert "(MumeiLean.Crypto.encrypt message key nonce)" in result.lean_expr
    assert (
        "(MumeiLean.Crypto.decrypt "
        "(MumeiLean.Crypto.encrypt message key nonce) key nonce)"
        in result.lean_expr
    )
    assert "(MumeiLean.Crypto.signature_verify signature message public_key n)" in result.lean_expr
    assert result.identifiers == ["message", "key", "nonce", "signature", "public_key", "n"]
    assert result.is_partial is False
    assert result.translator_ir is not None
    assert "crypto_primitive_lowering" in result.translator_ir.lowering_rules
    assert "mumei_crypto_primitive_bridge" in result.translator_ir.requires_bridge_lemmas


def test_higher_order_predicate_call_types_predicate_binder():
    result = translate_contract("forall(x, 0, n, holds(P, x))")
    assert result.lean_expr == "(∀ x : Int, 0 ≤ x → x < n → (P x))"
    assert result.identifiers == ["n", "P"]
    assert result.predicate_identifiers == ["P"]
    assert result.is_partial is False
    assert result.translator_ir is not None
    binder_payload = result.translator_ir.to_dict()["binders"]
    assert {
        "mumei_name": "P",
        "lean_name": "P",
        "mumei_type": "predicate<i64>",
        "lean_type": "Int → Prop",
        "role": "free",
    } in binder_payload
    assert "higher_order_predicate_lowering" in result.translator_ir.lowering_rules


def test_sc_and_rtgs_calls_record_domain_lowering():
    sc = translate_contract("sc_withdraw_allowed(balance, amount)")
    assert (
        sc.lean_expr
        == "(MumeiLean.AdvancedPatterns.sc_withdraw_allowed balance amount)"
    )
    assert sc.is_partial is False
    assert sc.translator_ir is not None
    assert "smart_contract_lowering" in sc.translator_ir.lowering_rules
    assert "mumei_smart_contract_bridge" in sc.translator_ir.requires_bridge_lemmas

    rtgs = translate_contract(
        "rtgs_balance_conserved(before, debit, credit, after)"
    )
    assert (
        rtgs.lean_expr
        == "(MumeiLean.AdvancedPatterns.rtgs_balance_conserved "
        "before debit credit after)"
    )
    assert rtgs.is_partial is False
    assert rtgs.translator_ir is not None
    assert "rtgs_settlement_lowering" in rtgs.translator_ir.lowering_rules
    assert "mumei_rtgs_settlement_bridge" in rtgs.translator_ir.requires_bridge_lemmas


def test_guard_trace_lowering_normalizes_expected_outcome_and_classification():
    translator_ir = normalize_guard_trace_translator_ir(
        {
            "sort": "contract_obligation",
            "binders": [],
            "theorem_goal": "",
            "provenance_span": {"file": "", "line": 0, "col": 0, "len": 0},
            "lowering_rules": [],
            "guard_trace": {
                "ops": ["lock", "externalCall", "unlock"],
                "expected_outcome": "safe",
            },
        }
    )

    assert translator_ir["obligation_class"] == (
        OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE
    )
    assert (
        translator_ir["theorem_goal"]
        == "runGuard GuardState.Unlocked [GuardOp.lock, GuardOp.externalCall, "
        "GuardOp.unlock] = some GuardState.Unlocked"
    )
    assert "smart_contract_guard_trace_lowering" in translator_ir["lowering_rules"]
    assert (
        "MumeiLean.SmartContract.no_external_call_without_lock"
        in translator_ir["requires_bridge_lemmas"]
    )
    assert classify_obligation([], translator_ir["lowering_rules"]) == (
        OBLIGATION_CLASS_SMART_CONTRACT_GUARD_TRACE
    )
    assert guard_trace_expected_to_lean(True) == "some GuardState.Unlocked"
    assert guard_trace_expected_to_lean("unsafe") == "none"
    rendered = render_guard_trace_theorem(
        "guarded_reentrancy_trace",
        translator_ir["guard_trace"],
    )
    assert "theorem guarded_reentrancy_trace_correct" in rendered
    assert "runGuard GuardState.Unlocked" in rendered
    assert "by" in rendered
    assert "decide" in rendered


def test_translator_ir_serializes_guard_trace_metadata():
    ir = TranslatorIR(
        sort="contract_obligation",
        binders=[TranslatorIRBinder("lock", "lock", "i64", "Int")],
        theorem_goal="runGuard GuardState.Unlocked [GuardOp.lock] = none",
        guard_trace_ops=["lock"],
        guard_trace_expected_outcome="none",
    )

    payload = ir.to_dict()

    assert payload["guard_trace_ops"] == ["lock"]
    assert payload["guard_trace_expected_outcome"] == "none"


def test_normalize_guard_trace_translator_ir_without_expected_outcome_is_unchanged():
    translator_ir = {
        "sort": "contract_obligation",
        "guard_trace": {"ops": ["lock", "externalCall", "unlock"]},
        "lowering_rules": ["smart_contract_guard_trace_lowering"],
    }

    normalized = normalize_guard_trace_translator_ir(translator_ir)

    assert normalized is translator_ir
    assert "obligation_class" not in normalized
    assert "theorem_goal" not in normalized
    assert "guard_trace_expected_outcome" not in normalized


def test_cei_lowering_normalizes_expected_outcome_and_classification():
    translator_ir = normalize_cei_translator_ir(
        {
            "sort": "contract_obligation",
            "binders": [],
            "theorem_goal": "",
            "provenance_span": {"file": "", "line": 0, "col": 0, "len": 0},
            "lowering_rules": [],
            "cei": {
                "ops": ["effect", "interaction"],
                "expected_outcome": "interacted",
            },
        }
    )

    assert translator_ir["obligation_class"] == OBLIGATION_CLASS_SMART_CONTRACT_CEI
    assert (
        translator_ir["theorem_goal"]
        == "runCei CeiState.Effects [CeiOp.effect, CeiOp.interaction] "
        "= some CeiState.Interacted"
    )
    assert "smart_contract_cei_lowering" in translator_ir["lowering_rules"]
    assert (
        "MumeiLean.SmartContract.effect_after_interaction_is_none"
        in translator_ir["requires_bridge_lemmas"]
    )
    assert classify_obligation([], translator_ir["lowering_rules"]) == (
        OBLIGATION_CLASS_SMART_CONTRACT_CEI
    )
    assert cei_expected_to_lean("interacted") == "some CeiState.Interacted"
    assert cei_expected_to_lean("violation") == "none"
    rendered = render_cei_theorem(
        "ordered_cei_trace",
        translator_ir["cei"],
    )
    assert "theorem ordered_cei_trace_correct" in rendered
    assert "runCei CeiState.Effects" in rendered
    assert "some CeiState.Interacted" in rendered
    assert "decide" in rendered


def test_cei_violation_lowers_to_none():
    translator_ir = normalize_cei_translator_ir(
        {
            "sort": "contract_obligation",
            "cei": {
                "ops": ["interaction", "effect"],
                "expected_outcome": "none",
            },
            "lowering_rules": [],
        }
    )

    assert (
        translator_ir["theorem_goal"]
        == "runCei CeiState.Effects [CeiOp.interaction, CeiOp.effect] = none"
    )
    rendered = render_cei_theorem("violating_cei_trace", translator_ir["cei"])
    assert "= none := by" in rendered


def test_normalize_cei_translator_ir_without_expected_outcome_is_unchanged():
    translator_ir = {
        "sort": "contract_obligation",
        "cei": {"ops": ["effect", "interaction"]},
        "lowering_rules": ["smart_contract_cei_lowering"],
    }

    normalized = normalize_cei_translator_ir(translator_ir)

    assert normalized is translator_ir
    assert "obligation_class" not in normalized
    assert "theorem_goal" not in normalized
    assert "cei_expected_outcome" not in normalized


def test_nested_quantifier_with_finite_field_and_group_metadata():
    result = translate_contract(
        "forall(x, 0, p, exists(y, 0, p, ff_in_field(ff_add(x, y, p), p) && "
        "group_mul(group_inv(g), g) == group_identity()))"
    )
    assert "∀ x : Int" in result.lean_expr
    assert "∃ y : Int" in result.lean_expr
    assert "0 ≤ ((x + y) % p) ∧ ((x + y) % p) < p" in result.lean_expr
    assert "(MumeiLean.Algebra.mumei_group_mul (MumeiLean.Algebra.mumei_group_inv g) g)" in result.lean_expr
    assert "(MumeiLean.Algebra.mumei_group_identity)" in result.lean_expr
    assert result.identifiers == ["p", "g"]
    assert result.is_partial is False
    assert result.translator_ir is not None
    assert "finite_field_lowering" in result.translator_ir.lowering_rules
    assert "group_theory_lowering" in result.translator_ir.lowering_rules
    assert "mumei_finite_field_bridge" in result.translator_ir.requires_bridge_lemmas
    assert "mumei_group_theory_bridge" in result.translator_ir.requires_bridge_lemmas


def test_if_then_else_expression():
    result = translate_contract("if x > 0 then x else 0")
    assert result.lean_expr == "if x > 0 then x else 0"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_translate_body_handles_conditionals_and_arithmetic():
    result = translate_body("if x >= 0 then x else -x")
    assert result.lean_expr == "if x ≥ 0 then x else - x"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_translate_body_handles_mumei_braced_if_else():
    result = translate_body("if left == right { 1 } else { 0 }")
    assert result.lean_expr == "if left = right then 1 else 0"
    assert result.identifiers == ["left", "right"]
    assert result.is_partial is False


def test_translate_body_handles_list_string_and_quantifier_expressions():
    list_result = translate_body("[x, y, 3]")
    assert list_result.lean_expr == "[x, y, 3]"
    assert list_result.identifiers == ["x", "y"]
    assert list_result.is_partial is False

    string_result = translate_body('"ok"')
    assert string_result.lean_expr == '"ok"'
    assert string_result.identifiers == []
    assert string_result.is_partial is False

    quantifier_result = translate_body("forall(i, 0, n, arr[i] >= 0)")
    assert "∀ i : Int" in quantifier_result.lean_expr
    assert "arr.get! i.toNat ≥ 0" in quantifier_result.lean_expr
    assert quantifier_result.identifiers == ["n", "arr"]
    assert quantifier_result.array_identifiers == ["arr"]
    assert quantifier_result.is_partial is False


def test_translate_body_handles_saturating_abs_pattern():
    result = translate_body(
        "if x == (0 - 9223372036854775807 - 1) then 9223372036854775807 "
        "else if x >= 0 then x else 0 - x"
    )
    assert result.lean_expr == (
        "if x = ( 0 - 9223372036854775807 - 1 ) then 9223372036854775807 "
        "else if x ≥ 0 then x else 0 - x"
    )
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_translate_body_handles_saturating_lower_bound_pattern():
    result = translate_body("if x < MIN then MIN else x")
    assert result.lean_expr == "if x < MIN then MIN else x"
    assert result.identifiers == ["x", "MIN"]
    assert result.is_partial is False


def test_translate_body_handles_match_expression():
    result = translate_body("match x { 0 => 0, 1 => 1, _ => x + 1 }")
    assert result.lean_expr == "(match x with | 0 => 0 | 1 => 1 | _ => x + 1)"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_translate_contract_handles_match_expression():
    result = translate_contract("match x { 0 => 1, 1 => 2, _ => 0 }")
    assert result.lean_expr == "(match x with | 0 => 1 | 1 => 2 | _ => 0)"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_forall_with_nested_match_expression():
    result = translate_contract(
        "forall(i, 0, n, match arr[i] { 0 => true, _ => false })"
    )
    assert "∀ i : Int" in result.lean_expr
    assert "match arr.get! i.toNat with | 0 => True | _ => False" in result.lean_expr
    assert result.identifiers == ["n", "arr"]
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False


def test_translate_body_handles_if_else_match_expression():
    result = translate_body("if x > 0 then x else match y { 0 => 0, _ => y }")
    assert (
        result.lean_expr
        == "if x > 0 then x else (match y with | 0 => 0 | _ => y)"
    )
    assert result.identifiers == ["x", "y"]
    assert result.is_partial is False


def test_new_constructs_compose_without_partial_marker():
    result = translate_contract(
        'old(balance) >= amount && starts_with(url, "https://")'
    )
    assert 'old_balance ≥ amount' in result.lean_expr, result.lean_expr
    assert '∧' in result.lean_expr
    assert '(mumei_starts_with url "https://")' in result.lean_expr
    assert result.identifiers == ["old_balance", "amount", "url"]
    assert result.string_identifiers == ["url"]
    assert result.is_partial is False


def test_string_identifier_used_in_scalar_call_marks_partial():
    result = translate_contract('len(name) >= 3 && starts_with(name, "Mr")')
    assert result.is_partial is True
    assert result.string_identifiers == ["name"]


def test_embedded_if_then_else_marks_partial_when_tail_is_ambiguous():
    result = translate_contract("a > 0 && if x > 0 then x else 0 && b > 0")
    assert result.is_partial is True


def test_if_then_else_allows_non_operator_else_tail():
    result = translate_contract("if x > 0 then x else y + 1")
    assert result.lean_expr == "if x > 0 then x else y + 1"
    assert result.is_partial is False


def test_unknown_function_remains_partial():
    result = translate_contract("custom_fn(x, y) > 0")
    assert result.is_partial is True


def test_result_equals_expr():
    result = translate_contract("result == x + 1")
    assert "result = x + 1" in result.lean_expr
    assert result.is_partial is False


def test_nested_forall():
    # forall inside forall over a 2-D array: every inner ``forall``
    # body still translates cleanly, the inner bound variable does not
    # leak as a free identifier, and ``arr`` remains a single array
    # identifier (not duplicated).
    src = "forall(i, 0, n, forall(j, 0, n, arr[i] >= 0))"
    result = translate_contract(src)
    # Two ``∀`` quantifiers, both bound to ``Int``.
    assert result.lean_expr.count("∀ ") == 2
    assert "∀ i : Int" in result.lean_expr
    assert "∀ j : Int" in result.lean_expr
    assert "arr.get! i.toNat ≥ 0" in result.lean_expr
    # Bound variables are not free.
    assert "i" not in result.identifiers
    assert "j" not in result.identifiers
    assert "arr" in result.identifiers
    assert "n" in result.identifiers
    assert result.array_identifiers == ["arr"]
    assert result.is_partial is False


def test_unknown_function_call_is_partial():
    # Generic function calls are emitted verbatim but must mark the
    # contract as partial so the generated theorem carries a
    # ``-- TODO: unproven`` triage marker.
    result = translate_contract("custom_fn(x)")
    assert result.is_partial is True
    assert "custom_fn" in result.lean_expr


def test_contains_identifier_respects_token_boundaries():
    # Exact match — both whitespace-delimited and operator-adjacent.
    assert contains_identifier("result >= x", "result") is True
    assert contains_identifier("result>=x", "result") is True
    assert contains_identifier("x + result", "result") is True

    # Substring matches must NOT trigger.
    assert contains_identifier("results >= 0", "result") is False
    assert contains_identifier("no_result > 0", "result") is False
    assert contains_identifier("result_count == 1", "result") is False

    # Empty / missing input.
    assert contains_identifier("", "result") is False
    assert contains_identifier("x > 0", "") is False


def test_translator_ir_compliance_accepts_formal_spec_mappings():
    result = translate_contract("forall(i, 0, n, arr[i] >= 0)")
    assert result.translator_ir is not None
    assert validate_translator_ir_compliance(result.translator_ir) == []
    assert "array_bounds_bridge" in result.translator_ir.lowering_rules
    assert "refinement_predicate_lowering" in result.translator_ir.lowering_rules
    assert "mumei_array_bounds_bridge" in result.translator_ir.requires_bridge_lemmas
    assert "mumei_array_get_bridge" in result.translator_ir.requires_bridge_lemmas
    assert any(
        note.startswith("array_bounds_bridge:")
        for note in result.translator_ir.semantic_gap_notes
    )
    assert any(
        hint.startswith("preserve i < arr.length")
        for hint in result.translator_ir.proof_trace_hints
    )


def test_translator_ir_semantic_gap_metadata_serializes_when_present():
    result = translate_contract("result == x * y && contains(s, \"needle\")")
    assert result.translator_ir is not None

    payload = result.translator_ir.to_dict()

    assert "integer_overflow_bridge" in payload["lowering_rules"]
    assert "string_regex_bridge" in payload["lowering_rules"]
    assert "semantic_gap_notes" in payload
    assert "proof_trace_hints" in payload
    bridge = payload["requires_bridge_lemmas"]
    assert "mumei_i64_overflow_bridge" in bridge
    assert "mumei_regex_bridge" in bridge


def test_translator_ir_regex_manual_lemma_requires_string_bridge():
    result = translate_contract("regex(s, \"needle\")")
    assert result.translator_ir is not None
    assert result.is_partial is True
    assert "string_regex_bridge" in result.translator_ir.lowering_rules
    assert "mumei_regex_bridge" in result.translator_ir.requires_bridge_lemmas
    assert any(
        note.startswith("string_regex_bridge:")
        for note in result.translator_ir.semantic_gap_notes
    )


def test_translator_ir_compliance_warns_on_spec_drift():
    ir = TranslatorIR(
        sort="contract_obligation",
        binders=[TranslatorIRBinder("x", "x", "decimal", "Decimal")],
        theorem_goal="x > 0",
        lowering_rules=["undocumented_rule"],
    )

    issues = validate_translator_ir_compliance(ir)

    assert len(issues) == 2
    assert any("undocumented_rule" in issue for issue in issues)
    assert any("decimal -> Decimal" in issue for issue in issues)


def test_translate_contract_prints_compliance_warnings(monkeypatch, capsys):
    def fake_validate_translator_ir_compliance(_translator_ir):
        return ["synthetic spec drift"]

    monkeypatch.setattr(
        expr_translator,
        "validate_translator_ir_compliance",
        fake_validate_translator_ir_compliance,
    )

    expr_translator.translate_contract("x > 0")

    assert (
        "TranslatorIR compliance warning: synthetic spec drift"
        in capsys.readouterr().out
    )


# ==== Advanced Contract Translation Tests ====


def test_implication_operator_translates_to_arrow():
    result = translate_contract("x > 0 ==> y > 0")
    assert "→" in result.lean_expr
    assert result.identifiers == ["x", "y"]
    assert result.is_partial is False


def test_fat_arrow_implication_translates_to_arrow():
    result = translate_contract(
        "(locations == 0 => result == 0) && (locations > 0 => result == total / locations)"
    )
    assert "=>" not in result.lean_expr
    assert result.lean_expr.count("→") == 2
    assert result.is_partial is False


def test_implication_chain_keeps_mumei_left_grouping():
    assert translate_contract("a => b => c").lean_expr == "( a → b ) → c"
    assert translate_contract("a ==> b ==> c ==> d").lean_expr == "( ( a → b ) → c ) → d"
    assert translate_contract("x > 0 => y > 0").lean_expr == "x > 0 → y > 0"


def test_implication_chain_inside_call_arguments_stays_per_argument():
    result = translate_contract("forall(i, 0, n, a[i] > 0 => b => c)")
    assert result.lean_expr.endswith("i < n → ( a.get! i.toNat > 0 → b ) → c)")


def test_implication_chain_under_a_quantifier_stays_inside_its_body():
    assert (
        translate_contract("forall x: x >= 0 ==> x > -1 ==> x >= 0").lean_expr
        == "(∀ x : Int, ( x ≥ 0 → x > - 1 ) → x ≥ 0)"
    )
    comma = translate_contract("forall x, x >= 0 ==> x > -1 ==> x >= 0").lean_expr
    assert "( x ≥ 0 → x > - 1 ) → x ≥ 0" in comma
    assert (
        translate_contract("a => forall x: b => c => d").lean_expr
        == "a → (∀ x : Int, ( b → c ) → d)"
    )


def test_match_arms_are_not_recorded_as_implications():
    from expr_translator import _lowering_rules, _tokenize

    assert "implication_lowering" not in _lowering_rules(
        _tokenize("match x { 0 => a, _ => b }"), [], []
    )
    assert "implication_lowering" in _lowering_rules(_tokenize("a => b"), [], [])


def test_implies_function_translates_to_arrow():
    result = translate_contract("implies(x > 0, y > 0)")
    assert "→" in result.lean_expr
    assert result.identifiers == ["x", "y"]
    assert result.is_partial is False


def test_let_binding_basic():
    result = translate_contract("let x = 5 in x > 0")
    assert "let x := 5" in result.lean_expr
    assert result.is_partial is False


def test_let_binding_with_complex_expr():
    result = translate_contract("let y = a + b in y > 0")
    assert "let y := a + b" in result.lean_expr
    assert result.is_partial is False


def test_let_binding_marks_partial_when_malformed():
    result = translate_contract("let x")
    assert result.is_partial is True


def test_new_crypto_functions_kdf():
    result = translate_contract("kdf(key, info, 32) > 0")
    assert "(MumeiLean.Crypto.kdf key info 32)" in result.lean_expr
    assert result.is_partial is False


def test_new_crypto_functions_hmac():
    result = translate_contract("hmac(key, message) > 0")
    assert "(MumeiLean.Crypto.hmac key message)" in result.lean_expr
    assert result.is_partial is False


def test_new_crypto_functions_commitment_hash():
    result = translate_contract("commitment_hash(value, randomness) > 0")
    assert "(MumeiLean.Crypto.commitment_hash value randomness)" in result.lean_expr
    assert result.is_partial is False


def test_new_crypto_functions_zk_verify():
    result = translate_contract("zk_verify(proof, public_input, circuit)")
    assert "(MumeiLean.Crypto.zk_verify proof public_input circuit)" in result.lean_expr
    assert result.is_partial is False


def test_new_algebra_functions_ff_zero_and_ff_one():
    result = translate_contract("ff_zero(p) == 0 && ff_one(p) == 1")
    assert "(MumeiLean.Algebra.mumei_ff_zero p) = 0" in result.lean_expr
    assert "(MumeiLean.Algebra.mumei_ff_one p) = 1" in result.lean_expr
    assert result.is_partial is False


def test_new_algebra_functions_ff_eq():
    result = translate_contract("ff_eq(a, b, p)")
    assert "(MumeiLean.Algebra.mumei_ff_eq a b p)" in result.lean_expr
    assert result.is_partial is False


def test_new_algebra_functions_group_order():
    result = translate_contract("group_order(g) > 1")
    assert "(MumeiLean.Algebra.mumei_group_order g)" in result.lean_expr
    assert result.is_partial is False


def test_new_algebra_functions_group_comm():
    result = translate_contract("group_comm(a, b)")
    assert "(MumeiLean.Algebra.mumei_group_comm a b)" in result.lean_expr
    assert result.is_partial is False


def test_quantifier_with_crypto_lowers_skolemize_rule():
    result = translate_contract(
        "forall(x, 0, n, hash(x, salt) > 0)"
    )
    assert "∀ x : Int" in result.lean_expr
    assert "(MumeiLean.Crypto.hash x salt)" in result.lean_expr
    assert result.is_partial is False
    assert result.translator_ir is not None
    assert "quantifier_skolemize_lowering" in result.translator_ir.lowering_rules
    assert "mumei_quantifier_skolemize_bridge" in result.translator_ir.requires_bridge_lemmas


def test_implication_lowering_rule_added():
    result = translate_contract("x > 0 ==> y > 0")
    assert result.translator_ir is not None
    assert "implication_lowering" in result.translator_ir.lowering_rules
    assert "mumei_implication_bridge" in result.translator_ir.requires_bridge_lemmas
    assert any(
        "implication_lowering:" in note
        for note in result.translator_ir.semantic_gap_notes
    )


def test_let_binding_lowering_rule_added():
    result = translate_contract("let x = 5 in x > 0")
    assert result.translator_ir is not None
    assert "let_binding_lowering" in result.translator_ir.lowering_rules
    assert "mumei_let_binding_bridge" in result.translator_ir.requires_bridge_lemmas


def test_complex_quantifier_with_algebra_and_implication():
    result = translate_contract(
        "forall(x, 0, p, is_prime(p) ==> ff_in_field(x, p))"
    )
    assert "∀ x : Int" in result.lean_expr
    assert "→" in result.lean_expr
    assert "(MumeiLean.Algebra.mumei_is_prime p)" in result.lean_expr
    assert "0 ≤ x ∧ x < p" in result.lean_expr
    assert result.is_partial is False


def test_nested_quantifier_with_let_binding():
    result = translate_contract(
        "forall(i, 0, n, let bound = n in arr[i] < bound)"
    )
    assert "∀ i : Int" in result.lean_expr
    assert "let bound := n" in result.lean_expr
    assert result.identifiers == ["n", "arr"]
    assert result.is_partial is False


def test_let_binding_same_name_free_outside_scope_marks_partial():
    result = translate_contract("x > 0 && let x = 1 in x > 0")
    assert result.is_partial is True


def test_crypto_roundtrip_with_quantifier():
    result = translate_contract(
        "forall(i, 0, n, decrypt(encrypt(i, key, i), key, i) == i)"
    )
    assert "∀ i : Int" in result.lean_expr
    assert "(MumeiLean.Crypto.encrypt i key i)" in result.lean_expr
    assert "(MumeiLean.Crypto.decrypt" in result.lean_expr
    assert result.is_partial is False


def test_multiple_quantifiers_with_algebra():
    result = translate_contract(
        "forall(x, 0, p, forall(y, 0, p, "
        "ff_add(x, y, p) == ff_add(y, x, p)))"
    )
    assert result.lean_expr.count("∀ ") == 2
    assert "((x + y) % p)" in result.lean_expr
    assert "((y + x) % p)" in result.lean_expr
    assert result.is_partial is False
    assert "finite_field_lowering" in result.translator_ir.lowering_rules


# ---- Obligation class tests ----


def test_obligation_class_arithmetic():
    result = translate_contract("x > 0 && y < 10")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_ARITHMETIC


def test_obligation_class_quantifier():
    result = translate_contract("forall(i, 0, n, arr[i] >= 0)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_QUANTIFIER


def test_obligation_class_finite_field():
    result = translate_contract("ff_add(a, b, p) == ff_add(b, a, p)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_FINITE_FIELD


def test_obligation_class_group_theory():
    result = translate_contract("group_mul(a, b) == group_mul(b, a)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_GROUP_THEORY


def test_obligation_class_crypto():
    result = translate_contract("hash(m, s) == hash(m, s)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_CRYPTO


def test_obligation_class_smart_contract():
    result = translate_contract("sc_withdraw_allowed(balance, amount)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_SMART_CONTRACT


def test_obligation_class_rtgs():
    result = translate_contract("rtgs_balance_conserved(b, d, c, a)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_RTGS


def test_obligation_class_unknown():
    result = translate_contract("unknown_obligation(x)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_UNKNOWN


def test_obligation_class_crypto_trumps_quantifier():
    result = translate_contract(
        "forall(i, 0, n, decrypt(encrypt(i, key, i), key, i) == i)"
    )
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_CRYPTO


def test_obligation_class_ff_trumps_quantifier():
    result = translate_contract(
        "forall(x, 0, p, ff_in_field(x, p))"
    )
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_FINITE_FIELD


def test_obligation_bridge_lemmas_populated():
    lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_QUANTIFIER)
    assert len(lemmas) > 0
    assert "MumeiLean.Quantifiers.skolemize_exists" in lemmas


def test_obligation_bridge_lemmas_crypto():
    lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_CRYPTO)
    assert "MumeiLean.Crypto.encryption_roundtrip" in lemmas


def test_obligation_bridge_lemmas_merged_into_translator_ir():
    result = translate_contract("forall(i, 0, n, arr[i] >= 0)")
    assert result.translator_ir is not None
    bridge = result.translator_ir.requires_bridge_lemmas
    assert "MumeiLean.Quantifiers.skolemize_exists" in bridge


def test_obligation_class_in_translator_ir_dict():
    result = translate_contract("ff_mul(a, b, p) == ff_mul(b, a, p)")
    assert result.translator_ir is not None
    d = result.translator_ir.to_dict()
    assert "obligation_class" in d
    assert d["obligation_class"] == OBLIGATION_CLASS_FINITE_FIELD


def test_classify_obligation_direct():
    from expr_translator import _tokenize, _lowering_rules
    tokens = _tokenize("hash(m, s)")
    rules = _lowering_rules(tokens, [], [])
    assert classify_obligation(tokens, rules) == OBLIGATION_CLASS_CRYPTO


def test_obligation_class_nonlinear_monic_is_arithmetic():
    # PR3 path 6: a single non-conjunction nonlinear predicate has no
    # quantifier / crypto / ff markers, so it falls back to arithmetic.
    result = translate_contract("result >= 0")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_ARITHMETIC


def test_obligation_class_forall_exists_alternation_is_quantifier():
    # PR3 path 7: nested forall/exists alternation classifies as quantifier.
    result = translate_contract(
        "forall(i, 0, n, exists(j, 0, n, arr[j] <= arr[i]))"
    )
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_QUANTIFIER


def test_obligation_class_inductive_forall_is_quantifier():
    # PR3 path 8: the induction obligation carries a bounded forall, so it
    # classifies as quantifier and routes to the induction bridge lemma.
    result = translate_contract("forall(k, 0, n, k * (k + 1) >= 0)")
    assert result.translator_ir is not None
    assert result.translator_ir.obligation_class == OBLIGATION_CLASS_QUANTIFIER


def test_obligation_bridge_lemmas_include_new_backing_lemmas():
    # PR3 paths 7 & 8 delegate to these existing lemmas; ensure they are
    # discoverable through the quantifier obligation registry.
    lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_QUANTIFIER)
    assert "MumeiLean.Quantifiers.forall_exists_swap_of_finite" in lemmas
    assert (
        "MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern" in lemmas
    )


def test_bridge_lemma_hash_matches_catalog():
    # The pinned constant must be the SHA-256 of the obligation-class
    # bridge lemma catalog, so adding a backing lemma forces a bump.
    assert (
        expr_translator.BRIDGE_LEMMA_HASH
        == expr_translator.compute_bridge_lemma_hash()
    )


def test_obligation_bridge_lemmas_cover_all_documented_classes():
    for obligation_class in (
        OBLIGATION_CLASS_QUANTIFIER,
        OBLIGATION_CLASS_FINITE_FIELD,
        OBLIGATION_CLASS_GROUP_THEORY,
        OBLIGATION_CLASS_CRYPTO,
        expr_translator.OBLIGATION_CLASS_ARITHMETIC,
        expr_translator.OBLIGATION_CLASS_SMART_CONTRACT,
        expr_translator.OBLIGATION_CLASS_RTGS,
        expr_translator.OBLIGATION_CLASS_UNKNOWN,
    ):
        lemmas = obligation_bridge_lemmas(obligation_class)
        assert lemmas, f"{obligation_class} has no bridge lemma template"
        assert all(lemma.startswith("MumeiLean.") for lemma in lemmas)


def test_translator_version_is_v2():
    assert expr_translator.TRANSLATOR_VERSION == "mumei-lean-translator-ir-v2"


def test_finite_field_commutativity_lowering_rule_and_bridge_lemmas():
    # Swapped ff_add / ff_mul operands under ff_eq get their own lowering rule
    # and route to the mod-normalising commutativity bridge lemmas.
    result = translate_contract("(p > 0) -> (ff_eq(result, ff_mul(b, a, p), p))")
    assert result.translator_ir is not None
    rules = result.translator_ir.lowering_rules
    assert "finite_field_commutativity_lowering" in rules
    assert (
        "MumeiLean.Algebra.ff_mul_comm_eq"
        in result.translator_ir.requires_bridge_lemmas
    )
    assert (
        "MumeiLean.Algebra.ff_add_comm_eq"
        in result.translator_ir.requires_bridge_lemmas
    )
    assert any(
        "finite_field_commutativity_lowering:" in note
        for note in result.translator_ir.semantic_gap_notes
    )


def test_finite_field_commutativity_lowering_not_emitted_without_ff_eq():
    result = translate_contract("ff_mul(a, b, p) >= 0")
    assert result.translator_ir is not None
    assert (
        "finite_field_commutativity_lowering"
        not in result.translator_ir.lowering_rules
    )


def test_translate_body_lowers_braced_finite_field_call():
    # mumei bodies arrive brace-wrapped; the finite-field helper call must lower
    # to the same term as the bare call instead of staying partial.
    braced = expr_translator.translate_body("{ ff_mul(a, b, p) }")
    bare = expr_translator.translate_body("ff_mul(a, b, p)")
    assert braced.is_partial is False
    assert braced.lean_expr == bare.lean_expr
    assert "MumeiLean.Algebra.mumei_ff_mul a b p" in braced.lean_expr


def test_obligation_bridge_lemmas_include_algebra_and_crypto_extensions():
    ff_lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_FINITE_FIELD)
    for lemma in (
        "MumeiLean.Algebra.ff_add_comm_eq",
        "MumeiLean.Algebra.ff_mul_comm_eq",
        "MumeiLean.Algebra.ff_add_assoc_mod",
        "MumeiLean.Algebra.ff_mul_assoc_mod",
        "MumeiLean.Algebra.ff_pow_zero",
        "MumeiLean.Algebra.ff_inv_zero",
        "MumeiLean.AdvancedPatterns.finite_field_commutativity_pattern",
    ):
        assert lemma in ff_lemmas

    group_lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_GROUP_THEORY)
    for lemma in (
        "MumeiLean.Algebra.group_pow_zero",
        "MumeiLean.Algebra.group_pow_add",
        "MumeiLean.Algebra.group_conj_inv",
        "MumeiLean.Algebra.mumei_group_pow_zero_int",
        "MumeiLean.AdvancedPatterns.group_conjugation_pattern",
    ):
        assert lemma in group_lemmas

    crypto_lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_CRYPTO)
    for lemma in (
        "MumeiLean.Crypto.hmac_modulus_bounds",
        "MumeiLean.Crypto.commitment_modulus_bounds",
    ):
        assert lemma in crypto_lemmas

    quantifier_lemmas = obligation_bridge_lemmas(OBLIGATION_CLASS_QUANTIFIER)
    for lemma in (
        "MumeiLean.Quantifiers.bounded_forall_imp",
        "MumeiLean.Quantifiers.bounded_forall_of_field_range",
        "MumeiLean.Quantifiers.nested_bounded_forall_intro",
    ):
        assert lemma in quantifier_lemmas


def test_builtin_helper_name_used_only_bare_lowers_to_int_binder():
    # Spec §4.1: a bare `max` is a scalar variable, not the helper.
    result = expr_translator.translate_contract("top >= 0 && max > 0 && top < max")
    assert result.is_partial is False
    assert result.unsupported_reasons == []
    assert result.lean_expr == "top ≥ 0 ∧ max > 0 ∧ top < max"
    assert result.identifiers == ["top", "max"]
    assert result.translator_ir is not None
    assert "builtin_name_binder_lowering" in result.translator_ir.lowering_rules
    binder = next(b for b in result.translator_ir.binders if b.lean_name == "max")
    assert binder.lean_type == "Int"
    for source in ("hash != 0", "count <= n && sum >= 0", "len >= 0"):
        assert expr_translator.translate_contract(source).is_partial is False


def test_builtin_helper_call_is_not_lowered_to_binder():
    result = expr_translator.translate_contract("max(a, b) >= a")
    assert result.is_partial is False
    assert "max" not in result.identifiers
    assert result.translator_ir is not None
    assert "builtin_name_binder_lowering" not in result.translator_ir.lowering_rules


def test_builtin_helper_name_mixed_bare_and_call_stays_partial():
    for source in ("max(a, b) >= max", "len >= 0 && len(arr) >= 1"):
        result = expr_translator.translate_contract(source)
        assert result.is_partial is True, source
        assert result.translator_ir is not None
        assert (
            "builtin_name_binder_lowering"
            not in result.translator_ir.lowering_rules
        )


def test_builtin_name_binder_conflict_across_contract_components():
    conflicts = expr_translator.builtin_name_binder_conflicts(
        "max(a, b) > 0", "result <= max", ""
    )
    assert conflicts == ["max"]
    ensures = expr_translator.translate_contract("result <= max")
    assert ensures.is_partial is False
    expr_translator.mark_builtin_name_binder_conflict(ensures, conflicts)
    assert ensures.is_partial is True
    assert "builtin_name_binder_conflict:max" in ensures.unsupported_reasons
    assert ensures.manual_lemma_reason is not None
    assert expr_translator.builtin_name_binder_conflicts(
        "top < max", "result <= max", "{ top + 1 }"
    ) == []
    assert ensures.translator_ir is not None
    assert ensures.translator_ir.sort == "manual_lemma_required"
    assert ensures.translator_ir.manual_lemma_reason == ensures.manual_lemma_reason


def test_builtin_name_binder_conflict_ignores_locally_bound_names():
    # A quantifier / let binder named like a helper never reaches the theorem
    # parameter list, so it cannot shadow a helper call in another component.
    assert expr_translator.builtin_name_binder_conflicts(
        "forall max : Int: max > 0", "max(a, b) >= a", ""
    ) == []
    assert expr_translator.builtin_name_binder_conflicts(
        "forall(max, 0, n, max >= 0)", "max(a, b) >= a", ""
    ) == []
    assert expr_translator.builtin_name_binder_conflicts(
        "let max = a + 1 in max > a", "result == max(a, b)", ""
    ) == []
    # A free bare use still conflicts.
    assert expr_translator.builtin_name_binder_conflicts(
        "forall i : Int: i > max", "max(a, b) >= a", ""
    ) == ["max"]


def test_builtin_name_binder_conflict_is_lexically_scoped():
    # A binder named `max` inside one quantifier does not hide a free `max`
    # outside that scope: the free occurrence still conflicts with the call.
    assert expr_translator.builtin_name_binder_conflicts(
        "forall(max, 0, n, max >= 0) && max >= 0", "max(a, b) >= a", ""
    ) == ["max"]
    assert expr_translator.builtin_name_binder_conflicts(
        "(forall max : Int: max > 0) && result <= max", "max(a, b) >= a", ""
    ) == ["max"]
    assert expr_translator.builtin_name_binder_conflicts(
        "(let max = a + 1 in max > a) && max > 0", "result == max(a, b)", ""
    ) == ["max"]
    # The free occurrence alone is what lowers to a binder.
    tokens = expr_translator._tokenize("forall(max, 0, n, max >= 0) && max >= 0")
    assert expr_translator._builtin_name_binders(tokens) == {"max"}
    tokens = expr_translator._tokenize("forall(max, 0, n, max >= 0) && n >= 0")
    assert expr_translator._builtin_name_binders(tokens) == set()


def test_translate_body_unwraps_single_expression_block():
    # Spec §4.2: the atom body block `{ e }` denotes `e`.
    assert expr_translator.translate_body("{ top + 1 }").lean_expr == "top + 1"
    assert expr_translator.translate_body("{ top + 1 }").is_partial is False
    braced_if = expr_translator.translate_body("{ if top == max { 1 } else { 0 } }")
    assert braced_if.is_partial is False
    assert braced_if.lean_expr == "if top = max then 1 else 0"
    assert expr_translator.translate_body("{ arr }").lean_expr == "arr"


def test_translate_body_keeps_statement_blocks_partial():
    for source in (
        "{ if n <= 1 { n } else { let i = 1; while i < n { i = i + 1 }; n } }",
        "{ }",
    ):
        assert expr_translator.translate_body(source).is_partial is True, source
    assert expr_translator._unwrap_block_body("{ a } + { b }") is None


def test_translate_body_lowers_perform_sequence_tail():
    # Spec §4.3: `{ perform …; e }` denotes `e`; perform statements carry no
    # value, only the tail lowers and records `perform_statement_lowering`.
    source = (
        "{ perform Vault.check; perform Vault.update; "
        "perform Vault.interact; balance - amount }"
    )
    result = expr_translator.translate_body(source)
    assert result.is_partial is False
    assert result.lean_expr == "balance - amount"
    assert result.unsupported_reasons == []
    assert "perform_statement_lowering" in result.translator_ir.lowering_rules
    multiline = expr_translator.translate_body(
        "{\n    perform Vault.check;\n    perform Vault.update;\n"
        "    balance - amount\n}"
    )
    assert multiline.is_partial is False
    assert multiline.lean_expr == "balance - amount"
    called = expr_translator.translate_body(
        "{ perform FileWrite.write(path); n + 1 }"
    )
    assert called.is_partial is False
    assert called.lean_expr == "n + 1"
    spaced_call = expr_translator.translate_body(
        "{ perform FileWrite.write (path); n + 1 }"
    )
    assert spaced_call.is_partial is False
    assert spaced_call.lean_expr == "n + 1"


@pytest.mark.parametrize(
    "source",
    [
        # A perform statement in tail position leaves the block valueless.
        "{ perform Vault.check }",
        "{ balance - amount; perform Vault.check }",
        "{ perform Vault.check; }",
        # A bare `perform` keyword cannot be the block's value either.
        "{ perform Vault.check; perform }",
        "{ perform Vault.check; perform Vault }",
        # Any non-perform/non-let statement in the prefix stays partial.
        "{ perform Vault.check; while i < n { i = i + 1 }; y + amount }",
        "{ if c { x } else { perform Vault.check }; y }",
        # Braces that do not enclose the whole source are not a block.
        "{ perform Vault.check; x } + { y }",
        "perform Vault.check; balance - amount",
    ],
)
def test_translate_body_keeps_non_perform_sequence_blocks_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert (
        result.translator_ir is None
        or "perform_statement_lowering" not in result.translator_ir.lowering_rules
    )


def test_translate_body_lowers_nested_braced_if():
    # Spec §4.5: `if c { a } else { b }` branches may nest further braced
    # conditionals; lowering records `nested_if_lowering`.
    nested = expr_translator.translate_body(
        "{ if x < lo { lo } else { if x > hi { hi } else { x } } }"
    )
    assert nested.is_partial is False
    assert nested.lean_expr == "if x < lo then lo else if x > hi then hi else x"
    assert nested.unsupported_reasons == []
    assert "nested_if_lowering" in nested.translator_ir.lowering_rules
    # `else if` chains lower identically.
    chained = expr_translator.translate_body(
        "{ if x < lo { lo } else if x > hi { hi } else { x } }"
    )
    assert chained.is_partial is False
    assert chained.lean_expr == nested.lean_expr
    # Nesting inside the then branch works too.
    then_nested = expr_translator.translate_body(
        "{ if a { if b { 1 } else { 2 } } else { 3 } }"
    )
    assert then_nested.is_partial is False
    assert then_nested.lean_expr == "if a then if b then 1 else 2 else 3"
    # A flat braced if keeps its existing rule set (no new rule).
    flat = expr_translator.translate_body("{ if x < lo { lo } else { x } }")
    assert flat.is_partial is False
    assert "nested_if_lowering" not in flat.translator_ir.lowering_rules


@pytest.mark.parametrize(
    "source",
    [
        # Trailing tokens after the else block are not a conditional body.
        "{ if x < lo { lo } else { y } trailing }",
        # `else ifx` is not an else-if chain.
        "{ if x < lo { lo } else ifx { y } }",
        # Missing else.
        "{ if x < lo { lo } }",
        # An empty condition is not a conditional.
        "{ if { a } else { b } }",
        # A nested if without its own else stays partial.
        "{ if x < lo { lo } else { if x > hi { hi } } }",
    ],
)
def test_translate_body_keeps_malformed_braced_if_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source


def test_translate_body_lowers_let_sequence_tail():
    # Spec §4.4: `{ let x = e; …; tail }` denotes `tail` with each binding
    # substituted; the lowering records `let_statement_lowering`.
    result = expr_translator.translate_body("{ let owned = buf; len(owned) }")
    assert result.is_partial is False
    assert result.lean_expr == "(mumei_len buf)"
    assert result.unsupported_reasons == []
    assert "let_statement_lowering" in result.translator_ir.lowering_rules
    multi = expr_translator.translate_body(
        "{\n    let n = len(buf);\n    let owned = buf;\n    n\n}"
    )
    assert multi.is_partial is False
    assert multi.lean_expr == "( (mumei_len buf) )"
    # A later binding resolves earlier names first, so shadowing is kept.
    shadowed = expr_translator.translate_body("{ let x = a; let x = x + 1; x }")
    assert shadowed.is_partial is False
    assert shadowed.lean_expr == "( a + 1 )"
    # Mixed effect/let prefixes compose (both rules recorded).
    mixed = expr_translator.translate_body(
        "{ perform Vault.check; let n = len(buf); n }"
    )
    assert mixed.is_partial is False
    assert mixed.lean_expr == "( (mumei_len buf) )"
    for rule in ("perform_statement_lowering", "let_statement_lowering"):
        assert rule in mixed.translator_ir.lowering_rules


def test_translate_body_lowers_struct_projection():
    # Spec §4.6: a field read `p.x` lowers to the scalar binder `p_x`
    # consistently across requires / ensures / body; the lowering records
    # `struct_projection_lowering`.
    result = expr_translator.translate_body("p.x")
    assert result.is_partial is False
    assert result.lean_expr == "p_x"
    assert result.identifiers == ["p_x"]
    assert "struct_projection_lowering" in result.translator_ir.lowering_rules
    # The same projection in a contract produces the same binder name.
    contract = expr_translator.translate_contract("p.x >= 0")
    assert contract.is_partial is False
    assert contract.lean_expr == "p_x ≥ 0"
    assert contract.identifiers == ["p_x"]
    assert "struct_projection_lowering" in contract.translator_ir.lowering_rules
    # Repeated projections share the binder; chained access nests it.
    twice = expr_translator.translate_body("{ p.x + p.x }")
    assert twice.is_partial is False
    assert twice.lean_expr == "p_x + p_x"
    chained = expr_translator.translate_body("p.x.y")
    assert chained.is_partial is False
    assert chained.lean_expr == "p_x_y"
    # Projections inside nested-if branches keep the rule on the merged IR.
    nested = expr_translator.translate_body("{ if c { p.x } else { p.y } }")
    assert nested.is_partial is False
    assert nested.lean_expr == "if c then p_x else p_y"
    assert "struct_projection_lowering" in nested.translator_ir.lowering_rules


@pytest.mark.parametrize(
    "source",
    [
        # Method calls are not field reads.
        "p.f(x)",
        "p.f()",
        # `perform Eff.op` names an effect operation, not a field read.
        "{ perform Vault.check }",
        "perform Vault.check",
        # Postfix access on a call result is not a plain field read.
        "f(p).x",
        # Non-identifier member names.
        "p.5",
        "p.",
        # The projected name would collide with an existing binder.
        "p.x + p_x",
        # Float literals are unchanged (still unsupported).
        "1.5",
    ],
)
def test_translate_body_keeps_non_field_projection_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert (
        result.translator_ir is None
        or "struct_projection_lowering" not in result.translator_ir.lowering_rules
    )


def test_translate_body_lowers_task_and_task_group_all():
    # Spec §4.7: a bare `task { e }` evaluates to `e`; `task_group:all`
    # yields the last task's value. Both tag the concurrency obligation
    # class and record their lowering rule.
    bare = expr_translator.translate_body("{ task { n } }")
    assert bare.is_partial is False
    assert bare.lean_expr == "n"
    assert bare.identifiers == ["n"]
    assert "task_value_lowering" in bare.translator_ir.lowering_rules
    assert bare.translator_ir.obligation_class == "concurrency_obligation"

    group = expr_translator.translate_body(
        "{ task_group:all { task { a }; task { b } } }"
    )
    assert group.is_partial is False
    assert group.lean_expr == "b"
    assert set(group.identifiers) == {"a", "b"}
    assert "task_group_all_lowering" in group.translator_ir.lowering_rules
    assert group.translator_ir.obligation_class == "concurrency_obligation"
    assert (
        "MumeiLean.Concurrency.task_group_all_result_last"
        in group.translator_ir.requires_bridge_lemmas
    )

    # `task_group:any` yields the candidate-value list: the emitted def is
    # `List Int` and the theorem hypothesises `result ∈ <def>`.
    any_group = expr_translator.translate_body(
        "{ task_group:any { task { a }; task { b } } }"
    )
    assert any_group.is_partial is False
    assert any_group.lean_expr == "[a, b]"
    assert any_group.result_type == "List Int"
    assert set(any_group.identifiers) == {"a", "b"}
    assert "task_group_any_lowering" in any_group.translator_ir.lowering_rules
    assert any_group.translator_ir.obligation_class == "concurrency_obligation"
    assert (
        "MumeiLean.Concurrency.task_group_any_result_mem"
        in any_group.translator_ir.requires_bridge_lemmas
    )
    assert any_group.manual_lemma_reason is None

    # Every `any` element is a candidate value, so each must be Int-typed —
    # a Prop / String element stays partial without claiming the rule.
    for bad in (
        "{ task_group:any { task { \"s\" }; task { b } } }",
        "{ task_group:any { task { forall x: Int. x > 0 }; task { b } } }",
    ):
        bad_result = expr_translator.translate_body(bad)
        assert bad_result.is_partial is True, bad
        assert "task_group_any_lowering" not in (
            bad_result.translator_ir.lowering_rules or []
        ), bad

    # Sibling task bodies may carry their own let/rebind sequences.
    rebind = expr_translator.translate_body(
        "{ task_group:all { task { let acc = n; acc = acc + 2; acc } } }"
    )
    assert rebind.is_partial is False
    assert rebind.lean_expr == "( n + 2 )"

    # Extra enclosing braces are transparent: the consumed `task`/`task_group`
    # surface must not be re-flagged as unsupported tokens.
    wrapped = expr_translator.translate_body(
        "{ { task_group:all { task { a }; task { b } } } }"
    )
    assert wrapped.is_partial is False
    assert wrapped.lean_expr == "b"
    assert wrapped.manual_lemma_reason is None
    assert "task_group_all_lowering" in wrapped.translator_ir.lowering_rules
    assert "rebind_statement_lowering" in rebind.translator_ir.lowering_rules

    # Task bodies compose with other lowering rules (let + array index).
    inner = expr_translator.translate_body(
        "{ task_group:all { task { let owned = buf; owned[i] } } }"
    )
    assert inner.is_partial is False
    assert "buf" in inner.identifiers


def test_translate_body_lowers_seq_middle_task_group():
    # Spec §4.7: a `task_group` segment in statement position discards the
    # group value; only the children's enclosing-scope writes survive.

    # `all` applies every child's writes in declaration order — the
    # deterministic `n + 1` replaces the `total := n` image.
    all_writes = expr_translator.translate_body(
        "{ let total = n;"
        " task_group:all { task { total = total + 1; total }; task { n } };"
        " total }"
    )
    assert all_writes.is_partial is False
    assert all_writes.lean_expr == "( n + 1 )"
    assert all_writes.result_type != "List Int"
    assert "task_group_all_seq_lowering" in (
        all_writes.translator_ir.lowering_rules
    )

    # `any` keeps only the winner's writes: the continuation branches into
    # one scenario per child, so the body lowers to the candidate-value
    # `List Int` shape (`result ∈ <def>` via `task_group_any_lowering`).
    # This is the `read_cancellable_write` benchmark shape.
    any_writes = expr_translator.translate_body(
        "{ let total = n;"
        " task_group:any { task { total = total + 1; total }; task { n } };"
        " total }"
    )
    assert any_writes.is_partial is False
    assert any_writes.lean_expr == "[( n + 1 ), n]"
    assert any_writes.result_type == "List Int"
    assert any_writes.translator_ir.obligation_class == (
        "concurrency_obligation"
    )
    any_rules = any_writes.translator_ir.lowering_rules
    assert "task_group_any_seq_lowering" in any_rules
    assert "task_group_any_lowering" in any_rules

    # A group whose children write nothing observable drops like a
    # `perform` statement — and must NOT claim the value-position `any`
    # rule, since the emitted `def` is a plain `Int` (`result = <def>`,
    # not `result ∈ <def>`).
    no_writes = expr_translator.translate_body(
        "{ let x = 1; task_group:any { task { a }; task { b } }; x }"
    )
    assert no_writes.is_partial is False
    assert no_writes.lean_expr == "1"
    assert no_writes.result_type != "List Int"
    no_write_rules = no_writes.translator_ir.lowering_rules
    assert "task_group_any_seq_lowering" in no_write_rules
    assert "task_group_any_lowering" not in no_write_rules

    # Winner-scenario fan-out composes with the remaining sequence —
    # `y` is bound *after* the group yet still resolves per scenario.
    downstream = expr_translator.translate_body(
        "{ let x = 1;"
        " task_group:any { task { x = 2; x }; task { x = 3; x } };"
        " let y = x * 10; y }"
    )
    assert downstream.is_partial is False
    assert downstream.lean_expr == "[( 2 * 10 ), ( 3 * 10 )]"
    assert downstream.result_type == "List Int"

    # An overwrite after the group collapses the scenarios — both
    # candidates agree on `5`, so no `List Int` shape is emitted.
    collapsed = expr_translator.translate_body(
        "{ let x = 1;"
        " task_group:any { task { x = 2; x }; task { x = 3; x } };"
        " x = 5; x }"
    )
    assert collapsed.is_partial is False
    assert collapsed.lean_expr == "5"
    assert collapsed.result_type != "List Int"

    # A write-free `all` segment in a sequence lowers to the tail; the
    # seq-position rule records that a group surface was handled.
    seq_group = expr_translator.translate_body(
        "{ task_group:all { task { a } } ; x }"
    )
    assert seq_group.is_partial is False
    assert seq_group.lean_expr == "x"
    assert "task_group_all_seq_lowering" in (
        seq_group.translator_ir.lowering_rules
    )

    # `all` writes compose in declaration order — the later child's write
    # wins (a verified atom never races two children on one name).
    all_order = expr_translator.translate_body(
        "{ let x = 0;"
        " task_group:all { task { x = 1; x }; task { x = 2; x } };"
        " x }"
    )
    assert all_order.is_partial is False
    assert all_order.lean_expr == "2"

    # A `let` inside a child is task-local: it resolves into the write
    # expression and never escapes as an enclosing binding.
    local_let = expr_translator.translate_body(
        "{ let x = 0;"
        " task_group:all { task { let t = x + 1; x = t; x } };"
        " x }"
    )
    assert local_let.is_partial is False
    assert local_let.lean_expr == "( ( 0 + 1 ) )"

    # An `any` group where only some children write still fans out — the
    # non-writing winner leaves the pre-group binding untouched.
    mixed = expr_translator.translate_body(
        "{ let x = 1;"
        " task_group:any { task { x = 2; x }; task { 99 } };"
        " x }"
    )
    assert mixed.is_partial is False
    assert mixed.lean_expr == "[2, 1]"
    assert mixed.result_type == "List Int"


@pytest.mark.parametrize(
    "source",
    [
        # A child writing a name that is not `let`-bound stays partial.
        "{ let x = 1; task_group:all { task { y = 2; y } }; x }",
        # A child body that does not itself lower keeps the block partial.
        "{ let x = 1; task_group:all { task { send ch v } }; x }",
        # A nested task/group in a child tail could hide enclosing writes
        # this analyzer cannot see — stay partial.
        "{ let t = n; task_group:all"
        " { task { task_group:all { task { a } } } }; t }",
        # Non-`Int` candidate tails cannot form the `∈ […]` hypothesis.
        "{ let x = 1; task_group:any { task { x = 2; x }; task { 0 } };"
        " forall(i, 0, x, arr[i] >= 0) }",
        # The winner-scenario fan-out is capped — a sixth `any` group with
        # two writing children exceeds `_MAX_SEQ_SCENARIOS`.
        "{ let x = 0;"
        " task_group:any { task { x = x + 1; x }; task { x = x + 2; x } };"
        " task_group:any { task { x = x + 1; x }; task { x = x + 2; x } };"
        " task_group:any { task { x = x + 1; x }; task { x = x + 2; x } };"
        " task_group:any { task { x = x + 1; x }; task { x = x + 2; x } };"
        " task_group:any { task { x = x + 1; x }; task { x = x + 2; x } };"
        " x }",
    ],
)
def test_translate_body_keeps_seq_middle_task_group_edge_cases_partial(
    source,
):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source


@pytest.mark.parametrize(
    "source",
    [
        # Group segments must be `task { … }` items.
        "{ task_group:all { a; b } }",
        "{ task_group:all { task { a }; b } }",
        # An empty group has no last task.
        "{ task_group:all { } }",
        # Unrecognised join mode.
        "{ task_group:some { task { a } } }",
        # A task body that itself does not lower stays partial.
        "{ task { while n > 0 { n } } }",
        "{ task_group:all { task { a }; task { while n > 0 { n } } } }",
        # Conservative: a partial middle sibling also keeps the group
        # partial even when the last task lowers.
        "{ task_group:all { task { while n > 0 { n } }; task { b } } }",
        # `task {…}` is a whole-body surface — trailing text, an empty
        # block, or a task nested in a `let` RHS must not leak raw mumei
        # braces into the emitted Lean.
        "{ task { a } + x }",
        "{ task { } }",
        "{ let x = task { 5 }; x }",
        "{ task { a } ; x }",
        # Rebind is only allowed on let-bound names.
        "{ task { acc = acc + 1; acc } }",
        "{ let x = 1; y = x + 1; x }",
        # Reserved concurrency tokens with no lowering stay partial rather
        # than leaking the raw keyword into the emitted Lean.
        "{ await t }",
        "{ async { a } }",
        "{ cancel t }",
        # Channel / resource / ownership surfaces are statements with no
        # lowering — `acquire r {…}` is real body syntax.
        "{ send ch v }",
        "{ recv ch }",
        "{ acquire r { x } }",
        "{ consume r }",
        "{ chan c }",
        "{ exclusive x }",
        "{ shared x }",
        "{ ref x }",
        "{ x as Int }",
        "{ invariant x > 0 }",
        # `ch <- v` / `<- ch` tokenise as `<` `-`; without the raw-source
        # guard they would be silently reinterpreted as `ch < -v`.
        "{ ch <- v }",
        "{ <- ch }",
        "{ x->f }",
        "{ task { ch <- v } }",
    ],
)
def test_translate_body_keeps_task_group_edge_cases_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert (
        result.translator_ir is None
        or "task_group_all_lowering" not in result.translator_ir.lowering_rules
    )


def test_translate_body_lowers_while_loop_invariant_to_vc():
    # Spec §4.8: `{ let-init*; while c invariant: I decreases: D { assigns };
    # tail }` lowers to the loop's verification conditions carried in
    # `loop_vc`; the emitted theorem goal is
    # `requires → base ∧ step ∧ decreases ∧ post`.
    result = expr_translator.translate_body(
        "{ let sum = 0; let i = 0; while i < n "
        "invariant: i >= 0 && i <= n && sum >= 0 "
        "decreases: n - i { sum = sum + arr[i]; i = i + 1 }; sum }"
    )
    assert result.is_partial is False
    vc = result.loop_vc
    assert vc is not None
    assert "while_loop_invariant_lowering" in result.translator_ir.lowering_rules
    # Carried vars are ``∀``-bound inside the goal conjuncts — they must
    # not leak into free identifiers or IR binders.
    assert set(result.identifiers) == {"n", "arr"}
    binder_names = {
        binder.mumei_name for binder in result.translator_ir.binders
    }
    assert "sum" not in binder_names
    assert "i" not in binder_names
    assert vc.carried_vars == ["sum", "i"]
    assert vc.invariant_base == "0 ≥ 0 ∧ 0 ≤ n ∧ 0 ≥ 0"
    # Post-state substitution is simultaneous: the `i ↦ i + 1` image must
    # not rewrite `arr[i]` inside the `sum ↦ sum + arr[i]` image.
    assert "( sum + arr.get! i.toNat ) ≥ 0" in vc.invariant_after
    assert "( i + 1 ) ≥ 0" in vc.invariant_after
    assert vc.decreases == "n - i"
    assert vc.decreases_after == "n - ( i + 1 )"
    assert vc.tail == "sum"
    assert "arr" in result.array_identifiers


def test_translate_body_while_loop_sequential_assign_env():
    # Rebinds inside the loop body apply sequentially: `b = a * 2` reads
    # the post-image of `a` (i.e. `b + 1`), not the incoming `a`.
    result = expr_translator.translate_body(
        "{ let a = x; let b = y; while i < n "
        "invariant: a >= 0 && b >= 0 { a = b + 1; b = a * 2 }; b }"
    )
    assert result.is_partial is False
    vc = result.loop_vc
    assert vc is not None
    assert vc.invariant_after == "( b + 1 ) ≥ 0 ∧ ( ( b + 1 ) * 2 ) ≥ 0"
    assert vc.invariant_base == "x ≥ 0 ∧ y ≥ 0"
    assert vc.tail == "b"


def test_translate_body_while_loop_without_decreases():
    result = expr_translator.translate_body(
        "{ let i = 0; while i < n invariant: i >= 0 && i <= n "
        "{ i = i + 1 }; i }"
    )
    assert result.is_partial is False
    vc = result.loop_vc
    assert vc is not None
    assert vc.decreases is None
    assert vc.decreases_after is None
    assert vc.cond == "i < n"


def test_translate_body_while_loop_len_on_array_across_pieces():
    # ``len(arr)`` in the condition/invariant only knows ``arr`` is
    # List-typed via ``arr[j]`` in a sibling piece — the loop-level
    # array-name scan must reach each piece's emission.
    result = expr_translator.translate_body(
        "{ let i = 0; while i < len(arr) "
        "invariant: forall(j, 0, i, arr[j] >= 0) && i <= len(arr) "
        "{ i = i + 1 }; i }"
    )
    assert result.is_partial is False
    vc = result.loop_vc
    assert vc is not None
    assert vc.cond == "i < ((arr.length : Int))"
    assert "(mumei_len arr)" not in vc.invariant
    assert "arr" in result.array_identifiers


def test_translate_body_while_loop_externally_bound_carried_stays_param():
    # A carried var without a pre-loop ``let`` is an incoming parameter:
    # the base conjunct reads on that entry value, so it must remain in
    # identifiers (the conjuncts still ∀-bind the loop's own name).
    result = expr_translator.translate_body(
        "{ while i < n invariant: i <= n { i = i + 1 }; i }"
    )
    assert result.is_partial is False
    assert result.identifiers == ["i", "n"]
    vc = result.loop_vc
    assert vc is not None
    assert vc.invariant_base == "i ≤ n"


@pytest.mark.parametrize(
    ("mumei_type", "expected"),
    [
        ("i64", "Int"),
        ("u64", "Nat"),
        ("f64", "Float"),
        ("bool", "Bool"),
        ("string", "String"),
        ("str", "String"),
        ("field", "Int"),
        ("predicate<i64>", "Int → Prop"),
        # The certificate's two array spellings both denote ``List <t>``.
        ("[i64]", "List Int"),
        ("array<i64>", "List Int"),
        ("[bool]", "List Bool"),
        ("array<array<i64>>", "List (List Int)"),
        ("[[i64]]", "List (List Int)"),
        # Unmapped / malformed declared types yield ``None`` — callers
        # keep their default typing rather than interpolating junk.
        ("", None),
        ("struct Foo", None),
        ("[unknown_t]", None),
        ("[i64", None),
    ],
)
def test_declared_lean_type_maps_certificate_types(mumei_type, expected):
    assert expr_translator.declared_lean_type(mumei_type) == expected


@pytest.mark.parametrize(
    "source",
    [
        # A `while` must be the second-to-last segment — a loop mid
        # sequence stays partial.
        "{ while i < n invariant: i <= n { i = i + 1 }; let z = 1; z }",
        # `invariant:` is mandatory for the VC shape.
        "{ while i < n { i = i + 1 }; i }",
        # A nested while in the loop body is not a scalar rebind.
        "{ let i = 0; while i < n invariant: i <= n "
        "{ while j < n invariant: j <= n { j = j + 1 }; i = i + 1 }; i }",
        # Non-scalar-assign targets (array elements) are out of scope.
        "{ let i = 0; while i < n invariant: i <= n { arr[i] = 0 }; i }",
        # A loop with no trailing value expression has no `result` to
        # discharge `ensures` with.
        "{ let i = 0; while i < n invariant: i <= n { i = i + 1 } }",
        # Malformed head: `{` inside the condition.
        "{ let i = 0; while i < { n } invariant: i <= n { i = i + 1 }; i }",
    ],
)
def test_translate_body_keeps_while_loop_edge_cases_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert (
        result.translator_ir is None
        or "while_loop_invariant_lowering"
        not in result.translator_ir.lowering_rules
    )


@pytest.mark.parametrize(
    "source",
    [
        # A block ending in a binding has no value.
        "{ let owned = buf; }",
        "{ let owned = buf; let n = len(buf) }",
        # A bound name rebound inside the tail must not be substituted.
        "{ let n = len(buf); forall(n, 0, m, arr[n] >= 0) }",
        "{ let n = len(buf); let n = n + 1 in n }",
        # A bound name used in call position cannot be substituted safely.
        "{ let f = len; f(buf) }",
        # `==` is not a `let` binding.
        "{ let owned == buf; owned }",
        # Non-let/non-perform statements in the prefix stay partial.
        "{ let owned = buf; while i < n { i = i + 1 }; owned }",
    ],
)
def test_translate_body_keeps_unsupported_statement_sequences_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert (
        result.translator_ir is None
        or "let_statement_lowering" not in result.translator_ir.lowering_rules
    )


def test_normalize_body_source_strips_perform_prefix():
    assert (
        expr_translator.normalize_body_source(
            "{ perform Vault.check; perform Vault.update; balance - amount }"
        )
        == "balance - amount"
    )
    assert (
        expr_translator.normalize_body_source('{ perform Log.append; "ok" }')
        == '"ok"'
    )
    # Non-perform/non-let statement blocks keep their raw source.
    assert (
        expr_translator.normalize_body_source("{ while i < n { i }; i }")
        == "{ while i < n { i }; i }"
    )
    perform_string = '{ perform Log.append; "ok" }'
    assert (
        expr_translator.infer_body_result_type(
            perform_string, expr_translator.translate_body(perform_string)
        )
        == "String"
    )
    # Let bindings substitute into the tail before normalizing.
    assert (
        expr_translator.normalize_body_source("{ let owned = buf; len(owned) }")
        == "len ( buf )"
    )
    let_string = '{ let msg = "ok"; msg }'
    assert (
        expr_translator.infer_body_result_type(
            let_string, expr_translator.translate_body(let_string)
        )
        == "String"
    )


@pytest.mark.parametrize(
    "source",
    [
        "{ while n > 0 { n } }",
        "{ loop { n } }",
        "{ return n }",
        "{ for i in xs { i } }",
        "while n > 0 { n }",
        "{ if n > 0 { while n > 0 { n } } else { n } }",
    ],
)
def test_translate_body_rejects_statement_only_blocks(source):
    # A trailing statement has no `;`, so the block shape alone cannot tell
    # it from an expression; the statement keyword does.
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert expr_translator.STATEMENT_BLOCK_REASON in result.unsupported_reasons, source
    assert "while" not in result.identifiers and "return" not in result.identifiers


@pytest.mark.parametrize(
    ("source", "expected_type"),
    [
        ('{ if x == 0 { "a" } else { "b" } }', "String"),
        ("{ if x > 0 { [x] } else { [0] } }", "List Int"),
        ("{ if x > 0 { true } else { false } }", "Prop"),
        ("{ if x > 0 { x } else { 0 } }", "Int"),
        ('if x == 0 then "a" else "b"', "String"),
        ("if x > 0 then x + 1 else 0", "Int"),
    ],
)
def test_translate_body_unifies_conditional_branch_types(source, expected_type):
    result = expr_translator.translate_body(source)
    assert result.is_partial is False, source
    assert result.result_type == expected_type
    assert expr_translator.infer_body_result_type(source, result) == expected_type


@pytest.mark.parametrize(
    "source",
    [
        '{ if x == 0 { "a" } else { 0 } }',
        "{ if x > 0 { [x] } else { x } }",
        'if x == 0 then true else "b"',
    ],
)
def test_translate_body_marks_conditional_with_mismatched_branches_partial(source):
    result = expr_translator.translate_body(source)
    assert result.is_partial is True, source
    assert expr_translator.CONDITIONAL_BRANCH_TYPE_REASON in result.unsupported_reasons
    assert result.translator_ir is not None
    assert result.translator_ir.sort == "manual_lemma_required"
    assert result.result_type is None


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        # 2-link ordering chains across operator combinations
        ("0 <= x < 10", "( 0 ≤ x ∧ x < 10 )"),
        ("a < b < c", "( a < b ∧ b < c )"),
        ("a < b <= c", "( a < b ∧ b ≤ c )"),
        ("a <= b <= c", "( a ≤ b ∧ b ≤ c )"),
        ("a > b > c", "( a > b ∧ b > c )"),
        ("a >= b > c", "( a ≥ b ∧ b > c )"),
        ("a >= b >= c", "( a ≥ b ∧ b ≥ c )"),
        ("a < b > c", "( a < b ∧ b > c )"),
        ("a >= b <= c", "( a ≥ b ∧ b ≤ c )"),
        # 3-link and 4-link chains: left-associative to match Mumei Core
        ("a < b <= c < d", "( ( a < b ∧ b ≤ c ) ∧ c < d )"),
        (
            "0 <= x <= y <= z <= 100",
            "( ( ( 0 ≤ x ∧ x ≤ y ) ∧ y ≤ z ) ∧ z ≤ 100 )",
        ),
        # Equality chains (2-link and 3-link)
        ("a == b == c", "( a = b ∧ b = c )"),
        ("a == b != c", "( a = b ∧ b ≠ c )"),
        ("a != b != c", "( a ≠ b ∧ b ≠ c )"),
        ("a == b == c == d", "( ( a = b ∧ b = c ) ∧ c = d )"),
        # Arithmetic and compound middle / boundary operands
        ("0 <= x + 1 < n - 1", "( 0 ≤ x + 1 ∧ x + 1 < n - 1 )"),
        ("-10 <= x * 2 <= 10", "( - 10 ≤ x * 2 ∧ x * 2 ≤ 10 )"),
        (
            "0 <= (x + y) * 2 < max(a, b)",
            "( 0 ≤ ( x + y ) * 2 ∧ ( x + y ) * 2 < (max a b) )",
        ),
        ("0 <= abs(x) < 10", "( 0 ≤ (mumei_abs x) ∧ (mumei_abs x) < 10 )"),
        ("0 <= result < 10", "( 0 ≤ result ∧ result < 10 )"),
        # Logical connectives, implications, negation, equality over ordering chain
        ("0 <= x < 10 && y > 0", "( 0 ≤ x ∧ x < 10 ) ∧ y > 0"),
        ("y > 0 && 0 <= x < 10", "y > 0 ∧ ( 0 ≤ x ∧ x < 10 )"),
        ("0 <= x < 10 || y == 0", "( 0 ≤ x ∧ x < 10 ) ∨ y = 0"),
        ("0 <= x < 10 => result >= 0", "( 0 ≤ x ∧ x < 10 ) → result ≥ 0"),
        (
            "0 <= x < 10 => 0 <= y < 10 => result >= 0",
            "( ( 0 ≤ x ∧ x < 10 ) → ( 0 ≤ y ∧ y < 10 ) ) → result ≥ 0",
        ),
        ("!(0 <= x < 10)", "¬ ( ( 0 ≤ x ∧ x < 10 ) )"),
        ("result == 0 <= x < n", "result = ( 0 ≤ x ∧ x < n )"),
        ("0 <= x < n == result", "( 0 ≤ x ∧ x < n ) = result"),
        # Quantifiers and inline if-then-else
        (
            "forall(i, 0, n, 0 <= arr[i] < 10)",
            "(∀ i : Int, 0 ≤ i → i < n → ( 0 ≤ arr.get! i.toNat ∧ arr.get! i.toNat < 10 ))",
        ),
        (
            "forall x: 0 <= x < 10 => x >= 0",
            "(∀ x : Int, ( 0 ≤ x ∧ x < 10 ) → x ≥ 0)",
        ),
        (
            "if 0 <= x < 10 then x else 0",
            "if ( 0 ≤ x ∧ x < 10 ) then x else 0",
        ),
    ],
)
def test_chained_comparison_lowers_to_left_associative_conjunction(source, expected):
    result = translate_contract(source)
    assert result.lean_expr == expected
    assert result.is_partial is False


def test_chained_comparison_with_array_index_and_len():
    result = translate_contract("0 <= arr[i] < len(arr)")
    assert result.lean_expr == "( 0 ≤ arr.get! i.toNat ∧ arr.get! i.toNat < ((arr.length : Int)) )"
    assert result.array_identifiers == ["arr"]
    assert "i" in result.identifiers
    assert result.is_partial is False


def test_chained_comparison_in_body_conditional():
    result = translate_body("{ if 0 <= x < 10 { x } else { 0 } }")
    assert result.lean_expr == "if ( 0 ≤ x ∧ x < 10 ) then x else 0"
    assert result.identifiers == ["x"]
    assert result.is_partial is False


def test_chained_equality_with_let_bound_comparison_in_body():
    result = translate_body("{ let c = x < y; if a == c == b { 1 } else { 0 } }")
    assert result.lean_expr == "if ( a = ( x < y ) ∧ ( x < y ) = b ) then 1 else 0"
    assert result.is_partial is False


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("x >= 0 && x < 10", "x ≥ 0 ∧ x < 10"),
        ("a < b && c < d && e < f", "a < b ∧ c < d ∧ e < f"),
        ("(false == false) == false", "( False = False ) = False"),
        ("(a < b) == c", "( a < b ) = c"),
    ],
)
def test_non_chained_comparisons_are_unchanged(source, expected):
    result = translate_contract(source)
    assert result.lean_expr == expected
    assert result.is_partial is False


@pytest.mark.parametrize(
    "source",
    [
        "a < < b",
        "< a < b",
        "a < b <",
        "a == b < c == d",
        "a == 0 <= x < 10 == b",
        "(0 <= x < 10",
    ],
)
def test_malformed_or_mixed_nested_chains_do_not_lower_outer_chain(source):
    result = translate_contract(source)
    if source == "a == 0 <= x < 10 == b":
        # The inner ordering chain lowers, but the outer equality chain stays
        # unlowered (two top-level `=`) so Lean/correspondence fails closed.
        assert result.lean_expr.count(" = ") == 2
    else:
        assert "∧" not in result.lean_expr


def test_chained_comparison_expansion_cap_marks_partial(monkeypatch):
    import expr_translator

    monkeypatch.setattr(expr_translator, "_MAX_CHAIN_EXPANSION_TOKENS", 4)
    result = translate_contract("0 <= x < 10")
    assert result.is_partial is True
    assert "∧" not in result.lean_expr
