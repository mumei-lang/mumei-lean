from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

import expr_translator
import pytest

import profile_boundary_audit as audit
from expr_translator import BRIDGE_LEMMA_HASH, TRANSLATOR_VERSION

ROOT = Path(__file__).resolve().parents[1]
PROFILES = (audit.ARITHMETIC, audit.INDEXING, audit.STATE)


@pytest.fixture(scope="module")
def report():
    return audit.build_report()


def _entries(report):
    return {
        shape["id"]: shape
        for profile in report["profiles"].values()
        for shape in profile["shapes"]
    }


def _classify(source, profile=audit.ARITHMETIC, role="contract", encoding="int"):
    return audit.audit_shape(audit.Shape(profile, "probe", source, role, encoding))


def test_committed_report_is_current_and_deterministic():
    rendered = audit.render_report()
    assert rendered == audit.render_report()
    assert audit.REPORT_PATH.read_text(encoding="utf-8") == rendered


def test_report_pins_current_translator_contract(report):
    assert report["translator_version"] == TRANSLATOR_VERSION
    assert report["bridge_lemma_hash"] == BRIDGE_LEMMA_HASH
    assert report["default_status"] == "unsupported"
    assert report["affects_promotion"] is False
    assert set(report["profiles"]) == set(PROFILES)
    assert len(_entries(report)) == len(audit.SHAPES)
    for profile in report["profiles"].values():
        assert all(profile["summary"].values())


EXPECTED = {
    "supported": {
        "signed_comparison",
        "chained_comparison",
        "min_max",
        "bv64_wrapping_arithmetic",
        "bv64_signed_comparison",
        "bv64_bitwise",
        "bv64_shift",
        "index_bounds_predicate",
        "pre_post_relation",
        "conditional_body",
    },
    "semantic_gap": {
        "add_sub": ["i64_no_overflow"],
        "mul": ["i64_no_overflow"],
        "abs": ["i64_no_overflow"],
        "bv64_division": ["divisor_nonzero_and_not_min_div_neg_one"],
        "bv64_remainder": ["divisor_nonzero_and_not_min_div_neg_one"],
        "bv64_variable_shift": ["shift_amount_in_range"],
        "bounded_forall_array": ["array_index_in_bounds"],
        "bounded_exists_array": ["array_index_in_bounds"],
        "direct_index": ["array_index_in_bounds"],
        "indexed_length": ["array_index_in_bounds"],
        "scalar_length": ["length_is_unconstrained_int"],
        "old_value": ["i64_no_overflow", "old_value_is_free_variable"],
        "let_body": ["i64_no_overflow"],
        "perform_body": ["effect_order_not_checked", "i64_no_overflow"],
        "guard_trace": ["trace_extraction_not_checked"],
        "access_control_trace": ["trace_extraction_not_checked"],
        "cei_trace": ["trace_extraction_not_checked"],
    },
    "unsupported": {
        "abs_compound_argument",
        "exists_disjunctive_body",
        "division",
        "remainder",
        "bitwise",
        "shift",
        "literal_out_of_range",
        "unknown_call",
        "bv64_call",
        "midpoint_division",
        "result_index",
        "nested_array_index",
        "array_store",
        "guard_trace_unknown_op",
        "match_body",
        "assignment_body",
        "channel_send",
    },
}


def test_every_shape_has_the_reviewed_classification(report):
    entries = _entries(report)
    by_status = {
        status: {name for name, entry in entries.items() if entry["status"] == status}
        for status in EXPECTED
    }
    assert by_status == {status: set(names) for status, names in EXPECTED.items()}
    for name, assumptions in EXPECTED["semantic_gap"].items():
        assert entries[name]["assumptions"] == assumptions, name


def test_status_matches_evidence(report):
    for name, entry in _entries(report).items():
        if entry["status"] == "unsupported":
            assert entry["unsupported_reasons"] and not entry["assumptions"], name
        else:
            assert entry["lean"] and not entry["unsupported_reasons"], name
            assert bool(entry["assumptions"]) == (entry["status"] == "semantic_gap"), name
        assert set(entry["assumptions"]) <= set(report["assumptions"]), name


@pytest.mark.parametrize(
    ("source", "kwargs", "reason"),
    [
        ("a / b > 0", {}, "division_operator_differs_from_lean_int"),
        ("a % 2 == 0", {}, "division_operator_differs_from_lean_int"),
        ("a ** 2 > 0", {}, "malformed_expression"),
        ("a b > 0", {}, "malformed_expression"),
        ("a > 0 &&", {}, "malformed_expression"),
        ("a + + b > 0", {}, "malformed_expression"),
        ("(a > 0", {}, "malformed_expression"),
        ("a > 0)", {}, "malformed_expression"),
        ("()", {}, "malformed_expression"),
        ("(a) (b)", {}, "malformed_expression"),
        ("a > (b +)", {}, "malformed_expression"),
        ("result == abs(a - b)", {}, "compound_call_argument_not_parenthesized"),
        ("result == max(a, b - 1)", {}, "compound_call_argument_not_parenthesized"),
        ("result == min(-a, b)", {}, "compound_call_argument_not_parenthesized"),
        ("result == abs((a) - (b))", {}, "compound_call_argument_not_parenthesized"),
        ("result == abs(abs(a) - b)", {}, "compound_call_argument_not_parenthesized"),
        (
            "exists(i, 0, n, i > 1 => i > x)",
            {"profile": audit.INDEXING},
            "exists_body_escapes_range",
        ),
        ("a < b == true", {}, "mixed_comparison_precedence"),
        ("a == b < c == d", {}, "mixed_comparison_precedence"),
        (
            "{ if a > 0 { 1 } else { 2 } + 3 }",
            {"profile": audit.STATE, "role": "body"},
            "conditional_inside_expression",
        ),
        (
            "{ 3 + if a > 0 { 1 } else { 2 } }",
            {"profile": audit.STATE, "role": "body"},
            "conditional_inside_expression",
        ),
        ("{ a + }", {"profile": audit.STATE, "role": "body"}, "malformed_expression"),
        ("a > 1.5", {}, None),
        ('a == "x"', {}, None),
        ("!a", {}, "unparenthesized_negation"),
        ("arr[0] > 0", {}, "unaudited_operator:["),
        ("arr[i][j] > 0", {"profile": audit.INDEXING}, "unaudited_index_base"),
        ("p.x > 0", {}, "unaudited_token:UNK:."),
        ("a > 0;", {}, "unaudited_token:UNK:;"),
        ("{ x = 1; x }", {"profile": audit.STATE, "role": "body"}, "unaudited_operator:="),
        ("{ while x > 0 { x }; x }", {"profile": audit.STATE, "role": "body"}, None),
        ("a > 0", {"profile": "unreviewed"}, "unknown_profile"),
        ("a ** 2 > 0", {"encoding": "bv64"}, None),
    ],
)
def test_unlisted_constructs_fail_closed(source, kwargs, reason):
    entry = _classify(source, **kwargs)
    assert entry["status"] == "unsupported", entry
    assert entry["unsupported_reasons"]
    if reason:
        assert reason in entry["unsupported_reasons"]


@pytest.mark.parametrize(
    ("source", "profile"),
    [
        ("result == abs((a - b))", audit.ARITHMETIC),
        ("result == min(a, abs(b))", audit.ARITHMETIC),
        ("a < b && b < c", audit.ARITHMETIC),
        ("(a < b) == (b < c)", audit.ARITHMETIC),
        ("exists(i, 0, n, (i == x || x == 0))", audit.INDEXING),
        ("forall(i, 0, n, i > 1 || i == 0)", audit.INDEXING),
    ],
)
def test_parenthesised_or_unambiguous_forms_are_not_rejected(source, profile):
    assert _classify(source, profile=profile)["status"] != "unsupported"


def test_unknown_trace_kind_fails_closed():
    entry = audit.audit_shape(
        audit.Shape(audit.STATE, "probe", "lock", "trace", trace_kind="other")
    )
    assert entry["status"] == "unsupported"
    assert entry["unsupported_reasons"] == ["unknown_trace_kind"]


@pytest.mark.parametrize(
    ("shape_id", "constant"),
    [
        ("guard_trace", "SMART_CONTRACT_GUARD_TRACE_LOWERING"),
        ("access_control_trace", "SMART_CONTRACT_ACCESS_CONTROL_LOWERING"),
        ("cei_trace", "SMART_CONTRACT_CEI_LOWERING"),
    ],
)
def test_trace_lowering_rules_come_from_the_translator(monkeypatch, shape_id, constant):
    monkeypatch.setattr(expr_translator, constant, "renamed_lowering")
    shape = next(shape for shape in audit.SHAPES if shape.shape_id == shape_id)
    assert audit.audit_shape(shape)["lowering_rules"] == ["renamed_lowering"]


@pytest.mark.parametrize(
    ("source", "status"),
    [
        ("result == a << 0", "supported"),
        ("result == a >> 63", "supported"),
        ("result == a << (1)", "supported"),
        ("result == (a << 1) >> 2", "supported"),
        ("result == a << 64", "semantic_gap"),
        ("result == a << -1", "semantic_gap"),
        ("result == a >> b", "semantic_gap"),
        ("result == a << 1 + b", "semantic_gap"),
        ("result == (a << 1) >> b", "semantic_gap"),
    ],
)
def test_shift_range_is_assumed_only_for_unbounded_amounts(source, status):
    entry = _classify(source, encoding="bv64")
    assert entry["status"] == status
    expected = [] if status == "supported" else ["shift_amount_in_range"]
    assert entry["assumptions"] == expected


def test_add_sub_overflow_gap_is_reported_without_a_translator_note(report):
    entry = _entries(report)["add_sub"]
    assert entry["translator_semantic_gap_notes"] == []
    assert entry["assumptions"] == ["i64_no_overflow"]


def test_bridge_lemma_declarations_are_not_overstated(report):
    lemmas = report["bridge_lemmas"]
    assert lemmas["mumei_implication_bridge"]["declared_in"] is None
    overflow = lemmas["mumei_i64_overflow_bridge"]
    assert overflow["declared_in"] == "MumeiLean/Basic.lean"
    assert "no translator correspondence obligation" in overflow["note"]


def test_kernel_witnesses_exist():
    source = (ROOT / "MumeiLean" / "ProfileBoundary.lean").read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|admit|axiom)\b", source)
    declared = set(re.findall(r"^theorem (\w+)", source, re.MULTILINE))
    witnesses = [item["kernel_witness"] for item in audit.ASSUMPTIONS.values()]
    for item in audit.UNSUPPORTED_REASONS.values():
        witnesses.extend(item["kernel_witnesses"])
    referenced = {name.rsplit(".", 1)[1] for name in witnesses if name}
    assert referenced == declared


def test_check_mode_fails_on_drift(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(audit, "ROOT", tmp_path)
    monkeypatch.setattr(audit, "REPORT_PATH", tmp_path / "report.json")
    monkeypatch.setattr(audit, "render_report", lambda: "{}\n")
    assert audit.main(["--check"]) == 1
    assert "stale" in capsys.readouterr().err
    assert audit.main(["--write"]) == 0
    assert audit.main(["--check"]) == 0


def test_cli_prints_the_report():
    result = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "profile_boundary_audit.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert json.loads(result.stdout)["schema"] == audit.SCHEMA

def test_cli_rejects_unknown_arguments(capsys):
    assert audit.main(["--writ"]) == 2
    assert "usage:" in capsys.readouterr().err


def _elaboration_source(report):
    lines = [
        "import MumeiLean.Basic",
        "import MumeiLean.SmartContract",
        "",
        "open MumeiLean MumeiLean.SmartContract",
        "",
    ]
    for name, entry in _entries(report).items():
        if entry["status"] == "unsupported":
            continue
        if entry["role"] == "trace":
            lines.append(entry["lean"])
            continue
        source = entry["source"]
        arrays = set(re.findall(r"\b(\w+)\[", source))
        names = set(re.findall(r"\b[A-Za-z_]\w*\b", entry["lean"]))
        names &= set(re.findall(r"\b[A-Za-z_]\w*\b", source)) | {"result", "old_balance"}
        names -= {"abs", "min", "max", "forall", "exists", "len", "old", "if", "else"}
        names -= {"let", "perform", "Vault", "check", "next"}
        names -= set(re.findall(r"(?:forall|exists)\((\w+)", source))
        scalar = "BitVec 64" if entry["encoding"] == "bv64" else "Int"
        binders = " ".join(
            f"({item} : {'List Int' if item in arrays else scalar})"
            for item in sorted(names)
        )
        result_type = "Int" if entry["role"] == "body" else "Prop"
        lines.append(f"noncomputable def probe_{name} {binders} : {result_type} :=")
        lines.append(f"  {entry['lean']}")
    return "\n".join(lines) + "\n"


@pytest.mark.lake_available
def test_translated_shapes_and_witnesses_elaborate(lake_available, report, tmp_path):
    probe = tmp_path / "ProfileBoundaryProbe.lean"
    probe.write_text(_elaboration_source(report), encoding="utf-8")
    modules = ["MumeiLean.ProfileBoundary", "MumeiLean.SmartContract"]
    for args in (["build", *modules], ["env", "lean", str(probe)]):
        result = subprocess.run(
            ["lake", *args], cwd=ROOT, capture_output=True, text=True, timeout=900
        )
        diagnostics = result.stdout + result.stderr
        assert result.returncode == 0, diagnostics
        assert "sorry" not in diagnostics
