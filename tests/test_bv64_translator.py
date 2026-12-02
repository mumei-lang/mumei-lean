"""Offline tests for the BV(64) scalar escalation translation slice."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from bv64_translator import render_bv64_theorem, translate_bv64_scalar


class _Atom:
    def __init__(self, name, requires, ensures, body=""):
        self.name = name
        self.raw_requires = requires
        self.raw_ensures = ensures
        self.body_expr = body


def test_signed_comparisons_use_bitvec_slt_not_infix():
    lean, ids, err = translate_bv64_scalar("x < 100")
    assert err is None
    # Infix `<` on BitVec is UNSIGNED; signed i64 semantics require BitVec.slt.
    assert "BitVec.slt" in lean
    assert "<" not in lean.replace("BitVec.slt", "").replace("<<<", "")


def test_bitwise_operators_map_to_bitvec_infix():
    lean, ids, err = translate_bv64_scalar("(x & 1) == 1")
    assert err is None
    assert "&&&" in lean
    lean2, _, err2 = translate_bv64_scalar("(x | y) ^ z == 0")
    assert err2 is None
    assert "|||" in lean2 and "^^^" in lean2


def test_precedence_matches_mumei_parser():
    # & binds tighter than ^, which binds tighter than | (mumei ordering);
    # all bind tighter than comparisons.
    lean, _, err = translate_bv64_scalar("x | y ^ z & w == 0")
    assert err is None
    assert lean == "((x ||| (y ^^^ (z &&& w))) = 0)", lean


def test_shift_literal_amount_supported():
    lean, _, err = translate_bv64_scalar("x << 3 == y")
    assert err is None
    assert "<<< 3" in lean


def test_rightshift_renders_arithmetic_sshiftright():
    # mumei lowers `>>` to bvashr for signed operands; the rendering must be
    # the arithmetic shift, never the logical infix (probe-verified: bv_decide
    # rejects sign-preservation for logical shift with a counterexample).
    lean, _, err = translate_bv64_scalar("x >> 2 == 1")
    assert err is None
    assert "BitVec.sshiftRight'" in lean
    assert ">>>" not in lean


def test_rightshift_variable_amount_supported():
    lean, ids, err = translate_bv64_scalar("x >> n == y")
    assert err is None
    assert "BitVec.sshiftRight' x (n : BitVec 64)" in lean
    assert "n" in ids


def test_signed_division_modulo_rendered_via_sdiv_srem():
    lean, _, err = translate_bv64_scalar("x / y == 1")
    assert err is None
    assert "BitVec.sdiv" in lean
    lean2, _, err2 = translate_bv64_scalar("x % y == 1")
    assert err2 is None
    assert "BitVec.srem" in lean2


def test_variable_shift_amount_supported():
    lean, _, err = translate_bv64_scalar("x << n == y")
    assert err is None
    assert "<<< n" in lean


def test_function_calls_arrays_strings_quantifiers_rejected():
    for src in ("f(x) == 1", "forall x: x > 0", 's == "abc"'):
        lean, _, err = translate_bv64_scalar(src)
        assert lean is None
        assert err is not None


def test_chained_comparison_rejected_conservatively():
    lean, _, err = translate_bv64_scalar("a < b < c")
    assert lean is None
    assert err is not None


def test_render_theorem_full_shape():
    atom = _Atom("bw_even", "x >= 0 && x < 100", "(result & 1) == 0", "{ x + x }")
    out = render_bv64_theorem(atom)
    assert out is not None
    assert "theorem bw_even_correct" in out
    assert "(result x : BitVec 64)" in out
    assert "result = (x + x)" in out
    assert "bv_decide" in out


def test_render_theorem_skips_outside_slice():
    atom = _Atom("bw_div", "x > 0", "result == x ** 2", "{ x ** 2 }")
    assert render_bv64_theorem(atom) is None


def test_render_theorem_no_result_body():
    atom = _Atom("bw_swap", "(x & y) == (y & x)", "(x ^ 0) == x")
    out = render_bv64_theorem(atom)
    assert out is not None
    assert "bv_decide" in out


def test_equality_operators():
    lean, _, err = translate_bv64_scalar("x != y")
    assert err is None
    assert "≠" in lean


def test_ingest_encoding_field_defaults_and_parse():
    from ingest_cert import collect_unknown_atoms

    cert = {
        "atoms": [
            {"name": "plain", "z3_check_result": "unknown", "requires": "", "ensures": ""},
            {"name": "bvcase", "z3_check_result": "unknown", "encoding": "bv64", "requires": "", "ensures": ""},
        ]
    }
    atoms = collect_unknown_atoms(cert)
    by_name = {a.name: a for a in atoms}
    assert by_name["plain"].encoding == "int"
    assert by_name["bvcase"].encoding == "bv64"


def test_render_theorem_dispatches_bv64():
    from ingest_cert import IngestedAtom, render_theorem

    base = dict(
        module_key="mod.mm",
        name="bw",
        requires_translation="",
        ensures_translation="",
        raw_requires="x >= 0",
        raw_ensures="result > x",
        body_summary="",
        body_expr="{ x + 1 }",
        body_translation=None,
        z3_check_result="unknown",
        z3_result_class="unknown",
        status="unknown",
        escalation_reason="z3_unknown",
        unknown_obligation_domain="",
        logic_fragment_tag="",
        logic_fragment_tags=[],
        proof_hash="",
        translator_version="",
        bridge_lemma_hash="",
        binder_mapping={},
        manual_lemma_reason=None,
        translator_ir={},
    )
    bv = IngestedAtom(encoding="bv64", **base)
    out = render_theorem(bv)
    assert "BitVec 64" in out
    assert "bv_decide" in out
    bad = IngestedAtom(encoding="bv64", **{**base, "raw_ensures": "result == x ** 2", "body_expr": "{ x ** 2 }"})
    assert render_theorem(bad) == ""


def test_render_theorem_skips_result_without_body():
    atom = _Atom("bw_nobody", "x >= 0", "result > x")
    assert render_bv64_theorem(atom) is None
