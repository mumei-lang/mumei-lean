"""Deterministic translator boundary audit for high-value profiles.

Runs the production translators over a fixed set of contract shapes and
classifies each one, fail-closed:

* ``supported``     - translates, and no divergence from source semantics is
  identified beyond ``trusted_assumptions``.
* ``semantic_gap``  - translates, but agrees with the source only under the
  listed assumptions, which the generated theorem does not enforce.
* ``unsupported``   - partial or no translation, a Lean operator that differs
  from the source operator, or a construct outside the audited allowlist.

``encoding`` is mumei's proof encoding: ``int`` (the default, unbounded
integers on both the Z3 and Lean side) or ``bv64`` (two's complement).

The report is audit metadata. It does not prove translator correctness and it
takes no part in ``lean_verified`` promotion.

    python scripts/profile_boundary_audit.py            # print the report
    python scripts/profile_boundary_audit.py --write    # refresh the inventory
    python scripts/profile_boundary_audit.py --check    # fail on drift
"""
from __future__ import annotations

import contextlib
import io
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

from bv64_translator import _pratt_parse, translate_bv64_scalar
from expr_translator import (
    BRIDGE_LEMMA_HASH,
    TRANSLATOR_VERSION,
    _tokenize,
    normalize_access_control_translator_ir,
    normalize_cei_translator_ir,
    normalize_guard_trace_translator_ir,
    render_access_control_theorem,
    render_cei_theorem,
    render_guard_trace_theorem,
    translate_body,
    translate_contract,
)

ROOT = Path(__file__).resolve().parents[1]
REPORT_PATH = ROOT / "inventory" / "translator-profile-boundary.v1.json"
SCHEMA = "mumei.translator-profile-boundary/v1"

SUPPORTED = "supported"
SEMANTIC_GAP = "semantic_gap"
UNSUPPORTED = "unsupported"

ARITHMETIC = "bounded_integer_arithmetic"
INDEXING = "boundary_and_array_index"
STATE = "state_transition"

_WITNESS = "MumeiLean.ProfileBoundary."

ASSUMPTIONS: Dict[str, Dict[str, Optional[str]]] = {
    "i64_no_overflow": {
        "description": "No intermediate value leaves the i64 range: compiled i64 "
        "arithmetic wraps in two's complement, while the int encoding (Z3 and "
        "Lean Int) is unbounded and the theorem carries no mumei_i64_in_range "
        "hypothesis. mumei checks this only under --check-i64-overflow.",
        "kernel_witness": _WITNESS + "int_add_leaves_i64_range",
    },
    "shift_amount_in_range": {
        "description": "Every shift amount is in 0..64. Source verification "
        "requires it; the theorem carries no such hypothesis.",
        "kernel_witness": _WITNESS + "bitvec_overshift",
    },
    "divisor_nonzero_and_not_min_div_neg_one": {
        "description": "The divisor is nonzero and the pair is not i64::MIN / -1. "
        "Source verification rejects both; BitVec.sdiv/srem are total and the "
        "theorem carries neither hypothesis.",
        "kernel_witness": _WITNESS + "bitvec_sdiv_zero",
    },
    "array_index_in_bounds": {
        "description": "Every index satisfies 0 <= i < len. The theorem uses "
        "List.get! with Int.toNat, which is total: a negative index reads "
        "element 0 and an index past the end reads the default value.",
        "kernel_witness": _WITNESS + "negative_index_reads_head",
    },
    "length_is_unconstrained_int": {
        "description": "len(x) of a name that is never indexed lowers to "
        "mumei_len over a free Int; non-negativity and the link to an array "
        "are not stated.",
        "kernel_witness": _WITNESS + "mumei_len_can_be_negative",
    },
    "old_value_is_free_variable": {
        "description": "old(x) lowers to a free binder old_x; its link to the "
        "pre-state is only what the contract itself states.",
        "kernel_witness": None,
    },
    "effect_order_not_checked": {
        "description": "perform statements are dropped from the value theorem; "
        "effect_pre / effect_post are not proved by it.",
        "kernel_witness": None,
    },
    "trace_extraction_not_checked": {
        "description": "Lean checks the finite state machine on the operation "
        "list in translator_ir; that the list matches the source body is not "
        "checked.",
        "kernel_witness": None,
    },
}

UNSUPPORTED_REASONS: Dict[str, Dict[str, Any]] = {
    "compound_call_argument_not_parenthesized": {
        "description": "Arguments of abs, min, max, len and old are emitted "
        "without parentheses: abs(a - b) becomes mumei_abs a - b, which is "
        "(mumei_abs a) - b.",
        "kernel_witnesses": [_WITNESS + "call_argument_regroups"],
    },
    "exists_body_escapes_range": {
        "description": "An exists body is conjoined to the range without "
        "parentheses, so a top-level || or => escapes the range bound.",
        "kernel_witnesses": [_WITNESS + "exists_body_escapes_range"],
    },
    "division_operator_differs_from_lean_int": {
        "description": "mumei's int encoding truncates / and % toward zero and "
        "rejects a zero divisor; the translator emits Lean Int / and %, which "
        "are Euclidean and total.",
        "kernel_witnesses": [
            _WITNESS + "int_div_mod_differ_from_truncation",
            _WITNESS + "int_div_zero",
        ],
    },
}

TRUSTED_ASSUMPTIONS = [
    "The Python translator is not formally verified.",
    "Sources are well typed; this audit is not a type checker.",
    "int-encoding theorems quantify every scalar over all of Lean Int, a "
    "superset of i64.",
    "Every scalar identifier is an i64 and every indexed array holds i64; "
    "u64, f64 and other element types are outside this audit.",
]

_IDENTITY = (
    "restates its own hypothesis or is reflexivity; it discharges no "
    "translator correspondence obligation"
)
_IDENTITY_LEMMAS = frozenset(
    {
        "mumei_i64_base_bridge",
        "mumei_i64_overflow_bridge",
        "mumei_i64_add_overflow_bridge",
        "mumei_array_bounds_bridge",
        "mumei_array_get_bridge",
        "mumei_div_by_zero_bridge",
    }
)


@dataclass(frozen=True)
class Shape:
    profile: str
    shape_id: str
    source: str
    role: str = "contract"  # contract | body | trace
    encoding: str = "int"  # int | bv64
    trace_kind: str = ""


SHAPES: Sequence[Shape] = (
    Shape(ARITHMETIC, "signed_comparison", "a >= 0 && a <= b"),
    Shape(ARITHMETIC, "add_sub", "result == a + b - c"),
    Shape(ARITHMETIC, "mul", "result == a * b"),
    Shape(ARITHMETIC, "abs", "result == abs(a)"),
    Shape(ARITHMETIC, "min_max", "result == min(a, max(b, c))"),
    Shape(ARITHMETIC, "abs_compound_argument", "result == abs(a - b)"),
    Shape(ARITHMETIC, "chained_comparison", "a < b < c"),
    Shape(ARITHMETIC, "division", "b != 0 && result == a / b"),
    Shape(ARITHMETIC, "remainder", "b != 0 && result == a % b"),
    Shape(ARITHMETIC, "bitwise", "result == (a & b)"),
    Shape(ARITHMETIC, "shift", "result == a << 1"),
    Shape(ARITHMETIC, "literal_out_of_range", "a < 9223372036854775808"),
    Shape(ARITHMETIC, "unknown_call", "result == checked_add(a, b)"),
    Shape(ARITHMETIC, "bv64_wrapping_arithmetic", "result == a + b * c", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_signed_comparison", "a >= 0 && a <= b", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_division", "result == a / b", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_remainder", "result == a % b", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_bitwise", "result == ((a & b) | (a ^ b))", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_shift", "result == a << 1", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_variable_shift", "result == a << b", encoding="bv64"),
    Shape(ARITHMETIC, "bv64_call", "result == abs(a)", encoding="bv64"),
    Shape(INDEXING, "index_bounds_predicate", "0 <= i && i < n"),
    Shape(INDEXING, "bounded_forall_array", "forall(i, 0, n, arr[i] >= 0)"),
    Shape(INDEXING, "bounded_exists_array", "exists(i, 0, n, arr[i] == x)"),
    Shape(INDEXING, "exists_disjunctive_body", "exists(i, 0, n, i == x || x == 0)"),
    Shape(INDEXING, "direct_index", "0 <= i && arr[i] >= 0"),
    Shape(INDEXING, "indexed_length", "i < len(arr) && arr[i] >= 0"),
    Shape(INDEXING, "scalar_length", "i < len(buf)"),
    Shape(INDEXING, "midpoint_division", "result == lo + (hi - lo) / 2"),
    Shape(INDEXING, "result_index", "result[0] >= 0"),
    Shape(INDEXING, "nested_array_index", "arr[i][j] >= 0"),
    Shape(INDEXING, "array_store", "{ arr[i] = x; 0 }", role="body"),
    Shape(STATE, "pre_post_relation", "state == 0 => result == 1"),
    Shape(STATE, "old_value", "result == old(balance) - amount"),
    Shape(STATE, "conditional_body", "{ if s == 0 { 1 } else { s } }", role="body"),
    Shape(STATE, "let_body", "{ let next = s + 1; next }", role="body"),
    Shape(STATE, "perform_body", "{ perform Vault.check; balance - amount }", role="body"),
    Shape(STATE, "guard_trace", "lock, externalCall, unlock", "trace", trace_kind="guard_trace"),
    Shape(
        STATE, "access_control_trace", "authCheck, stateWrite", "trace",
        trace_kind="access_control",
    ),
    Shape(STATE, "cei_trace", "effect, interaction", "trace", trace_kind="cei"),
    Shape(
        STATE, "guard_trace_unknown_op", "lock, delegateCall", "trace",
        trace_kind="guard_trace",
    ),
    Shape(STATE, "match_body", "{ match s { 0 => 1, _ => s } }", role="body"),
    Shape(STATE, "assignment_body", "{ balance = balance - amount; balance }", role="body"),
    Shape(STATE, "channel_send", "{ ch <- v }", role="body"),
)

# kind: (IR normalizer, renderer, expected outcome, Lean constructors)
_TRACE_KINDS = {
    "guard_trace": (
        normalize_guard_trace_translator_ir,
        render_guard_trace_theorem,
        "safe",
        frozenset({"lock", "unlock", "externalCall"}),
    ),
    "access_control": (
        normalize_access_control_translator_ir,
        render_access_control_theorem,
        "authorized",
        frozenset({"authCheck", "stateWrite"}),
    ),
    "cei": (
        normalize_cei_translator_ir,
        render_cei_theorem,
        "safe",
        frozenset({"effect", "interaction"}),
    ),
}

_OPERATORS = {
    "(", ")", "&&", "||", "!", "=>", "==>",
    "==", "!=", "<", "<=", ">", ">=", "+", "-", "*",
}
_PROFILE_TOKENS = {
    ARITHMETIC: {"calls": {"abs", "min", "max"}, "operators": {","}, "keywords": set()},
    INDEXING: {
        "calls": {"len", "forall", "exists"},
        "operators": {",", "[", "]"},
        "keywords": {"forall", "exists"},
    },
    STATE: {"calls": {"old"}, "operators": set(), "keywords": set()},
}
_BV64_OPERATORS = {"/", "%", "&", "|", "^", "<<", ">>"}
_BODY_OPERATORS = {"{", "}"}
_BODY_KEYWORDS = {"let", "if", "else"}


_CLOSERS = {")": "(", "]": "[", "}": "{"}


def _is_malformed(tokens: List[tuple], body: bool) -> bool:
    """Ill-formed shapes the translator would otherwise pass through verbatim.

    Contracts are checked as one infix expression. Bodies contain statements,
    so only their brackets and token adjacencies are checked.
    """
    stack: List[str] = []
    expect_operand = True
    previous: tuple = (None, None)
    for kind, text in tokens:
        operand = kind in {"NUM", "BOOL", "ID", "KW"}
        call = text == "(" and previous[0] in {"ID", "KW"}
        if text in _CLOSERS:
            if not stack or stack.pop() != _CLOSERS[text]:
                return True
        elif text in {"(", "[", "{"}:
            stack.append(text)
        if body:
            if kind in {"NUM", "BOOL", "ID"} and previous[0] in {"NUM", "BOOL", "ID"}:
                if previous[1] != "perform":
                    return True
            if previous[0] == "OP" and previous[1] not in {*_CLOSERS, "{"}:
                if text in _CLOSERS or (kind == "OP" and text not in {"(", "-", "!", "{"}):
                    return True
        elif expect_operand:
            if operand:
                expect_operand = False
            elif text not in {"(", "-", "!"}:
                return True
        elif call or (text == "[" and previous[0] is not None):
            expect_operand = True
        elif text not in {")", "]"}:
            if kind != "OP" or text in {"(", "!", "{", "}"}:
                return True
            expect_operand = True
        previous = (kind, text)
    return bool(stack) or (expect_operand and not body)


_ORDERING_COMPARISONS = {"<", "<=", ">", ">="}
_EQUALITY_COMPARISONS = {"==", "!="}
_COMPARISONS = _ORDERING_COMPARISONS | _EQUALITY_COMPARISONS
_CONNECTIVES = {"&&", "||", "=>", "==>", ",", ";", "="}
_VERBATIM_ARGUMENT_CALLS = {"abs", "min", "max", "len", "old"}


def _call_arguments(tokens: List[tuple], opening: int) -> List[List[tuple]]:
    """Top-level comma-separated arguments of the call opened at ``opening``."""
    arguments: List[List[tuple]] = [[]]
    depth = 0
    for token in tokens[opening + 1 :]:
        text = token[1]
        if depth == 0 and text == ")":
            break
        if depth == 0 and text == ",":
            arguments.append([])
            continue
        depth += (text in _CLOSERS.values()) - (text in _CLOSERS)
        arguments[-1].append(token)
    return arguments


def _is_primary(tokens: List[tuple]) -> bool:
    """One token, one parenthesised group, or one call."""
    if len(tokens) == 1:
        return True
    start = 1 if tokens and tokens[0][0] == "ID" else 0
    if len(tokens) <= start or tokens[start][1] != "(":
        return False
    depth = 0
    for index in range(start, len(tokens)):
        depth += (tokens[index][1] == "(") - (tokens[index][1] == ")")
        if depth == 0:
            return index == len(tokens) - 1
    return False


def _has_top_level(tokens: List[tuple], operators: set) -> bool:
    depth = 0
    for _kind, text in tokens:
        depth += (text in _CLOSERS.values()) - (text in _CLOSERS)
        if depth == 0 and text in operators:
            return True
    return False


def _regrouping_reasons(tokens: List[tuple], body: bool) -> set:
    """Shapes whose flat token emission Lean groups differently, or rejects."""
    reasons = set()
    compared: List[Optional[str]] = [None]
    for index, (kind, text) in enumerate(tokens):
        following = tokens[index + 1][1] if index + 1 < len(tokens) else None
        if text in {"(", "[", "{"}:
            compared.append(None)
        elif text in _CLOSERS and len(compared) > 1:
            compared.pop()
        elif text in _CONNECTIVES or kind == "KW":
            compared[-1] = None
        elif text in _COMPARISONS:
            comp_kind = "ordering" if text in _ORDERING_COMPARISONS else "equality"
            if compared[-1] is not None and compared[-1] != comp_kind:
                reasons.add("mixed_comparison_precedence")
                compared[-1] = "mixed"
            elif compared[-1] is None:
                compared[-1] = comp_kind
        if following == "(" and text in _VERBATIM_ARGUMENT_CALLS:
            if not all(map(_is_primary, _call_arguments(tokens, index + 1))):
                reasons.add("compound_call_argument_not_parenthesized")
        if following == "(" and text == "exists":
            arguments = _call_arguments(tokens, index + 1)
            if len(arguments) == 4 and _has_top_level(arguments[3], {"||", "=>", "==>"}):
                reasons.add("exists_body_escapes_range")
        if body:
            previous = tokens[index - 1] if index else (None, None)
            if (text == "if" and previous[0] == "OP" and previous[1] not in {"{", "="}) or (
                text == "}" and following in _COMPARISONS | {"+", "-", "*", "&&", "||"}
            ):
                reasons.add("conditional_inside_expression")
    return reasons


def _allowlist_violations(shape: Shape, source: str) -> List[str]:
    """Constructs outside the audited allowlist; anything unlisted is rejected."""
    allowed = _PROFILE_TOKENS.get(shape.profile)
    if allowed is None:
        return ["unknown_profile"]
    body = shape.role == "body"
    bv64 = shape.encoding == "bv64"
    tokens = _tokenize(source)
    reasons = _regrouping_reasons(tokens, body)
    if _is_malformed(tokens, body):
        reasons.add("malformed_expression")
    for index, (kind, text) in enumerate(tokens):
        following = tokens[index + 1] if index + 1 < len(tokens) else None
        previous = tokens[index - 1] if index else (None, None)
        before_previous = tokens[index - 2] if index >= 2 else (None, None)
        if kind == "NUM":
            if not text.isdigit() or int(text) > 2**63 - 1:
                reasons.add("literal_outside_i64")
        elif kind == "BOOL":
            continue
        elif kind == "ID":
            if following == ("OP", "(") and text not in allowed["calls"]:
                reasons.add(f"unaudited_call:{text}")
        elif kind == "KW":
            if text not in allowed["keywords"] and not (body and text in _BODY_KEYWORDS):
                reasons.add(f"unaudited_keyword:{text}")
        elif kind == "OP":
            if text == "[" and previous[0] != "ID":
                reasons.add("unaudited_index_base")
            if text in {"/", "%"} and not bv64:
                reasons.add("division_operator_differs_from_lean_int")
            elif text == "!" and following != ("OP", "("):
                reasons.add("unparenthesized_negation")
            elif text == "=" and body and before_previous == ("KW", "let"):
                continue
            elif not (
                text in _OPERATORS
                or text in allowed["operators"]
                or (bv64 and text in _BV64_OPERATORS)
                or (body and text in _BODY_OPERATORS)
            ):
                reasons.add(f"unaudited_operator:{text}")
        elif not (
            body and (text == ";" or (text == "." and before_previous == ("ID", "perform")))
        ):
            reasons.add(f"unaudited_token:{kind}:{text}")
    return sorted(reasons)


def _has_unbounded_shift(node: tuple) -> bool:
    """Whether any shift amount is not a literal in ``0..64``."""
    if node[0] == "bin" and node[1] in {"<<", ">>"}:
        amount = node[3]
        if amount[0] != "lit" or not 0 <= int(amount[1]) < 64:
            return True
    return any(_has_unbounded_shift(child) for child in node if isinstance(child, tuple))


def _source_assumptions(shape: Shape, lean: str) -> List[str]:
    tokens = _tokenize(shape.source)
    operators = {text for kind, text in tokens if kind == "OP"}
    names = {text for kind, text in tokens if kind == "ID"}
    found = set()
    if shape.encoding == "bv64":
        if operators & {"/", "%"}:
            found.add("divisor_nonzero_and_not_min_div_neg_one")
        if operators & {"<<", ">>"} and _has_unbounded_shift(
            _pratt_parse(tokens, 0, 0)[0]
        ):
            found.add("shift_amount_in_range")
    elif operators & {"+", "-", "*"} or "abs" in names:
        found.add("i64_no_overflow")
    if "[" in operators:
        found.add("array_index_in_bounds")
    if "mumei_len" in lean:
        found.add("length_is_unconstrained_int")
    if "old" in names:
        found.add("old_value_is_free_variable")
    if "perform" in names:
        found.add("effect_order_not_checked")
    return sorted(found)


def _trace_entry(shape: Shape) -> Dict[str, Any]:
    entry: Dict[str, Any] = {
        "lean": "",
        "lowering_rules": [],
        "bridge_lemmas": [],
        "translator_semantic_gap_notes": [],
        "assumptions": [],
    }
    kind = _TRACE_KINDS.get(shape.trace_kind)
    if kind is None:
        entry["unsupported_reasons"] = ["unknown_trace_kind"]
        return entry
    normalize, render, expected, constructors = kind
    ops = [op.strip() for op in shape.source.split(",")]
    unknown = sorted({f"unknown_trace_op:{op}" for op in ops if op not in constructors})
    if unknown:
        entry["unsupported_reasons"] = unknown
        return entry
    payload = {"ops": ops, "expected_outcome": expected}
    ir = normalize({shape.trace_kind: payload})
    entry.update(
        {
            "lean": render(shape.shape_id, payload).strip(),
            "lowering_rules": list(ir.get("lowering_rules", [])),
            "bridge_lemmas": list(ir.get("requires_bridge_lemmas", [])),
            "translator_semantic_gap_notes": list(ir.get("semantic_gap_notes", [])),
            "assumptions": ["trace_extraction_not_checked"],
            "unsupported_reasons": [],
        }
    )
    return entry


def audit_shape(shape: Shape) -> Dict[str, Any]:
    """Classify one shape from the production translator's actual output."""
    entry: Dict[str, Any] = {
        "id": shape.shape_id,
        "role": shape.role,
        "encoding": shape.encoding,
        "source": shape.source,
    }
    if shape.role == "trace":
        entry.update(_trace_entry(shape))
        entry["status"] = UNSUPPORTED if entry["unsupported_reasons"] else SEMANTIC_GAP
        return entry

    lean = ""
    rules: List[str] = []
    lemmas: List[str] = []
    notes: List[str] = []
    reasons: List[str] = []
    if shape.encoding == "bv64":
        rendered, _ids, error = translate_bv64_scalar(shape.source)
        lean = rendered or ""
        if error is not None or rendered is None:
            reasons.append(f"translator:{error or 'no_output'}")
        else:
            lemmas = ["Std.Tactic.BVDecide.bv_decide"]
    else:
        translate = translate_body if shape.role == "body" else translate_contract
        with contextlib.redirect_stdout(io.StringIO()) as warnings:
            translation = translate(shape.source)
        lean = translation.lean_expr
        ir = translation.translator_ir
        if ir is not None:
            rules = list(ir.lowering_rules)
            lemmas = list(ir.requires_bridge_lemmas)
            notes = list(ir.semantic_gap_notes)
        if translation.is_partial:
            reasons.extend(
                f"translator:{reason}"
                for reason in translation.unsupported_reasons or ["partial"]
            )
        if warnings.getvalue():
            reasons.append("translator:ir_compliance_warning")
    reasons.extend(_allowlist_violations(shape, shape.source))

    assumptions = [] if reasons else _source_assumptions(shape, lean)
    entry.update(
        {
            "status": UNSUPPORTED if reasons else SEMANTIC_GAP if assumptions else SUPPORTED,
            "lean": lean,
            "lowering_rules": rules,
            "bridge_lemmas": lemmas,
            "translator_semantic_gap_notes": notes,
            "assumptions": assumptions,
            "unsupported_reasons": sorted(set(reasons)),
        }
    )
    return entry


def lemma_record(name: str, root: Path = ROOT) -> Dict[str, Optional[str]]:
    """Where ``name`` is declared; lemma names in translator metadata are not
    all Lean declarations."""
    if name.startswith("Std."):
        return {"declared_in": "lean-toolchain", "note": "tactic, not a correspondence lemma"}
    parts = name.split(".")
    relative = "/".join(parts[:-1]) + ".lean" if len(parts) > 1 else "MumeiLean/Basic.lean"
    path = root / relative
    pattern = rf"^(?:theorem|lemma|def)\s+{re.escape(parts[-1])}(?![\w'])"
    declared = path.is_file() and re.search(pattern, path.read_text(encoding="utf-8"), re.M)
    if not declared:
        return {"declared_in": None, "note": "metadata name with no Lean declaration"}
    note = _IDENTITY if name in _IDENTITY_LEMMAS else "not assessed by this audit"
    return {"declared_in": relative, "note": note}


def build_report() -> Dict[str, Any]:
    profiles: Dict[str, Any] = {}
    used_lemmas = set()
    for profile in (ARITHMETIC, INDEXING, STATE):
        entries = [audit_shape(shape) for shape in SHAPES if shape.profile == profile]
        translated = [entry for entry in entries if entry["status"] != UNSUPPORTED]
        lemmas = sorted({name for entry in translated for name in entry["bridge_lemmas"]})
        used_lemmas.update(lemmas)
        profiles[profile] = {
            "summary": {
                status: [entry["id"] for entry in entries if entry["status"] == status]
                for status in (SUPPORTED, SEMANTIC_GAP, UNSUPPORTED)
            },
            "lowering_rules": sorted(
                {rule for entry in translated for rule in entry["lowering_rules"]}
            ),
            "bridge_lemmas": lemmas,
            "shapes": entries,
        }
    return {
        "schema": SCHEMA,
        "translator_version": TRANSLATOR_VERSION,
        "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
        "default_status": UNSUPPORTED,
        "affects_promotion": False,
        "trusted_assumptions": TRUSTED_ASSUMPTIONS,
        "assumptions": ASSUMPTIONS,
        "unsupported_reasons": UNSUPPORTED_REASONS,
        "bridge_lemmas": {name: lemma_record(name) for name in sorted(used_lemmas)},
        "profiles": profiles,
    }


def render_report() -> str:
    return json.dumps(build_report(), indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def main(argv: Optional[Sequence[str]] = None) -> int:
    arguments = sys.argv[1:] if argv is None else list(argv)
    if arguments not in ([], ["--write"], ["--check"]):
        print("usage: scripts/profile_boundary_audit.py [--write | --check]", file=sys.stderr)
        return 2
    report = render_report()
    if arguments == ["--write"]:
        REPORT_PATH.write_text(report, encoding="utf-8")
    elif arguments == ["--check"]:
        if not REPORT_PATH.is_file() or REPORT_PATH.read_text(encoding="utf-8") != report:
            print(
                f"{REPORT_PATH.relative_to(ROOT)} is stale; run "
                "python scripts/profile_boundary_audit.py --write",
                file=sys.stderr,
            )
            return 1
    else:
        sys.stdout.write(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
