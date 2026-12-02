"""BV(64) escalation translation: scalar bitvector fragment (spec: Wave 5 step 3 stage 2).

Renders escalation candidates whose ``encoding`` is ``bv64`` as Lean theorems
over ``BitVec 64`` with signed i64 comparison semantics, closed by
``bv_decide``. The encoding is part of the obligation's semantics: these
theorems must never be rendered over ``Int`` (unbounded arithmetic cannot
express wrapping bitwise contracts), so candidates outside the supported
fragment are skipped rather than mis-encoded.

Supported slice (additive; anything else yields ``Unsupported``):

- operators: ``+`` ``-`` ``*`` (wrapping, native ``BitVec`` instances),
  unary minus, ``&`` ``|`` ``^`` (bitwise), ``<<`` with a natural-literal
  shift amount, parentheses, integer literals, identifiers, ``true``/``false``
- comparisons in signed i64 form: ``<`` ``<=`` ``>`` ``>=`` rendered through
  ``BitVec.slt``/``BitVec.sle`` (Lean's infix ``<`` on ``BitVec`` is the
  UNSIGNED ordering — using it would silently change the obligation)
- equality ``==``/``!=``, boolean ``&&``/``||``/``!``

Deliberately unsupported in this slice (conservative, each recorded):

- exponentiation

``>>`` IS supported, rendered through ``BitVec.sshiftRight'`` — the
arithmetic (sign-propagating) shift. That matches mumei's signed-operand
semantics exactly: mumei lowers ``>>`` to Z3 ``bvashr`` for signed
operands (``bvlshr`` only for unsigned ones, and this slice is the signed
i64 encoding). Probe-verified 2026-12-02 against Lean v4.15.0:
``bv_decide`` closes sign-preservation and composition goals over
``sshiftRight`` at width 64, and correctly REJECTS the same goals for the
logical shift (counterexample ``0xffff…ffff``) — so the arithmetic/logical
distinction is load-bearing and pinned by negative control. Like ``<<``,
shift amounts are unbounded-unsigned on both sides (Z3 reads the amount
as unsigned, ``sshiftRight'`` uses ``.toNat``), and large shifts
sign-replicate identically in both, so contracts should bound the shift
via requires exactly as mumei's own semantics documentation prescribes.

Division and modulo are rendered through the signed ``BitVec.sdiv`` /
``BitVec.srem`` primitives (the infix ``/`` on ``BitVec`` is unsigned and
would silently re-encode the obligation). Goals that must *reason* about
division results SAT-time-out the bitblaster even for constant divisors,
so most division-bearing candidates will simply stay unproven — but
division in definitional or hypothesis positions (the dominant shape in
real-world contracts, e.g. ``result = (a * b) / 10000``) closes, and
skipping those would forfeit the coverage for no soundness gain.
- arrays, strings, quantifiers, function calls, lambdas, ``let``/``if``/``match``,
  struct projections, ``old()`` — anything outside flat scalar arithmetic

Operator precedence mirrors the mumei parser exactly (higher binds tighter):
``*`` > ``+``/``-`` > ``<<`` > ``&`` > ``^`` > ``|`` > comparisons > ``==``/``!=``
> ``&&`` > ``||``. Comparison chaining follows mumei relational-chain rules;
this slice only accepts a single comparison per boolean operand.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Tuple

from expr_translator import _tokenize

# Binding powers copied from mumei-core/src/parser/expr.rs (left, right).
# Tighter binding is a larger number.
_BP = {
    "||": (5, 6),
    "&&": (7, 8),
    "==": (9, 10),
    "!=": (9, 10),
    ">": (11, 12),
    "<": (11, 12),
    ">=": (11, 12),
    "<=": (11, 12),
    "|": (13, 14),
    "^": (15, 16),
    "&": (17, 18),
    "<<": (19, 20),
    ">>": (19, 20),
    "+": (21, 22),
    "-": (21, 22),
    "*": (23, 24),
    "/": (23, 24),
    "%": (23, 24),
}

_COMPARISONS = {"<", ">", "<=", ">="}
_EQUALITY = {"==", "!="}
_BOOLEANS = {"&&", "||"}

# Operators outside the supported slice. Presence anywhere in the token
# stream makes the whole translation unsupported rather than partial: a
# mixed-encoding guess would risk semantic drift.
_UNSUPPORTED_OPS: set = set()


@dataclass
class BVUnsupported:
    reason: str


@dataclass
class BVExpr:
    """A translated expression: either a BitVec term or a Prop."""

    lean: str
    is_prop: bool


def _pratt_parse(tokens: List[tuple], pos: int, min_bp: int):
    """Precedence-climbing parse returning ``(node, pos)``.

    Nodes are ``("lit", text)``, ``("id", name)``, ``("bool", value)``,
    ``("neg", inner)``, ``("not", inner)``, or ``("bin", op, left, right)``.
    Raises ``ValueError`` on unsupported constructs.
    """
    if pos >= len(tokens):
        raise ValueError("unexpected end of expression")
    kind, text = tokens[pos]

    if kind == "NUM":
        lhs: tuple = ("lit", text)
        pos += 1
    elif kind == "BOOL":
        lhs = ("boollit", text)
        pos += 1
    elif kind == "ID":
        # Function calls are outside the scalar fragment.
        if pos + 1 < len(tokens) and tokens[pos + 1] == ("OP", "("):
            raise ValueError(f"function call {text}(...) is outside the scalar BV fragment")
        lhs = ("id", text)
        pos += 1
    elif kind == "OP" and text == "(":
        close = _matching_paren(tokens, pos)
        inner_tokens = tokens[pos + 1 : close]
        lhs, end = _pratt_parse(inner_tokens, 0, 0)
        if end != len(inner_tokens):
            raise ValueError("malformed parenthesized expression")
        pos = close + 1
    elif kind == "OP" and text == "-":
        operand, pos = _pratt_parse(tokens, pos + 1, 100)
        lhs = ("neg", operand)
    elif kind == "OP" and text == "!":
        operand, pos = _pratt_parse(tokens, pos + 1, 100)
        lhs = ("not", operand)
    else:
        raise ValueError(f"unsupported token {text!r} in scalar BV fragment")

    while pos < len(tokens):
        kind, text = tokens[pos]
        if kind != "OP" or text not in _BP:
            break
        if text in _UNSUPPORTED_OPS:
            raise ValueError(f"operator {text} is outside the supported BV slice")
        lbp, rbp = _BP[text]
        if lbp < min_bp:
            break
        rhs, pos = _pratt_parse(tokens, pos + 1, rbp)
        lhs = ("bin", text, lhs, rhs)
    return lhs, pos


def _matching_paren(tokens: List[tuple], open_idx: int) -> int:
    depth = 0
    for j in range(open_idx, len(tokens)):
        if tokens[j] == ("OP", "("):
            depth += 1
        elif tokens[j] == ("OP", ")"):
            depth -= 1
            if depth == 0:
                return j
    raise ValueError("unmatched parenthesis")


def _render(node: tuple) -> BVExpr:
    tag = node[0]
    if tag == "lit":
        return BVExpr(node[1], is_prop=False)
    if tag == "boollit":
        return BVExpr("True" if node[1] == "true" else "False", is_prop=True)
    if tag == "id":
        return BVExpr(node[1], is_prop=False)
    if tag == "neg":
        inner = _render(node[1])
        if inner.is_prop:
            raise ValueError("cannot negate a proposition arithmetically")
        return BVExpr(f"(-{inner.lean})", is_prop=False)
    if tag == "not":
        inner = _render(node[1])
        if not inner.is_prop:
            raise ValueError("logical not over a bitvector term is outside the slice")
        return BVExpr(f"(¬{inner.lean})", is_prop=True)
    if tag == "bin":
        op, left_node, right_node = node[1], node[2], node[3]
        left = _render(left_node)
        right = _render(right_node)
        if op in _BOOLEANS:
            if not (left.is_prop and right.is_prop):
                raise ValueError(f"{op} requires proposition operands")
            sym = "∧" if op == "&&" else "∨"
            return BVExpr(f"({left.lean} {sym} {right.lean})", is_prop=True)
        if op in _EQUALITY:
            sym = "=" if op == "==" else "≠"
            if left.is_prop or right.is_prop:
                # Bool-valued equality sits outside the scalar slice.
                raise ValueError("equality over propositions is outside the slice")
            return BVExpr(f"({left.lean} {sym} {right.lean})", is_prop=True)
        if op in _COMPARISONS:
            if left.is_prop or right.is_prop:
                raise ValueError("comparison operands must be bitvector terms")
            # Signed i64 semantics: infix `<` on BitVec is the UNSIGNED
            # ordering, so comparisons must go through the signed predicates.
            if op == "<":
                return BVExpr(f"(BitVec.slt {left.lean} {right.lean} = true)", is_prop=True)
            if op == "<=":
                return BVExpr(f"(BitVec.sle {left.lean} {right.lean} = true)", is_prop=True)
            if op == ">":
                return BVExpr(f"(BitVec.slt {right.lean} {left.lean} = true)", is_prop=True)
            return BVExpr(f"(BitVec.sle {right.lean} {left.lean} = true)", is_prop=True)
        if left.is_prop or right.is_prop:
            raise ValueError(f"arithmetic/bitwise operator {op} over a proposition")
        if op in {"+", "-", "*"}:
            return BVExpr(f"({left.lean} {op} {right.lean})", is_prop=False)
        if op == "&":
            return BVExpr(f"({left.lean} &&& {right.lean})", is_prop=False)
        if op == "|":
            return BVExpr(f"({left.lean} ||| {right.lean})", is_prop=False)
        if op == "^":
            return BVExpr(f"({left.lean} ^^^ {right.lean})", is_prop=False)
        if op == "/":
            # Signed i64 division semantics: Lean infix `/` on BitVec is the
            # UNSIGNED operation, so division must go through BitVec.sdiv.
            # Note: goals that require *reasoning* about division results
            # SAT-time-out the bitblaster even for constant divisors, but
            # division in definitional or hypothesis positions (the dominant
            # shape in real contracts, e.g. `result = (a * b) / 10000`)
            # closes fine — see the structural lemma lane scoping report.
            return BVExpr(f"(BitVec.sdiv {left.lean} {right.lean})", is_prop=False)
        if op == "%":
            return BVExpr(f"(BitVec.srem {left.lean} {right.lean})", is_prop=False)
        if op == "<<":
            # Lean's `<<<` takes a BitVec shift amount directly and matches
            # the Z3 bvshl semantics mumei verifies against: shifting by
            # 64 or more yields 0 (probe-verified — there is no mod-64 wrap).
            # Contracts are still expected to bound the shift via requires,
            # as mumei's own semantics documentation prescribes.
            return BVExpr(f"({left.lean} <<< {right.lean})", is_prop=False)
        if op == ">>":
            # Arithmetic shift-right for this signed encoding: mumei lowers
            # `>>` to bvashr for signed operands, and `sshiftRight'` is its
            # exact Lean counterpart (sign replication for large shifts
            # matches bvashr; probe-verified — see module docstring). The
            # infix `>>>` would be the LOGICAL shift and silently re-encode
            # the obligation for negative inputs.
            # The shift amount is ascribed to width 64: `sshiftRight'` is
            # width-polymorphic in the amount (`BitVec m`), so a bare literal
            # would leave the width an unresolved metavariable that
            # bv_decide abstracts as opaque (probe-verified). The ascription
            # is a no-op for composite/variable amounts already at width 64.
            # Note `.toNat`-style Nat amounts are NOT an alternative:
            # bv_decide cannot bitblast Nat-valued shift amounts at all
            # (probe-verified 2026-12-02) — the amount must stay a BitVec.
            return BVExpr(f"(BitVec.sshiftRight' {left.lean} ({right.lean} : BitVec 64))", is_prop=False)
        raise ValueError(f"operator {op} is outside the supported BV slice")
    raise ValueError(f"unknown node {tag}")


def translate_bv64_scalar(source: str) -> Tuple[Optional[str], List[str], Optional[str]]:
    """Translate one mumei scalar contract expression into a Lean proposition.

    Returns ``(lean_prop, identifiers, unsupported_reason)``. On success the
    reason is ``None`` and the proposition is a ``Prop`` over ``BitVec 64``
    binders; on failure the lean text is ``None`` and the reason explains
    why the expression is outside the supported slice.
    """
    tokens = [t for t in _tokenize(source) if t[0] != "UNK" or t[1].strip()]
    if any(kind == "UNK" for kind, _ in tokens):
        return None, [], "unrecognized characters in expression"
    if any(kind in {"STR", "KW"} for kind, _ in tokens):
        return None, [], "strings/keywords are outside the scalar BV fragment"
    if any(kind == "OP" and text in _UNSUPPORTED_OPS for kind, text in tokens):
        bad = next(text for kind, text in tokens if kind == "OP" and text in _UNSUPPORTED_OPS)
        return None, [], f"operator {bad} is outside the supported BV slice"
    identifiers: List[str] = []
    for index, (kind, text) in enumerate(tokens):
        if kind != "ID":
            continue
        # ``result`` is a binder like any other in this slice.
        followed_by_call = index + 1 < len(tokens) and tokens[index + 1] == ("OP", "(")
        if followed_by_call:
            return None, [], f"function call {text}(...) is outside the scalar BV fragment"
        if text not in identifiers:
            identifiers.append(text)
    try:
        node, end = _pratt_parse(tokens, 0, 0)
        if end != len(tokens):
            return None, [], "could not parse the whole expression in the scalar BV grammar"
        rendered = _render(node)
    except ValueError as exc:
        return None, [], str(exc)
    if not rendered.is_prop:
        return None, [], "contract expression must be a proposition"
    return rendered.lean, identifiers, None


def _sanitize(name: str) -> str:
    from expr_translator import _sanitize_lean_identifier

    return _sanitize_lean_identifier(name)


def render_bv64_theorem(atom, provenance_prefix: str = "") -> Optional[str]:
    """Render a bv64 escalation candidate as a ``BitVec 64`` theorem.

    Returns ``None`` when the obligation is outside the supported scalar
    slice — the caller then skips emission entirely rather than mis-encoding
    the obligation over ``Int``. Body semantics (``result = <body>``) are
    applied when the body expression itself fits the scalar arithmetic
    fragment and ``result`` appears in the contract, mirroring the int lane:
    without it the theorem would quantify an unconstrained ``result``.
    """
    requires = getattr(atom, "raw_requires", "") or ""
    ensures = getattr(atom, "raw_ensures", "") or ""
    body_expr = getattr(atom, "body_expr", "") or ""

    # Quantifier-restored requires or any residual quantifier text is
    # outside the scalar fragment.
    for source, label in ((requires, "requires"), (ensures, "ensures")):
        if not source.strip():
            if label == "ensures":
                return None
            continue
        req_lean, req_ids, req_err = translate_bv64_scalar(source)
        if req_err is not None or req_lean is None:
            return None
        if label == "requires":
            requires_lean, requires_ids = req_lean, req_ids
        else:
            ensures_lean, ensures_ids = req_lean, req_ids

    if not requires.strip():
        requires_lean, requires_ids = "True", []
    if not ensures.strip():
        return None

    identifiers: List[str] = []
    for ident in requires_ids + ensures_ids:
        if ident not in identifiers:
            identifiers.append(ident)

    if "result" in identifiers and not body_expr.strip():
        # Without a body constraint ``result`` is unconstrained, so the
        # theorem is unprovable in general — emitting it only costs solver
        # time and noise. Skip instead.
        return None

    body_lean: Optional[str] = None
    if "result" in identifiers and body_expr.strip():
        body_tokens_source = body_expr.strip()
        if body_tokens_source.startswith("{") and body_tokens_source.endswith("}"):
            body_tokens_source = body_tokens_source[1:-1].strip()
        body_rendered, body_ids, body_err = _translate_bv64_term(body_tokens_source)
        if body_err is None and body_rendered is not None:
            body_lean = body_rendered
            for ident in body_ids:
                if ident != "result" and ident not in identifiers:
                    identifiers.append(ident)
        else:
            # An untranslatable body leaves ``result`` unconstrained: the
            # theorem would be unprovable rather than wrong, but emitting it
            # wastes solver time, so treat it as outside the slice.
            return None

    if "result" in identifiers and body_lean is not None:
        goal = f"({requires_lean}) → (result = {body_lean}) → {ensures_lean}"
    else:
        goal = f"({requires_lean}) → {ensures_lean}"

    binders = " ".join(sorted(set(identifiers)))
    if not binders:
        binders = "unit_dummy"
        goal = goal  # constant proposition; binder unused
        theorem = (
            f"{provenance_prefix}"
            f"theorem {_sanitize(atom.name)}_correct : {goal} := by\n"
            "  bv_decide\n"
        )
        return theorem

    theorem = (
        f"{provenance_prefix}"
        f"theorem {_sanitize(atom.name)}_correct ({binders} : BitVec 64) :\n"
        f"    {goal} := by\n"
        "  bv_decide\n"
    )
    return theorem


def _translate_bv64_term(source: str):
    """Translate a scalar arithmetic/bitwise term (not a proposition).

    Returns ``(lean_term, identifiers, unsupported_reason)``. Reuses the
    same parser; the rendered node must be a bitvector term, not a Prop.
    """
    tokens = [t for t in _tokenize(source) if not (t[0] == "UNK" and t[1].strip() == "")]
    if any(kind == "UNK" for kind, _ in tokens):
        return None, [], "unrecognized characters in body expression"
    if any(kind in {"STR", "KW"} for kind, _ in tokens):
        return None, [], "strings/keywords are outside the scalar BV fragment"
    if any(kind == "OP" and text in _UNSUPPORTED_OPS for kind, text in tokens):
        return None, [], "body uses an operator outside the supported BV slice"
    identifiers: List[str] = []
    for index, (kind, text) in enumerate(tokens):
        if kind == "ID":
            if index + 1 < len(tokens) and tokens[index + 1] == ("OP", "("):
                return None, [], "function calls are outside the scalar BV fragment"
            if text not in identifiers:
                identifiers.append(text)
    try:
        node, end = _pratt_parse(tokens, 0, 0)
        if end != len(tokens):
            return None, [], "could not parse the whole body in the scalar BV grammar"
        rendered = _render(node)
    except ValueError as exc:
        return None, [], str(exc)
    if rendered.is_prop:
        return None, [], "body must be a bitvector term, not a proposition"
    return rendered.lean, identifiers, None
