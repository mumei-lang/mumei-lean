"""Bounded-integer arithmetic semantic-anchor checker.

This module is deliberately narrow. It checks structural correspondence for a
small linear integer arithmetic fragment only: integer literals, plain i64
variables, addition/subtraction, comparisons, and conjunction. It is not a
proof of production translator correctness and it does not cover loops,
arrays, quantifiers, effects, multiplication/division semantics, or the full
Mumei language.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any, Iterable, Mapping, Optional

CANONICAL_HASH_ALGORITHM = "sha256(canonical-contract-json-v1)"
CANONICAL_HASH_SCOPE = "elaborated_representation_not_semantic_equivalence"
FRAGMENT_ID = "bounded_integer_arithmetic/v1"
CHECKER_ID = "semantic-anchor-checker/v1"
ANCHOR_BOUNDARY = (
    "bounded integer arithmetic semantic-correspondence pilot only; it checks a "
    "restricted structural fragment and never claims production translator correctness, "
    "full semantic equivalence, body-semantics/execution coverage, loop/array/effect coverage, or correctness of unrelated fragments"
)

Ast = tuple


class FragmentError(ValueError):
    """Input is outside the bounded arithmetic anchor fragment."""


def _canonical_bytes(value: Any) -> bytes:
    return json.dumps(
        value,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def canonical_object_sha256(value: Any) -> str:
    return hashlib.sha256(_canonical_bytes(value)).hexdigest()


def _tokens(source: str, lean: bool) -> list[str]:
    token_re = re.compile(
        r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_']*)|(==|!=|>=|<=|&&|->|→|∧|≠|≥|≤|[<>+\-()=]))"
    )
    tokens: list[str] = []
    pos = 0
    while pos < len(source):
        match = token_re.match(source, pos)
        if match is None:
            raise FragmentError(f"unsupported token near {source[pos:pos + 16]!r}")
        token = match.group(1) or match.group(2) or match.group(3)
        if lean and token == "&&":
            raise FragmentError("mumei conjunction in Lean proposition")
        if not lean and token in {"∧", "→", "≠", "≥", "≤"}:
            raise FragmentError("Lean operator in mumei arithmetic clause")
        tokens.append(token)
        pos = match.end()
    return tokens


class _Parser:
    def __init__(self, source: str, *, lean: bool):
        self.tokens = _tokens(source, lean)
        self.pos = 0

    def peek(self) -> Optional[str]:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, expected: Optional[Iterable[str]] = None) -> str:
        token = self.peek()
        if token is None or (expected is not None and token not in expected):
            raise FragmentError(f"expected one of {sorted(expected or [])}, got {token!r}")
        self.pos += 1
        return token

    def parse_primary(self) -> Ast:
        token = self.peek()
        if token is None:
            raise FragmentError("unexpected end of expression")
        if token == "(":
            self.take({"("})
            value = self.parse_implication()
            self.take({")"})
            return value
        if token == "-":
            self.take({"-"})
            value = self.parse_primary()
            if value[0] == "num":
                return ("num", -value[1])
            return ("neg", value)
        if token.isdigit():
            self.take()
            return ("num", int(token))
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", token):
            self.take()
            if token in {"True", "true"}:
                return ("bool", True)
            if token in {"False", "false"}:
                return ("bool", False)
            return ("var", token)
        raise FragmentError(f"unexpected token {token!r}")

    def parse_additive(self) -> Ast:
        value = self.parse_primary()
        while self.peek() in {"+", "-"}:
            op = self.take({"+", "-"})
            rhs = self.parse_primary()
            value = ({"+" : "add", "-" : "sub"}[op], value, rhs)
        return value

    def parse_comparison(self) -> Ast:
        value = self.parse_additive()
        operators = {"==", "!=", ">=", "<=", ">", "<", "=", "≠", "≥", "≤"}
        if self.peek() in operators:
            op = self.take(operators)
            rhs = self.parse_additive()
            if self.peek() in operators:
                raise FragmentError("chained comparisons are outside the pilot fragment")
            value = ("cmp", op, value, rhs)
        return value

    def parse_conjunction(self) -> Ast:
        value = self.parse_comparison()
        while self.peek() in {"&&", "∧"}:
            op = self.take({"&&", "∧"})
            rhs = self.parse_comparison()
            value = ("and" if op == "&&" else "lean_and", value, rhs)
        return value

    def parse_implication(self) -> Ast:
        value = self.parse_conjunction()
        if self.peek() in {"->", "→"}:
            self.take({"->", "→"})
            rhs = self.parse_implication()
            return ("imp", value, rhs)
        return value

    def parse(self) -> Ast:
        value = self.parse_implication()
        if self.peek() is not None:
            raise FragmentError(f"trailing token {self.peek()!r}")
        return value


def _contains_kind(value: Ast, kind: str) -> bool:
    if value[0] == kind:
        return True
    return any(isinstance(part, tuple) and _contains_kind(part, kind) for part in value[1:])


def parse_mumei_bounded(source: str, *, allow_implication: bool = False) -> Ast:
    """Parse the restricted source-side arithmetic fragment."""
    value = _Parser(source, lean=False).parse()
    if not allow_implication and _contains_kind(value, "imp"):
        raise FragmentError("implication inside a contract clause is outside the pilot fragment")
    return value


def parse_lean_bounded(source: str) -> Ast:
    """Parse the restricted Lean-side arithmetic/proposition fragment."""
    return _Parser(source, lean=True).parse()


def mumei_to_lean_ast(value: Ast) -> Ast:
    kind = value[0]
    if kind in {"num", "var", "bool"}:
        return value
    if kind == "neg":
        return ("neg", mumei_to_lean_ast(value[1]))
    if kind in {"add", "sub"}:
        return (kind, mumei_to_lean_ast(value[1]), mumei_to_lean_ast(value[2]))
    if kind == "and":
        return ("lean_and", mumei_to_lean_ast(value[1]), mumei_to_lean_ast(value[2]))
    if kind == "cmp":
        op = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤"}.get(value[1], value[1])
        return ("cmp", op, mumei_to_lean_ast(value[2]), mumei_to_lean_ast(value[3]))
    raise FragmentError(f"cannot lower {kind} in the pilot fragment")


def combine_conjunctions(clauses: list[Ast]) -> Ast:
    if not clauses:
        return ("bool", True)
    value = clauses[0]
    for clause in clauses[1:]:
        value = ("and", value, clause)
    return value


def extract_theorem_proposition(theorem_source: str) -> str:
    """Extract the single-line generated theorem proposition.

    The pilot intentionally supports only the deterministic contract-theorem
    shape. Body-semantics definitions, multiline goals and custom renderers are
    outside the fragment and fail closed here.
    """
    match = re.search(
        r"(?m)^theorem\s+\S+[^\n]*:\n    ([^\n]+?) := by\s*$",
        theorem_source,
    )
    if match is None:
        raise FragmentError("theorem proposition is not the supported single-line shape")
    return match.group(1).strip()


def _is_hex64(value: Any) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(ch in "0123456789abcdef" for ch in value)
    )


def sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def _check(checks: list[dict[str, str]], item: str, passed: bool, detail: str) -> None:
    checks.append({
        "item": item,
        "result": "passed" if passed else "failed",
        "detail": detail,
    })


def _canonical_clauses(canonical: Mapping[str, Any], kind: str) -> list[Mapping[str, Any]]:
    return [
        clause
        for clause in canonical.get("clauses", [])
        if isinstance(clause, dict) and clause.get("kind") == kind
    ]


def _contains_additive(value: Ast) -> bool:
    if value[0] in {"add", "sub"}:
        return True
    return any(isinstance(part, tuple) and _contains_additive(part) for part in value[1:])


def _comparisons(value: Ast) -> list[Ast]:
    if value[0] == "cmp":
        return [value]
    found: list[Ast] = []
    for part in value[1:]:
        if isinstance(part, tuple):
            found.extend(_comparisons(part))
    return found


def select_bridge_helpers(
    requires: Ast,
    ensures: Ast,
    inventory_entries: Iterable[Mapping[str, Any]],
) -> list[dict[str, str]]:
    wanted: list[str] = []
    comparisons = _comparisons(requires) + _comparisons(ensures)
    if any(_contains_additive(comparison) for comparison in comparisons):
        wanted.extend([
            "arith_add_upper_bound",
            "arith_add_monotone",
            "arithmetic_obligation_monotone_step",
        ])
    compared_vars = [
        comparison[2]
        for comparison in _comparisons(requires)
        if comparison[2][0] == "var" or comparison[3][0] == "var"
    ]
    if len(compared_vars) >= 2:
        wanted.append("arith_bounded_of_interval")
    if not wanted:
        wanted.append("arithmetic_obligation_bounded_combination")
    selected: list[dict[str, str]] = []
    for name in dict.fromkeys(wanted):
        entry = next((item for item in inventory_entries if item.get("name") == name), None)
        if entry is not None:
            selected.append({
                "name": str(entry["name"]),
                "module": str(entry["module"]),
                "theorem": str(entry["theorem"]),
                "acceptance_role": str(entry.get("acceptance_role", "bridge_helper_candidate")),
            })
    return selected


def _variables(value: Ast) -> set[str]:
    if value[0] == "var":
        return {str(value[1])}
    found: set[str] = set()
    for part in value[1:]:
        if isinstance(part, tuple):
            found.update(_variables(part))
    return found


def evaluate_anchor(
    pair: Mapping[str, Any],
    *,
    inventory_entries: Iterable[Mapping[str, Any]] = (),
    inventory_sha256: str = "",
) -> dict[str, Any]:
    """Evaluate the deterministic bounded-integer correspondence pilot.

    The result is data, not a verdict upgrade. ``established`` means only that
    canonical source clauses, translator input and the generated theorem
    proposition are structurally the same restricted arithmetic formula.
    """
    checks: list[dict[str, str]] = []
    unsupported: list[str] = []
    reference_digest = ""
    theorem_digest = ""
    canonical_hash = ""
    bridge_inventory = {
        "inventory_id": "integer_bounds",
        "inventory_version": "v1",
        "sha256": inventory_sha256,
        "entries": [],
    }

    canonical_ref = pair.get("canonical_contract")
    if not isinstance(canonical_ref, dict):
        _check(checks, "canonical_contract_present", False, "pair has no canonical contract reference")
        status = "not_established"
    else:
        canonical = canonical_ref.get("canonical")
        surface = canonical_ref.get("surface")
        canonical_hash = str(canonical_ref.get("hash", ""))
        hash_ok = (
            isinstance(canonical, dict)
            and canonical_ref.get("hash_algorithm") == CANONICAL_HASH_ALGORITHM
            and canonical_ref.get("hash_scope") == CANONICAL_HASH_SCOPE
            and canonical_object_sha256(canonical) == canonical_hash
        )
        _check(
            checks,
            "canonical_contract_hash_recomputed",
            bool(hash_ok),
            "canonical object hash recomputed over sha256(canonical-contract-json-v1)",
        )

        input_value = pair.get("input", {})
        surface_ok = (
            isinstance(surface, dict)
            and surface.get("requires") == input_value.get("requires")
            and surface.get("ensures") == input_value.get("ensures")
        )
        _check(
            checks,
            "canonical_surface_matches_translator_input",
            bool(surface_ok),
            "canonical surface clauses must exactly match the replayed translator input text",
        )
        atom_content_ok = (
            _is_hex64(input_value.get("atom_content_hash"))
            and input_value.get("atom_content_hash") == canonical_ref.get("atom_content_hash")
        )
        _check(
            checks,
            "canonical_atom_content_matches_translator_input",
            bool(atom_content_ok),
            "canonical atom content hash must match the source atom identity carried by translator input",
        )

        fragment_ok = False
        requires_ast: Ast = ("bool", True)
        ensures_ast: Ast = ("bool", True)
        if isinstance(canonical, dict):
            unsupported_checks = {
                "quantifiers": canonical.get("quantifiers"),
                "effects": canonical.get("effects"),
                "resources": canonical.get("resources"),
                "type_contracts": canonical.get("type_contracts"),
                "consumed_params": canonical.get("consumed_params"),
            }
            for key, value in unsupported_checks.items():
                if value:
                    unsupported.append(key)
            if canonical.get("decreases") is not None:
                unsupported.append("decreases")
            if canonical.get("invariant") is not None:
                unsupported.append("invariant")
            if canonical.get("effect_pre") or canonical.get("effect_post"):
                unsupported.append("effect_state")
            if canonical.get("semantic_mode") != "int":
                unsupported.append("semantic_mode_not_int")
            if canonical.get("decidable_fragment_status") != "inside_z3_stable_fragment":
                unsupported.append("outside_z3_stable_fragment")
            signature = canonical.get("signature", {})
            params = signature.get("params", []) if isinstance(signature, dict) else []
            if signature.get("type_params") or any(
                not isinstance(param, dict) or param.get("type_name") != "i64" for param in params
            ) or signature.get("return_type") != "i64":
                unsupported.append("non_i64_signature")
            clauses = canonical.get("clauses", [])
            if not isinstance(clauses, list) or any(
                not isinstance(clause, dict)
                or clause.get("mode") != "plain"
                or clause.get("lowering_status") != "lowered"
                or clause.get("label") is not None
                for clause in clauses
            ):
                unsupported.append("unlowered_or_nonplain_clause")
            try:
                requires_ast = combine_conjunctions([
                    parse_mumei_bounded(str(clause["text"]))
                    for clause in _canonical_clauses(canonical, "requires")
                ])
                ensures_ast = combine_conjunctions([
                    parse_mumei_bounded(str(clause["text"]))
                    for clause in _canonical_clauses(canonical, "ensures")
                ])
                fragment_ok = not unsupported
            except (FragmentError, KeyError, TypeError):
                unsupported.append("arithmetic_outside_bounded_pilot_fragment")
        fragment_ok = fragment_ok and not unsupported
        _check(
            checks,
            "canonical_fragment_inside_bounded_integer_arithmetic",
            fragment_ok,
            "linear i64 addition/subtraction/comparison/conjunction only; loops arrays effects quantifiers and other features are unsupported",
        )

        clause_match = False
        reference_prop: Ast = ("bool", False)
        try:
            input_requires = parse_mumei_bounded(str(input_value.get("requires", "")))
            input_ensures = parse_mumei_bounded(str(input_value.get("ensures", "")))
            clause_match = input_requires == requires_ast and input_ensures == ensures_ast
            reference_prop = (
                "imp",
                mumei_to_lean_ast(requires_ast),
                mumei_to_lean_ast(ensures_ast),
            )
            reference_digest = sha256_text(repr(reference_prop))
        except FragmentError:
            reference_prop = ("bool", False)
        _check(
            checks,
            "canonical_clauses_match_translator_input",
            clause_match,
            "elaborated canonical clauses must reconstruct the same restricted arithmetic AST as the replayed input",
        )

        theorem_match = False
        theorem_goal_match = False
        try:
            output_value = pair.get("output", {})
            theorem_prop_text = extract_theorem_proposition(str(output_value.get("theorem_source", "")))
            theorem_prop = parse_lean_bounded(theorem_prop_text)
            theorem_digest = sha256_text(theorem_prop_text)
            theorem_match = theorem_prop == reference_prop
            theorem_goal = str(output_value.get("translator_ir", {}).get("theorem_goal", ""))
            source_reference_goal = ("imp", requires_ast, ensures_ast)
            theorem_goal_match = parse_mumei_bounded(theorem_goal, allow_implication=True) == source_reference_goal
        except (FragmentError, AttributeError, TypeError):
            theorem_match = False
            theorem_goal_match = False
        _check(
            checks,
            "theorem_goal_matches_independent_reference",
            theorem_match and theorem_goal_match,
            "independently parsed canonical arithmetic must equal the generated theorem proposition and the full TranslatorIR implication goal",
        )

        signature = canonical.get("signature", {}) if isinstance(canonical, dict) else {}
        params = signature.get("params", []) if isinstance(signature, dict) else []
        expected_binders = {
            str(param.get("name")) for param in params if isinstance(param, dict)
        }
        if "result" in (_variables(requires_ast) | _variables(ensures_ast)):
            expected_binders.add("result")
        theorem_source = str(pair.get("output", {}).get("theorem_source", ""))
        theorem_header = theorem_source.split(":= by", 1)[0]
        binder_groups = re.findall(r"\(([^():\n]+):\s*Int\)", theorem_header)
        observed_binders = {
            name.strip() for group in binder_groups for name in group.split() if name.strip()
        }
        _check(
            checks,
            "theorem_binder_types_match_canonical_signature",
            observed_binders == expected_binders,
            "pilot requires exactly the canonical i64 parameters plus result when the contract references it",
        )

        entries = select_bridge_helpers(requires_ast, ensures_ast, inventory_entries)
        bridge_inventory = {
            "inventory_id": "integer_bounds",
            "inventory_version": "v1",
            "sha256": inventory_sha256,
            "entries": entries,
        }
        _check(
            checks,
            "bounded_integer_bridge_helpers_selected",
            bool(entries) and bool(inventory_sha256),
            "pilot records only the integer-bounds inventory helper candidates relevant to the restricted arithmetic shape",
        )

        passed_items = {check["item"]: check["result"] == "passed" for check in checks}
        if unsupported:
            status = "outside_scope"
        elif not passed_items.get("canonical_contract_hash_recomputed", False):
            status = "stale"
        elif all(passed_items.values()):
            status = "established"
        else:
            status = "not_established"

    return {
        "fragment": FRAGMENT_ID,
        "checker": CHECKER_ID,
        "status": status,
        "canonical_contract_hash": canonical_hash,
        "reference_proposition_sha256": reference_digest,
        "theorem_proposition_sha256": theorem_digest,
        "bridge_inventory": bridge_inventory,
        "checks": checks,
        "unsupported_features": sorted(set(unsupported)),
        "boundary": ANCHOR_BOUNDARY,
    }
