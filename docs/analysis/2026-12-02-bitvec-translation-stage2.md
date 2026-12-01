# BitVec escalation translation — stage 2 design record

Date: 2026-12-02. Companion to mumei#1631 (stage 1, encoding disclosure
schema). Implements the mumei-lean bridge side of the BitVec bridge gap
(Wave 5 step 3).

## Decision: dedicated BitVec 64 rendering, never Int fallback

BV(64) escalation candidates carry fixed-width wrapping semantics — the
encoding is part of the obligation, not an implementation detail. Rendering
them over Lean `Int` (unbounded arithmetic) cannot express bitwise or
wrapping contracts, and an elaboration-failing theorem would block the
whole generated build. Candidates therefore get a dedicated renderer:
anything inside the supported scalar slice becomes a `BitVec 64` theorem
closed by `bv_decide`; anything outside the slice is skipped entirely and
stays an open obligation, which is conservative and honest.

## Supported slice (additive)

- arithmetic `+` `-` `*` (wrapping `BitVec` instances), unary minus
- bitwise `&` `|` `^` (`&&&` / `|||` / `^^^` in Lean)
- shifts `<<` with natural-literal amounts only
- comparisons in signed i64 form, equality, boolean connectives
- body semantics `result = <body>` when the body is scalar arithmetic

## Explicit exclusions and why

- `/` `%`: 64-bit division circuits time out the bitblaster (probe: SAT
  solver timeout on `(x / y) * y ≤ x`); signed division adds further
  semantic complexity
- `>>`: the sign semantics of mumei arithmetic-shift (`bvashr`) versus
  Lean `sshiftRight` support inside `bv_decide` need a dedicated probe —
  a wrong choice here silently changes the obligation
- variable shift amounts: `BitVec` shift operations take `Nat` amounts;
  `BitVec.toNat` conversions leave the supported bitblasting fragment
- arrays, strings, quantifiers, calls, lambdas: outside flat scalar
  arithmetic by construction

## Signedness trap (the central correctness point)

Lean's infix `<`/`<=` on `BitVec` is the UNSIGNED ordering, while mumei
BV(64) semantics is signed (`bvslt`/`bvsle`). Using the infix form would
silently re-encode every comparison. All comparisons are therefore rendered
through explicit `BitVec.slt`/`BitVec.sle` predicates (with operands swapped
for `>`/`>=`, since no `sgt`/`sge` predicates exist).

## Precedence fidelity

The translator re-implements the mumei Pratt parser binding powers exactly
(`mumei-core/src/parser/expr.rs`): `*` > `+`/`-` > `<<` > `&` > `^` > `|` >
comparisons > `==`/`!=` > `&&` > `||`. Chained comparisons are rejected
conservatively rather than mis-parsed.

## Int-lane safety

The tokenizer now recognizes `&` `|` `^` `<<` `>>` as operators instead of
unknowns. To preserve the partial-translation honesty gate in the int lane,
the generic int emitter marks these tokens partial — they never pass
through as invalid Lean without the partial marker. Full offline suite:
584 passed, no regression.

## Probes backing the design

On leanprover/lean4:v4.15.0 (the pinned toolchain):

- `theorem (result x : BitVec 64) : (BitVec.sle 0 x = true) ∧ ... → result = x + x → (result &&& 1) = 0` — proved by `bv_decide`
- negative control: the same shape with `(result &&& 1) = 1` is refuted with
  a concrete counterexample — false obligations cannot slip through
- `BitVec.ofNat`-heavy literal arithmetic-shift shapes error with "None of
  the hypotheses are in the supported BitVec fragment" — motivates the `>>`
  exclusion above

## Out of scope (stage 3+)

lemma hash versioning for bv64 obligations, `bv_decide` normalization
tactics beyond the default, `>>` support, division fragment research,
E2E negative-control lane in mumei-demo.

## Stage 3 addendum: lemma hash versioning (this PR series)

The bridge lemma catalog gains a `bitvector_obligation` class anchored on
`Std.Tactic.BVDecide.bv_decide` — the proof procedure this class depends
on. Because `bridge_lemma_hash` is derived from the catalog, this is the
versioning event that marks the semantic change: certificates minted before
the bv64 renderer existed become `stale_translator` and regenerate on the
next verification pass, so no cert can be accepted under semantics different
from the ones it was minted with. Constants are regenerated with
`scripts/sync_contract_constants.py --write` across mumei-lean, mumei and
mumei-agent in lockstep (three coordinated PRs).
