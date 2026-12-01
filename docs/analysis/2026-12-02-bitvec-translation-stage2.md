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
||||||| parent of 55ebaaf (Integrate bv64 candidates end to end: ingest bypass and scoped ofReduceBool allowance)


## Stage 4 addendum: E2E integration findings (2026-12-02)

End-to-end witness runs on the real bridge (this session, lake build with
the pinned v4.15.0 toolchain):

1. **mumei-side export (real)**: a `semantics: bitvec` division atom
   (`ensures: (x / y) * y + (x % y) == x`) goes genuinely Z3-unknown after
   the 10 s budget — Euclidean division is nonlinear-hard — and the emitted
   escalation bundle carries `encoding: "bv64"` plus the stage-3 lemma hash.
   Division sits outside the supported slice, so the renderer correctly
   skips it: the skip path is part of the contract.
2. **Bridge positive witness**: a schema-valid bundle carrying an in-slice
   bv64 candidate (`(x * y) & 1 == (x & 1) * (y & 1)`) ingests, renders a
   `BitVec 64` theorem, compiles under `lake build`, is closed by
   `bv_decide` in ~1 s, and the exported certificate flips the atom to
   `lean_verified` / `status: verified`.
3. **Negative control**: the same shape with the parity inverted
   (`== 1 - ((x & 1) * (y & 1))`) fails the build — `bv_decide` refutes it —
   and the atom stays `unknown`, never certified.

**Z3-unknown induction reality**: Z3-BV proves every algebraic in-slice
identity probed (parity, mod-2⁸/2¹⁶ multiplication correctness, cube
expansion, deep chains, carry-split addition). Natural unknown candidates
arise from nonlinear-hard fragments (division, cubed multiplication) that
are themselves outside the slice — so the positive intersection is narrow
and the synthetic-bundle witness (leg 2/3) is the honest vehicle for the
bridge half of the pipeline, exactly as the stage-4 plan anticipated.

**Two integration gaps found and fixed**:
- Ingest previously ran the Int translation on bv64 candidates, producing
  misleading partial markers; bv64 candidates now bypass Int translation
  and report non-partial, with faithfulness deferred to the BitVec renderer.
- The kernel axiom audit rejected `Lean.ofReduceBool`, which is intrinsic
  to every `bv_decide` proof (verified SAT-certificate reflection). The
  allowance is scoped to bv64 atoms only, and the full axiom list stays
  recorded in the certificate — the trust-base widening is disclosed, not
  hidden. This is the one semantic policy decision of stage 4 and is
  called out for explicit review.

## Stage 0 addendum: variable shifts and signed division support (2026-12-02)

Per the structural lemma lane scoping report's stage-0 recommendation:

- Variable shift amounts are now rendered (`x <<< n` with a `BitVec` amount).
  Probe-verified semantics match: overshift yields 0 in both Lean and the Z3
  `bvshl` encoding mumei verifies against — there is no mod-64 wrap.
- Division and modulo are rendered through the signed `BitVec.sdiv` /
  `BitVec.srem` primitives — infix `/` on `BitVec` is unsigned and would
  silently re-encode the obligation. Goals that must reason about division
  results still SAT-time-out the bitblaster (such candidates stay unproven,
  which is honest), but division in definitional or hypothesis positions —
  the dominant shape in real contracts — closes.

E2E witnesses on the real bridge (pinned toolchain):

- fp_mul shape (division-overflow idiom in requires, `(a*b)/10000` body
  binding, definitional ensures): **lean_verified** in ~3 s.
- variable shift (`result == x << n` with `n < 64` bounded): **lean_verified**.
- negative control (definitional equality broken by `+ 1`): stays `unknown`,
  never certified.

## Stage 1 probe verdict: division elimination is a dead end for bitblast verification

Width-scaling probe on `(x / y) * y ≤ x` (the simplest division fact):
width 8 proves in seconds; width 16 already SAT-times-out. The cliff sits
between 8 and 16 bits, so verifying division-elimination lemmas by
bitblasting cannot scale to 64 bits — the only remaining route would be
hand-written structural proofs over BitVec algebra (research-grade, no
mathlib precedent), which is deferred. Practical consequence: the
definitional-position tolerance shipped in stage 0 is the effective
ceiling for division in the bv_decide lane; contracts that need division
*reasoning* verified belong to a future human-lemma lane or Z3-side work.
