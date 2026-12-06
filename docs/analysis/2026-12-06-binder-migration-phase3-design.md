# Binder migration phase-3 design — structural lemma lane

Date: 2026-12-06
Status: docs-first design only; no implementation. Implementation requires
design review first (orchestrator ordering). v0.7.4 readiness framing.

## Boundary

This document designs how the structural lemma lane could extend beyond the
binder-free fragments of phases 1–2 toward expressions with binders
(quantifiers/lambdas). It implements nothing, changes no verdict, and claims
no production translator correctness, soundness, semantic equivalence,
approval, defect absence, or outcome quality. Binder migration is the
highest-risk change the lane has faced: representation choice is nearly
irreversible once downstream evidence pins theorem shapes.

## Why binders are the hard boundary

Phases 1–2 are deliberately binder-free: substitution is total and capture
is impossible because no variable-binding construct exists. The moment a
binder enters the model, naive substitution becomes **unsound** — `subst`
can capture variables — and every phase-1/2-style invariant becomes false as
stated. Any phase-3 design that preserves the old statements verbatim is
therefore automatically wrong; the lemmas themselves must change shape.

## Representation options

| option | substitution correctness cost | Lean 4 mechanization cost | axiom impact | honest assessment |
|---|---|---|---|---|
| **de Bruijn indices** | shifting/index arithmetic in every proof; off-by-one risk in human reasoning | moderate — no extra axioms, all structural recursion; mathlib has no ready-made lane for this fragment so everything is hand-rolled | none expected beyond current `propext` footprint | the standard correct choice for kernel-checked structural evidence |
| **locally nameless** | close/open operations; freshness side-conditions infect every statement | high — cofinite quantification machinery or hand-rolled freshness; many auxiliary lemmas | none expected, but more `propext`/`Classical` risk if freshness uses choice | better human ergonomics, worse audit minimalism |
| **named + capture-avoiding substitution with freshness generation** | looks simplest; is actually the worst: fresh-name generation needs a supply, making substitution non-deterministic or dependent on a global counter | very high — determinism must be proved or the operation axiomatized | real risk of needing `Classical.choice` | rejected — choice dependency would contradict the lane's minimal-axiom posture |
| **intrinsic/typed PHOAS or well-scoped de Bruijn** | elegant; indexes terms by scope | very high — dependent-type machinery fights the kernel in small proofs | none | overkill for an audit-only lane; revisit only if the fragment becomes typed |

**Recommendation: de Bruijn indices**, with well-scoped indexing deferred.
Rationale: audit-only evidence values kernel minimality and proof
transparency over authoring ergonomics; de Bruijn substitution is total,
deterministic, and axiom-free; every off-by-one error is caught by the
kernel rather than by convention.

## Proposed phase-3 fragment shape

A separate module `MumeiLean.StructuralLemmas.Binder` — phases 1–2 modules
stay untouched:

- `BTerm`: `bvar : Nat → BTerm` (de Bruijn index), `fvar : String → BTerm`
  (free variables stay named — parameters, not binders), `lam`, `app`,
  plus the arithmetic/boolean leaves only if needed for the pilot lemmas;
- `shift : Nat → Nat → BTerm → BTerm` (index shifting with cutoff) and
  `substBvar : Nat → BTerm → BTerm → BTerm` as total recursive functions;
- pilot lemma families, in ascending risk order:
  1. `shift_shift` interaction laws (no substitution yet — pure index arithmetic);
  2. `subst_shift` cancellation: shifting then substituting the shifted
     variable away is the identity — the fundamental capture-freedom witness;
  3. substitution composition under disjointness conditions;
  4. renderer injectivity for the binder fragment, following the phase-2
      pattern (operands embedded in full, no erased positions);
- no alpha-equivalence as a propositional layer in the first slice: de
  Bruijn representation makes alpha-equivalence *definitional*, which is
  exactly the point of choosing it — say this in evidence boundaries instead
  of proving it.

## Axiom-impact expectations

Target remains a cataloged-exact axiom set. Expected: `propext` only, as in
phase 2, because `simp` and `if` reasoning pull it in regardless of
fragment. Any appearance of `Classical.choice` or `Quot.sound` is a design
failure signal and must trigger review, not silent cataloging — propose this
as a written gate rule in the implementation phase.

## Catalog and validation implications

- v2 catalog rows only for kernel-checked binder lemmas; v0/v1 stay
  immutable (the additive-versioning rule already test-enforced in CI);
- `fragment` strings must name the representation honestly, e.g.
  `debruijn_binder_fragment`, never a generic "binder support" claim;
- the axiom-audit script needs no structural change: it audits whatever
  the catalog lists, and unexpected-axiom failure is already fail-closed.

## Explicit non-goals for phase 3

No alpha-equivalence as a separate proposition, no beta-reduction semantics,
no typed binding, no production translator linkage, no capture-avoiding
substitution over named representations, and no claim that de Bruijn
structural evidence says anything about any real compiler or translator.

## Open decision for review

The one decision this design deliberately leaves open: whether free
variables stay named (hybrid, recommended above) or also become indexed.
Hybrid keeps continuity with phases 1–2 substitution types; fully-indexed is
purer but discards the phase-1/2 statement shapes entirely. Reviewer input
is requested on this single point before implementation.
