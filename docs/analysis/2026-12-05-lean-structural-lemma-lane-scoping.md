# Lean structural lemma lane — scoping

Date: 2026-12-05
Status: docs-first investigation/scoping only; implementation prohibited

## Boundary

This document scopes a lane for structural lemmas in the mumei-lean bridge. It does not implement Lean proofs, modify the bridge, change verdicts, or claim correctness, adequacy, soundness, completeness, semantic equivalence, defect absence, approval, authenticity, or outcome quality.

## Current connection points

The existing bridge already has a disciplined evidence boundary:

- `mumei-core/src/escalation.rs` registers Lean as an evidence-file backend. Backends communicate through evidence files, not in-process trust.
- `mumei-core` freshness-checks `translator_version` and `bridge_lemma_hash` before applying `lean_verified` evidence.
- `bridge_lemma_catalog.json` is the single source of truth for translator version and obligation-class bridge lemmas; `scripts/sync_contract_constants.py` derives and propagates `bridge_lemma_hash` into the Lean repo, mumei core, fixtures, and documentation.
- `scripts/bridge.py`, `scripts/expr_translator.py`, `scripts/bv64_translator.py`, `MumeiLean/CertWriter.lean`, and generated proof modules form the current escalation/evidence pipeline.
- `scripts/external_proof.py` admits external proof scripts or witness lemmas for an atom, but this is per-obligation evidence, not a structural metatheory lane.
- The existing catalog indexes lemmas by obligation class. Those lemmas discharge or support verification obligations; they do not by themselves formalize properties of the translator/rendering pipeline.

## Structural lemma candidates

Two example families have different feasibility profiles:

| family | example property | feasibility notes |
|---|---|---|
| substitution invariance | substitution preserves well-formedness/evaluation under a declared expression model and binding rules | plausible as a Lean metatheory lane if a small formal expression model is introduced or reused |
| rendered digest stability | equal canonical abstract syntax/render inputs imply equal rendered bytes/digest; digest changes only under declared representation changes | requires a Lean model of the renderer or a generated renderer spec; cannot be proved directly about Python implementation without an additional equivalence boundary |

The second is weaker as a near-term pilot because the production renderer is Python/Rust-side. A Lean proof about a separate model says nothing about implementation fidelity unless the model is generated from, checked against, or otherwise joined to the implementation. That join itself must be evidence-bound and versioned.

## Structural lane options

| option | design | strengths | risks/costs |
|---|---|---|---|
| A. extend obligation-class catalog | add structural lemma names as another obligation class | uses existing hash/sync machinery | category confusion: structural metatheory is not an atom obligation |
| B. separate structural lemma catalog | version a distinct catalog of metatheory lemmas and hash it separately | clean vocabulary and freshness boundary | requires sync/audit surface design |
| C. generated renderer model | generate a Lean model of the rendering pipeline and prove digest stability inside it | makes rendered-digest properties formally meaningful | large build/migration cost; model/implementation fidelity still external |
| D. proof-certificate integration | expose structural lemma coverage in proof certificates | consumers can freshness-check usage | risks overclaiming; certificates already carry trust-sensitive verdict metadata |
| E. audit-only lane | build structural lemmas and report coverage/failures without changing verdicts | safest first slice | does not strengthen verification verdicts directly |

## Recommended first slice

Recommended: **B plus E**.

1. Define a separate `structural_lemma_catalog.json` rather than overloading `bridge_lemma_catalog.json` obligation classes.
2. Start with a narrow expression model sufficient for substitution invariance.
3. Prove a small closed set of structural lemmas in Lean and report exact lemma names, module paths, digest of catalog, Lean toolchain, and build result.
4. Keep the lane audit-only initially: it must not change `lean_verified`, proof certificate verdicts, or acceptance outcomes.
5. Treat rendered digest stability as a second-stage candidate only after a generated or otherwise evidence-bound renderer model exists.

## Required vocabulary boundary

Suggested outcome classes for a future lane:

- `kernel_checked` — Lean kernel accepted the stated lemma in the pinned environment;
- `not_established` — proof/build/evidence incomplete;
- `outside_scope` — property depends on implementation fidelity or semantics not represented in the Lean model;
- `stale` — catalog/toolchain/hash does not match the current pin.

These classes are structural-evidence states only. They must never be collapsed into `verified` program correctness.

## Open design questions for implementation planning

- exact expression AST scope: arithmetic only, Boolean connectives, quantifiers, arrays, calls, or a smaller first fragment;
- capture-avoiding substitution representation: named variables with alpha-renaming versus locally nameless/de Bruijn representation;
- whether substitution invariance means evaluation preservation, well-formedness preservation, or both;
- renderer model ownership and generated-code provenance;
- whether structural catalog hashes join the existing `bridge_lemma_hash` or use a separate freshness pin;
- consumer-visible evidence schema and fail-closed behavior.

## Feasibility conclusion

A structural lemma lane is feasible because the bridge already has versioned evidence and lemma-catalog infrastructure. Substitution invariance is the better first pilot. Rendered digest stability is not yet directly meaningful as a Lean property of the production renderer; it first needs a formal renderer model and an explicit model/implementation join.

## Non-goals

Do not claim compiler correctness, translator soundness, runtime correctness, semantic equivalence, authenticity, defect absence, approval, or outcome quality from structural lemmas alone.
