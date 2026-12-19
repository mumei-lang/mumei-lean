# Translator Replay Evidence and Acceptance Surface

This document defines the Horizon-1 evidence boundary for the mumei → Lean translator. It is intentionally narrow: it makes translator input/output pairs replayable and makes acceptance dimensions explicit without claiming production translator correctness.

## Scope boundary

The artifacts here **do not prove production translator correctness**. In particular:

- a successful `lake build` is kernel acceptance of generated Lean output, not evidence that the generated output is semantically equivalent to the Mumei obligation;
- semantic equivalence is `not_established` unless explicit pair-level evidence is attached;
- current translator metadata is a freshness/compatibility check, not correctness evidence;
- a passing kernel axiom audit constrains proof dependencies, but does not establish translator semantics;
- agent-generated proof text is always candidate input until deterministic acceptance gates pass.

The same boundary text is encoded in `schema/translator-replay-evidence.schema.json`, `schema/translator-acceptance-report.schema.json`, and the tests so future consumers cannot silently collapse these dimensions.

## Replayable evidence artifact

`scripts/bridge.py --replay-evidence PATH` writes `mumei-lean.translator-replay-evidence/v1`.

Each emitted theorem gets one pair containing:

- canonical Mumei-side input fields (atom and module identity, `requires`, `ensures`, optional body expression, fragment tags, encoding, original Z3 status, escalation reason, and proof hash);
- canonical generated-output fields (Lean module, theorem name, theorem source, TranslatorIR goal, lowering rules, and binder mapping);
- `sha256-canonical-json-v1` digests of both sides so a consumer can replay the exact input/output pair. Canonical JSON is UTF-8 JSON with object keys sorted recursively, no insignificant whitespace, and arrays kept in their recorded order;
- proof-origin provenance (`deterministic_bridge`, `tactic_search`, `agent_generated_candidate`, or `external_candidate`);
- acceptance inputs for kernel status, axiom-audit status, manual-lemma state, and partial-translation state;
- an explicit `semantic_equivalence` field. The bridge currently emits `not_established`; it never infers semantic preservation from compilation.

Pairs that cannot be rendered are listed under `omitted` rather than silently dropped.

## Acceptance report surface

`scripts/check_translator_acceptance.py EVIDENCE.json` validates the replay evidence structurally and emits `mumei-lean.translator-acceptance-report/v1`.

Each result keeps these dimensions separate:

| Dimension | Meaning |
|---|---|
| `kernel_acceptance` | whether the generated theorem was accepted by the Lean kernel for this run |
| `semantic_equivalence` | whether explicit semantic-preservation evidence exists for this pair |
| `translator_current` | whether the artifact matches the current translator version and bridge lemma hash |
| `axiom_audit` | whether the kernel axiom audit passed for the theorem |
| `proof_origin` | whether proof text was deterministic, tactic-search-derived, or agent-generated candidate input |
| `replay_integrity` | whether the recorded canonical input/output digests still match |
| `certificate_promotion` | whether deterministic certificate-promotion gates are satisfied |
| `production_correctness_claim` | whether production translator correctness is established for the pair |

`certificate_promotion` can be `permitted` while `production_correctness_claim` remains `not_established`. That is deliberate: certificate promotion records that the generated Lean artifact passed deterministic gates; it is not a global correctness proof for the translator. In v1 the checker reports explicit semantic evidence as its own dimension but does not verify that evidence, so even `semantic_equivalence = established` does not upgrade `production_correctness_claim`.

By default the checker exits nonzero if any pair is blocked or any atom was omitted from the replay pairs. Use `--report-only` to inspect blocked or incomplete evidence without using the result as a gate.

## First versioned bridge inventory: integer bounds

`bridge_inventory/integer_bounds.v1.json` is the first versioned bridge inventory area. It inventories the bounded-integer arithmetic helper lemmas already committed in `MumeiLean.Algebra` and `MumeiLean.AdvancedPatterns`.

The inventory is `inventory_only` metadata:

- `kernel` evidence records that the helper theorem is checked by the committed Lake library build;
- `semantic_equivalence` remains `not_established` for every entry in v1;
- `axiom_audit` remains `not_run` because no theorem-specific audit is attached to inventory entries yet;
- the entry-level boundary states that helper inventory metadata is not production translator correctness, semantic preservation, or proof-adequacy evidence.

The bridge references this inventory by path and byte digest in replay evidence. The inventory is additive and versioned; consumers must match both `inventory_id` and `inventory_version` rather than treating the file as a production-correctness claim.
