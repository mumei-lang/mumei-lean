# Translator Replay Evidence and Acceptance Surface

This document defines the Horizon-1 evidence boundary for the mumei → Lean translator. It is intentionally narrow: it makes translator input/output pairs replayable and makes acceptance dimensions explicit without claiming production translator correctness.

## Scope boundary

The artifacts here **do not prove production translator correctness**. In particular:

- a successful `lake build` is kernel acceptance of generated Lean output, not evidence that the generated output is semantically equivalent to the Mumei obligation;
- semantic equivalence is `not_established` unless explicit pair-level evidence is attached;
- current translator metadata is a freshness/compatibility check, not correctness evidence;
- a passing kernel axiom audit constrains proof dependencies, but does not establish translator semantics;
- agent-generated proof text is always candidate input until deterministic acceptance gates pass. Proof provenance alone never promotes a candidate;
- bounded integer semantic correspondence is only a narrow structural pilot. It is distinct from semantic equivalence and never establishes production translator correctness.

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
| `semantic_correspondence` | whether the optional bounded-integer canonical anchor was present, independently recomputed, and `established` |
| `translator_current` | whether the artifact matches the current translator version and bridge lemma hash |
| `axiom_audit` | whether the kernel axiom audit passed for the theorem |
| `proof_origin` | whether proof text was deterministic, tactic-search-derived, or agent-generated candidate input |
| `replay_integrity` | whether the recorded canonical input/output digests still match |
| `certificate_promotion` | whether deterministic certificate-promotion gates are satisfied |
| `production_correctness_claim` | whether production translator correctness is established for the pair |

`certificate_promotion` can be `permitted` while `production_correctness_claim` remains `not_established`. That is deliberate: certificate promotion records that the generated Lean artifact passed deterministic gates; it is not a global correctness proof for the translator. In v1 the checker reports explicit semantic evidence as its own dimension but does not verify that evidence, so even `semantic_equivalence = established` does not upgrade `production_correctness_claim`.

The v1 replay-pair input does not propagate per-atom `evidence_generation`
metadata. `certificate_promotion` here is therefore not a semantic-generation
acceptance decision and must not be used as a substitute for the strict
`.lean-cert.json` export gate: legacy or unknown-generation evidence remains
outside consumer-grade promotion until replay evidence carries exact-v1
metadata and the checker can fail closed on it explicitly.

By default the checker exits nonzero if any pair is blocked or any atom was omitted from the replay pairs. Use `--report-only` to inspect blocked or incomplete evidence without using the result as a gate.

### Recording a historical claim

```sh
python scripts/check_translator_acceptance.py evidence.json --claim-dir acceptance-run
```

`--claim-dir` is an alternative to `--output`. It runs the acceptance
checker and writes `report.json`, three input manifests, and finally
`claim.json` in a new directory. Existing directories are not overwritten;
without this option, the checker never writes a claim. This runs the replay
acceptance checker, not the earlier kernel build or axiom audit whose results
the replay evidence records.

`claim.json` follows the [external check claim schema](../schema/external-check-claim.schema.json).
It hashes these exact byte sequences with SHA-256 (lowercase hexadecimal):

| Claim field | Bytes |
|---|---|
| `artifact_sha256` | Original replay file, as read and validated by this invocation |
| `toolchain_sha256` | `toolchain.json`: the expected translator version and bridge lemma hash used by the checker, the byte digest of the local integer inventory read (or null), and the Python implementation/version |
| `options_sha256` | `options.json`: effective `report_only` setting (which affects exit status, not the reported outcome) |
| `profile_sha256` | `profile.json`: the checker policy version, report schema, and the blocking reasons classified as incomplete |
| `provenance.report_sha256` | Written `report.json`, including its final newline |

Each manifest is UTF-8 JSON with recursively sorted keys, compact separators,
ASCII escapes, and one trailing LF. Do not reserialize it when comparing its
digest. The checker uses the expected translator metadata and exit policy from
those manifest bytes, and classifies the report with the recorded profile.
Bump the profile version when changing the acceptance or outcome policy.
The files emitted with a claim describe that run, not an independent
snapshot of today's inputs. Consumers must select their current inputs
separately. Drift in the translator version or bridge lemma hash contributes
to the general `stale` state in Claim Book; the checker still reports
`stale_translator_or_bridge_inventory` for incompatible replay evidence. A
matching key is `freshness_only`, not a repeat run or a verified outcome.

The claim reports `failed` for a definite blocker, even if other pairs are
incomplete. Otherwise, missing or errored kernel/audit results, omitted pairs,
or zero evaluated pairs are `inconclusive`; only a nonempty run without
blockers or omissions is `passed`. Invalid replay input emits no claim.
The existing report and exit-code rules are unchanged.

## Horizon-2 bounded integer semantic anchor pilot

`scripts/bridge.py --canonical-contract-report PATH` optionally accepts a `mumei.canonical-contract-report/v1` artifact and adds two coupled fields to each replay pair:

- `canonical_contract`: the atom's canonical-contract hash, exact hash algorithm/scope, atom content hash, surface clauses, warnings, and elaborated canonical object. The checker also requires the translator input's optional atom content hash to match, so the contract anchor cannot be silently detached from the source atom identity carried by the replay pair;
- `semantic_anchor`: deterministic checker output for `bounded_integer_arithmetic/v1`.

The pilot fragment is deliberately small: integer literals, plain `i64` parameters, addition/subtraction, comparisons, conjunction, and the generated single-line contract theorem shape. Loops, arrays/indexing, quantifiers, effects/state transitions, non-`i64` signatures, unlowered clauses, and every other feature are outside scope and fail closed. The checker independently reparses canonical source clauses, replayed translator input, the generated theorem proposition, and the full TranslatorIR implication goal. It also recomputes the canonical object hash using `sha256(canonical-contract-json-v1)` and records only relevant integer-bounds inventory helper candidates.

`semantic_anchor.status = established` means only that this restricted structural correspondence held for the pair. It does **not** mean semantic equivalence, body-semantics or execution correctness, proof adequacy, or production translator correctness. A canonical hash mismatch yields `stale`; unsupported features yield `outside_scope`; other mismatches yield `not_established`. When canonical evidence is attached, the acceptance checker recomputes the anchor from the current inventory bytes and evidence pair. Any drift between the recorded and recomputed anchor blocks certificate promotion. Agent-generated candidates still require the independent deterministic kernel/replay/axiom gates; neither proof provenance nor this structural anchor is sufficient by itself.

## First versioned bridge inventory: integer bounds

`bridge_inventory/integer_bounds.v1.json` is the first versioned bridge inventory area. It inventories the bounded-integer arithmetic helper lemmas already committed in `MumeiLean.Algebra` and `MumeiLean.AdvancedPatterns`.

The inventory is `inventory_only` metadata:

- `kernel` evidence records that the helper theorem is checked by the committed Lake library build;
- `semantic_equivalence` remains `not_established` for every entry in v1;
- `axiom_audit` remains `not_run` because no theorem-specific audit is attached to inventory entries yet;
- the entry-level boundary states that helper inventory metadata is not production translator correctness, semantic preservation, or proof-adequacy evidence.

The bridge references this inventory by path and byte digest in replay evidence. The bounded-integer semantic anchor also records selected helper candidates from this inventory, but recording or reusing a helper candidate is still not semantic-equivalence evidence. The inventory is additive and versioned; consumers must match both `inventory_id` and `inventory_version` rather than treating the file as a production-correctness claim.
