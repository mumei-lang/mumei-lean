# Lean harness contract

This contract defines `mumei-lean` as the deep-proof verifier module for
Mumei obligations that Z3 returns as `unknown`. It narrows the broader
[`BRIDGE_HARNESS_SPEC.md`](BRIDGE_HARNESS_SPEC.md) into the artifact-level
contract that callers can use to validate inputs, generated Lean, `lake build`,
`.lean-cert.json`, and summary JSON outputs.

The cross-project roadmap is the sole upper roadmap. This contract uses the canonical field names `harness_contract`, `intent_fidelity`, `artifact_paths`, `budget_policy_fingerprint`, and `lean_verified` without aliases. The docs-sync and code-surface contract is pinned by `tests/test_contract_vocabulary.py` so `lean_verified`, `stale_translator`, `translator_version`, and `bridge_lemma_hash` do not drift. The test covers docs text, Python bridge code constants (`scripts/export_cert.py` `TRANSLATOR_VERSION` / `BRIDGE_LEMMA_HASH` ↔ document pinned values), and code-surface alias drift in docstrings, argparse help, and user-visible output strings across `scripts/export_cert.py`, `scripts/bridge.py`, `scripts/ingest_cert.py`, and `scripts/bridge_harness.py`.

## Distributed bundle consumer procedure

When consuming a distributed proof bundle, use `artifact_paths` to locate the
per-module certificate and source, then select the module and atom from
`lean_provenance`. Confirm `z3_check_result == "lean_verified"` and verify the
entry's `translator_version`, `bridge_lemma_hash`, and `manual_lemma_reason`.
Re-run the packaged certificate with:

```bash
mumei verify-cert <certificate> <source> --strict
```

If the mumei acceptance path is configured to accept Lean-proved atoms, pass
`--allow-lean-verified` explicitly as well. The certificate and provenance must
agree with the current translator contract; otherwise the result is
`stale_translator` and must remain unproven.


## Unknown obligation bridge contract

The only promoted Lean path is:

1. Scan mumei proof certificates for atoms whose `z3_result_class == "unknown"` or `z3_check_result == "unknown"`; `status == "unknown"` or an `escalation_reason` alone is not a Lean candidate.
2. Translate each candidate to generated Lean with `translator_ir` metadata, `logic_fragment_tags`, and any `manual_lemma_reason` preserved.
3. Run `lake build` for the generated target unless the command is explicitly in `--no-build` dry-run mode.
4. Export `.lean-cert.json` with `lean_result_metadata` and the top-level atom fields `translator_version` and `bridge_lemma_hash`.
5. mumei accepts `lean_verified` only when both the source atom and `lean_result_metadata` match the current `translator_version` and `bridge_lemma_hash`; any mismatch is `stale_translator` and must not be treated as proven.

Field handling is fixed:

| Field | Meaning |
| --- | --- |
| `z3_result_class` | Normalized solver class used for routing; only `unknown` is a Lean escalation candidate. |
| `escalation_reason` | Why Z3 could not close the obligation, such as timeout/resource limits, quantified reasoning, recursion, or a domain-specific fragment. |
| `logic_fragment_tags` | Ordered fragment tags used for bridge lemma selection, metrics, and mumei certificate parity. |
| `translator_ir` | Typed lowering contract emitted into generated Lean and copied into `.lean-cert.json` for mumei-side auditing. |
| `manual_lemma_reason` | Stable reason a generated theorem needs human lemma work; dry runs should emit `manual_lemma_required`, not `lean_verified`. |
| `kernel_axioms` / `axiom_audit` | Kernel-reported axioms and the effective audit status (`passed`, `rejected`, or `error`) for an audited theorem. |
| `raw_axiom_audit_status` / `axiom_audit_policy` | Audit status before the scoped allowance, and the policy identifier. |
| `encoding` / `scoped_allowance_applied` / `scoped_allowance_reason` | Legacy audited encoding selector and disclosure of any scoped allowance. The selector must agree with exact-v1 `evidence_generation` when present, but only the structured metadata is generation evidence for semantic-sensitive consumers. |
| `axiom_audit_theorem` / `axiom_audit_module` | Declaration and import actually queried in the pinned Lean build, distinct from any underlying witness lemma. |
| `lean_toolchain` | Pinned Lean toolchain in the certificate envelope; `null` if the bridge did not verify a pin. Legacy `lean_version` is unchanged. |
| `stale_translator` | mumei-side rejection when `translator_version` or `bridge_lemma_hash` differs from the current mumei/mumei-lean contract. |

Current contract constants are `translator_version = mumei-lean-translator-ir-v2` and `bridge_lemma_hash = 849a80d4e0bbf5ffaa418b0bb2252d8adaee550d84f707ebacb251883de56136`.

## Evidence-generation input gate

The bridge understands only exact `mumei.evidence-generation/v1` per-atom
metadata. A certificate, proof bundle, or escalation bundle containing an
unsupported schema value or malformed/unrepresentable v1 object is rejected
before translation; the consumer must not ignore the semantic-bearing object.
Candidate scanning/building without certificate export is non-promoting
independent recheck and may use a legacy certificate as unknown-generation
input. Writing `.lean-cert.json` is semantic-sensitive evidence production, so
every consumed atom must carry valid current metadata; legacy absence fails
closed and is never recorded as a default mode. See
[`BRIDGE_HARNESS_SPEC.md`](BRIDGE_HARNESS_SPEC.md#evidence-generation-consumer-gate)
for the full consumer classification and evidence-pin comparison caveats.

## Bridge acceptance invariant

The bridge is a complement for Z3 `unknown` obligations only. A candidate can be promoted to `lean_verified` when all of these hold:

1. The source atom was routed from `z3_result_class == "unknown"`, `z3_check_result == "unknown"`, or `escalation_reason == "spurious_candidate"`.
2. Generated Lean builds successfully without unresolved manual-lemma placeholders.
3. The exported atom and `lean_result_metadata` both carry the current `translator_version`.
4. The exported atom and `lean_result_metadata` both carry the current `bridge_lemma_hash`.
5. The kernel-reported axiom set contains only `propext`, `Classical.choice`,
   and `Quot.sound`, with one exception: `Lean.ofReduceBool` is allowed when
   exact-v1 `evidence_generation.semantic_model.integer_encoding` is `bv64`
   and it is the only extra axiom. The legacy `encoding` selector alone is not
   generation evidence and cannot establish the exception. The exception covers
   `bv_decide` kernel reflection, not integers, unknown generation,
   missing/other encodings, or `Lean.trustCompiler`. A disallowed axiom rejects promotion; missing theorem
   output, a failed audit process, or a timeout records `error` and blocks
   promotion. Dry runs and builds that cannot run because Lake is missing
   promote nothing.

Audited atoms carry this metadata in `lean_result_metadata` and its
`lean_metadata` alias, or in `lean_dual_check` for Z3-unsat dual checks.
`<out-dir>/axiom_audit.json` maps each queried theorem to its raw
`status`, `axioms` and `disallowed`, plus `effective_audit_status` and
the scoped allowance fields. `--summary-json` counts effective results under
`axiom_audit`. See the [consumer procedure](CONSUMER_AXIOM_AUDIT_PROCEDURE.md)
for independent recomputation and optional live re-audit.

The bridge audits one Lean module per invocation. After an aggregate build
fails, it rebuilds each module before its audit; a module that does not build
in this run is marked as an error and is never audited from a previous run's
artifacts. Audit logs are written to
`<out-dir>/axiom_audit_logs/<module-with-dots-replaced-by-underscores>.log`;
module rebuild logs use the same path with a `.build.log` suffix.

If either `translator_version` or `bridge_lemma_hash` differs from the current mumei/mumei-lean contract, the failure condition is `stale_translator`. `sat`, `unsat`, parser failures, audit/spec issues, and ordinary mumei-agent findings are never upgraded by this bridge.

The optional `--replay-evidence` artifact and its acceptance report are additional audit evidence, not a widened promotion rule. They separate kernel acceptance, semantic equivalence, bounded-integer semantic correspondence, translator freshness, axiom-audit status, replay integrity, and agent-generated candidate provenance. `--canonical-contract-report` can anchor a narrow bounded-integer pilot, but that correspondence is structural only. They never claim production translator correctness or semantic preservation unless explicit pair-level semantic evidence is present; see [`docs/TRANSLATOR_ACCEPTANCE_SURFACE.md`](TRANSLATOR_ACCEPTANCE_SURFACE.md).

## Lean fallback contract

The standard abs fixture is the reference path for fallback semantics:

| Case | Required metadata | Export rule |
| --- | --- | --- |
| Live generated theorem succeeds | `lean_module = "Generated.Std.Math.Abs"`, `lean_theorem_name = "Generated.Std.Math.Abs.abs_saturating_correct"`, `known_witness_used = false` | Atom may become `lean_verified`. |
| Known witness fallback succeeds | `lean_module = "MumeiLean.StdMathAbs"`, `known_witness_used = true`, fallback reason retained | Atom may be exported only with explicit fallback attribution. |
| `lake_missing` | Lake/toolchain unavailable | No atom becomes `lean_verified`; retry after toolchain setup. |
| `partial_translation` | Translator emitted incomplete obligation or body semantics | No atom becomes `lean_verified`; fix translator or add manual lemma. |
| `stale_translator` | `translator_version` or `bridge_lemma_hash` mismatch | No atom becomes `lean_verified`; regenerate with current bridge. |

`abs_saturating` is the canonical live case: the generated theorem is emitted
from i64::MIN saturation, non-negative, and negative branches, not from the
hand-written `MumeiLean.StdMathAbs` witness.

### Live generated theorem paths

The bridge ships twenty live generated theorem paths. Each lowers a Z3 `unknown`
(or spurious-candidate) atom to a generated Lean theorem that Lake builds with
`known_witness_used = false`:

- `std/math/abs.mm::abs_saturating`: `scripts/ingest_cert.py` lowers the
  saturating i64 body semantics into `generated/Generated/Std/Math/Abs.lean`,
  Lake builds `Generated.Std.Math.Abs.abs_saturating_correct`, and export
  records `known_witness_used = false`.
- `std/math/patterns.mm::bounded_mul_with_overflow_check`: complete
  `body_expr` lowering emits
  `Generated.Std.Math.Patterns.bounded_mul_with_overflow_check_correct`; Lake
  proves the nonlinear postcondition conjunction through mathlib-backed
  generated automation and export records `known_witness_used = false`.
- `std/crypto/primitives.mm::constant_time_eq_flag`: braced conditional
  `body_expr` lowering emits
  `Generated.Std.Crypto.Primitives.constant_time_eq_flag_correct`; Lake proves
  the deterministic 0/1 crypto-input witness with `known_witness_used = false`
  and no bridge lemma hash change.
- `std/algebra/finite_field.mm::ff_zero_eq_zero`: finite-field `ff_zero(p)`
  body lowering emits
  `Generated.Std.Algebra.Finite_field.ff_zero_eq_zero_correct`; Lake proves
  the equality witness through `MumeiLean.Algebra.ff_eq_refl` with
  `known_witness_used = false` and no bridge lemma hash change.
- `std/list.mm::verified_insertion_sort_ascending`: the
  sort ascending-preservation path lowers `forall(i, 0, n-1, arr[i] <= arr[i+1])`
  ensures to `MumeiLean.Sort.insertion_sort_ascending_bridge` backed by
  mathlib's `List.Sorted`. This is the fifth live generated theorem path.
- `std/math/patterns.mm::poly_bound_monotone`: single non-conjunction
  nonlinear-arithmetic body lowering emits
  `Generated.Std.Math.Patterns.poly_bound_monotone_correct`; Lake discharges the
  `result >= 0` postcondition on the perfect-square polynomial through
  `mumei_arith_deep` (nlinarith/positivity) with `known_witness_used = false`
  and no bridge lemma hash change. This is the sixth live generated theorem
  path.
- `std/list.mm::exists_pivot_partition`: the forall/exists quantifier
  alternation path emits `Generated.Std.List.exists_pivot_partition_correct`;
  Z3 reports `spurious_candidate` because the ∀∃ alternation is trigger
  sensitive, and Lake discharges it through
  `MumeiLean.Quantifiers.forall_exists_swap_of_finite` with an explicit identity
  choice witness, `known_witness_used = false` and no bridge lemma hash change.
  This is the seventh live generated theorem path.
- `std/math/patterns.mm::sum_nonneg_inductive`: the natural-number induction
  path emits `Generated.Std.Math.Patterns.sum_nonneg_inductive_correct`; Lake
  discharges the recursive nonnegativity obligation through
  `MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern` with
  `known_witness_used = false` and no bridge lemma hash change. This is the
  eighth live generated theorem path.
- `std/settlement.mm::rtgs_transfer_conservation`: the RTGS conservation path
  emits `Generated.Std.Settlement.rtgs_transfer_conservation_correct`; Lake
  discharges the balance-conservation goal with `mumei_arith`,
  `known_witness_used = false` and no bridge lemma hash change. This is the
  ninth live generated theorem path.
- `std/algebra/finite_field.mm::ff_mul_commutative`: the finite-field
  commutativity path emits
  `Generated.Std.Algebra.Finite_field.ff_mul_commutative_correct`; Lake
  discharges `ff_eq(result, ff_mul(b, a, p), p)` through
  `MumeiLean.Algebra.ff_mul_comm_eq` with `known_witness_used = false`. This is
  the tenth live generated theorem path, and its two commutativity lemmas are
  new catalog entries, so it bumps `bridge_lemma_hash`.
- `std/algebra/finite_field.mm::ff_mul_associative`: the finite-field
  associativity path emits
  `Generated.Std.Algebra.Finite_field.ff_mul_associative_correct`; Lake
  discharges `ff_eq(result, ff_mul(a, ff_mul(b, c, p), p), p)` by rewriting with
  `MumeiLean.Algebra.ff_mul_assoc_mod` and closing with
  `MumeiLean.Algebra.ff_eq_refl`, with `known_witness_used = false`. This is the
  eleventh live generated theorem path; both backing lemmas already exist, so it
  leaves `bridge_lemma_hash` unchanged.
- `std/algebra/finite_field.mm::ff_mul_add_distributive`: the finite-field
  distributivity path emits
  `Generated.Std.Algebra.Finite_field.ff_mul_add_distributive_correct`; no
  bridge lemma template covers the goal, so the deterministic tactic search
  (`scripts/tactic_search.py`, `docs/LEAN_TRANSLATOR_SPEC.md` §12) adopts
  `mumei_ff_mod` and Lake builds the regenerated theorem with
  `known_witness_used = false`. This is the twelfth live generated theorem path;
  the search only substitutes tactics, so `bridge_lemma_hash` is unchanged.
- `std/core_predicates.mm::predicate_guard_collapse`: the predicate-parametric
  guard-collapse path emits
  `Generated.Std.Core_predicates.predicate_guard_collapse_correct`; the goal is
  classically valid but closed by none of the arithmetic / modular / field
  candidates, so the widened ladder (§12.2) adopts `tauto` and Lake builds the
  regenerated theorem with `known_witness_used = false`. This is the thirteenth
  live generated theorem path; candidate order is learned from the pinned
  `data/tactic_search_history.json` as a deterministic permutation of the
  declared ladder, and `bridge_lemma_hash` is unchanged.
- `std/algebra/finite_field.mm::ff_pow_square_expands`: the modular
  exponentiation path emits
  `Generated.Std.Algebra.Finite_field.ff_pow_square_expands_correct`; no bridge
  lemma template covers it and `mumei_ff_mod` does not reach under the exponent,
  so the ladder tail entry `mumei_ff_pow` (§12.2) is adopted and Lake builds the
  regenerated theorem with `known_witness_used = false`. This is the fourteenth
  live generated theorem path; the search substitutes tactics only, so
  `bridge_lemma_hash` is unchanged.
- `defi/invariants.mm::cei_compliant_withdraw` / `guarded_state_update`: the
  `perform` statement-sequence path emits
  `Generated.Defi.Invariants.cei_compliant_withdraw_correct` /
  `guarded_state_update_correct`; `{ perform Eff.op…; <pure tail> }` bodies
  lower to the tail via `perform_statement_lowering` (spec §4.3) and Lake
  builds the regenerated theorems with `known_witness_used = false`. This is
  the fifteenth live generated theorem path; it adds no bridge lemma, so
  `bridge_lemma_hash` is unchanged.
- `concurrency/linear_ownership.mm::move_once` / `read_before_move`: the `let`
  statement-sequence path emits
  `Generated.Concurrency.Linear_ownership.move_once_correct` /
  `read_before_move_correct`; `{ let x = e; …; <tail> }` bodies substitute
  each binding into the tail via `let_statement_lowering` (spec §4.4) and
  Lake builds the regenerated theorems with `known_witness_used = false`.
  This is the sixteenth live generated theorem path; it adds no bridge
  lemma, so `bridge_lemma_hash` is unchanged.
- `arithmetic/saturating.mm::clamp_to_range`: the nested-`if` path emits
  `Generated.Arithmetic.Saturating.clamp_to_range_correct`;
  `{ if c { a } else { if … } }` bodies lower through `nested_if_lowering`
  (spec §4.5) and Lake builds the regenerated theorem with
  `known_witness_used = false`. This is the seventeenth live generated
  theorem path; it adds no bridge lemma, so `bridge_lemma_hash` is
  unchanged.
- `concurrency/task_struct_capture_double_move_fail.mm::take_point`: the
  struct-projection path emits
  `Generated.Concurrency.Task_struct_capture_double_move_fail.take_point_correct`;
  `p.x` field reads in `requires` / `body` lower to the scalar binder
  `p_x` via `struct_projection_lowering` (spec §4.6) and Lake builds the
  regenerated theorem with `known_witness_used = false`. This is the
  eighteenth live generated theorem path; it adds no bridge lemma, so
  `bridge_lemma_hash` is unchanged.
- `concurrency/task_group_all.mm::join_all_last_result`: the structured-
  concurrency path emits
  `Generated.Concurrency.Task_group_all.join_all_last_result_correct`;
  `task { … }` / `task_group:all { task {…}; … }` bodies lower to the
  last task's value via `task_value_lowering` / `task_group_all_lowering`
  (spec §4.7) and Lake builds the regenerated theorem with
  `known_witness_used = false`. This is the nineteenth live generated
  theorem path; it introduces the `concurrency_obligation` class and
  three `MumeiLean.Concurrency` bridge lemmas, so `bridge_lemma_hash`
  bumped to `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9`
  in lockstep across every pinned location.
- `concurrency/task_group_any_winner.mm::race_two_replicas`: the
  `task_group:any { task {…}; … }` path emits
  `Generated.Concurrency.Task_group_any_winner.race_two_replicas_correct`;
  the body lowers to the candidate-value list `[e₁, …, eₙ]` via
  `task_group_any_lowering` (spec §4.7), the def is `List Int`, the
  theorem hypothesises `result ∈ <def>`, and `fin_cases` splits the
  membership into one goal per task value. `known_witness_used = false`.
  This is the twentieth live generated theorem path; it reuses the
  `concurrency_obligation` catalog, so `bridge_lemma_hash` is unchanged.

## Scope

Covered entrypoints:

- `python scripts/bridge.py --cert <file.proof-cert.json>`
- `python scripts/bridge.py --bundle <std-proof-bundle.json>`
- `python scripts/bridge.py --escalation-bundle <file.escalation-bundle.json>`
- `python scripts/bridge.py --scan-unknown <mumei-repo>`
- `python scripts/ingest_cert.py <file.proof-cert.json> --out-dir generated`
- `python scripts/export_cert.py --cert <file.proof-cert.json> --build-log generated/lake_build.log`
- `PATH="$HOME/.elan/bin:$PATH" lake build`

Runtime owners:

- `scripts/bridge.py`: owns end-to-end orchestration, harness metadata, build
  mode selection, summary JSON, and export/no-export decisions.
- `scripts/ingest_cert.py`: owns `.proof-cert.json` / bundle ingestion,
  `unknown` atom selection, generated Lean module paths, translator metadata,
  and manual-lemma gating.
- `scripts/expr_translator.py`: owns lowering Mumei contracts/body expressions
  into Lean terms and `translator_ir` compliance metadata.
- `lake build`: owns Lean kernel checking of generated modules and committed
  `MumeiLean` support libraries.
- `scripts/export_cert.py`: owns build-log attribution, translator freshness
  checks, and conservative `.lean-cert.json` upgrades.

The module does not replace Z3 and does not repair ordinary syntax, typing, or
resolver errors. Its accepted input surface is the subset of certificate atoms
whose solver result is `unknown` or whose upstream escalation bundle explicitly
routes them to Lean.

## Acceptance Path

| Stage | Input | Output | Verifier gate | Stop condition |
| --- | --- | --- | --- | --- |
| L0 Input selection | `.proof-cert.json`, proof bundle, escalation bundle, or scan root | Parsed payload list | JSON parses; candidate atoms have `z3_check_result == "unknown"` or are explicitly escalated | malformed JSON, no matching files, or zero unknown atoms |
| L1 Candidate ingestion | parsed payload list | `IngestedAtom[]` plus atom metadata | atom name, module key, contract text, body expression, `translator_version`, `bridge_lemma_hash`, `manual_lemma_reason`, and `translator_ir` are preserved | non-unknown atoms are forwarded unchanged; partial/manual candidates remain visible but gated |
| L2 Lean generation | proof-capable `IngestedAtom[]` | generated Lean modules under `--out-dir` | module path is deterministic from module key and `--module-prefix`; theorem names use `<atom>_correct`; translator IR declaration metadata is emitted | `--dry-run`, no proof-capable atoms, or generation failure |
| L3 Lean build | generated Lean, `lakefile.lean`, `lean-toolchain`, `MumeiLean` libraries | `generated/lake_build.log` or process output | `lake build` exits `0`; generated theorems elaborate without `sorry` or Lean errors | `--no-build`, missing `lake`, build failure, or successful kernel check |
| L4 Build attribution | build log and generated source locations | proved atom set, failed atom set, unattributed failure flag | every generated theorem failure is attributed by source location or conservatively treated as global failure | unattributed/import-level error proves no lifted atoms |
| L5 Certificate export | original certificate payloads, proved/failed sets, atom metadata | `.lean-cert.json` payload(s) | atom can become `lean_verified` only when Lean proved it, translator version/hash are current, no manual lemma is required, and no attributed failure applies | `--no-export`, stale translator metadata, manual lemma gate, or write failure |
| L6 Summary/reporting | payload counts, metadata, metrics, harness contract | summary JSON at `--summary-json` | JSON includes versioned harness metadata, artifact paths, CI fallback status, and per-atom failure taxonomy | summary written; in scan mode zero-unknown summary is still deterministic |

## Artifact Contracts

### `.proof-cert.json`

Input certificates must be valid JSON and must preserve the mumei proof
certificate shape expected by the resolver. For each atom:

- `name` is the stable atom identifier used for theorem names and build-log
  attribution.
- `module` / module-key fields determine generated Lean module paths.
- `z3_check_result == "unknown"` is required for automatic lifting; other
  solver results are passed through unchanged.
- `requires`, `ensures`, optional `body_expr`, dependency/effect fields, atom
  hashes, and source metadata are copied into bridge metadata without mutation.
- `translator_version`, `binder_mapping`, `bridge_lemma_hash`,
  `manual_lemma_reason`, and `translator_ir` are part of the proof contract,
  not display-only diagnostics.
- Missing translator metadata is filled by the current translator only for the
  generated bridge candidate; export still verifies freshness before upgrading.

Bundles and escalation bundles follow the same atom-level contract. A scan root
is accepted only as a source for locating concrete `.proof-cert.json` files that
contain unknown atoms.

### Generated Lean

Generated Lean is a deterministic intermediate verifier artifact.

- Default root: `generated/`; namespace/module prefix defaults to `Generated`.
- File path: `generated/<ModuleKey>.lean`, derived by `module_to_path`.
- Theorem name: `<atom>_correct` for each emitted proof-capable atom.
- If `body_expr` is supported, the bridge emits a `def <atom>Result` plus an
  `h_body` equality so postconditions can be proved from body semantics.
  The `def`'s parameter types come from the atom-level identifier merges
  (array / string / predicate usages across requires, ensures, and body),
  matching the theorem signature — a name that is `List Int` only via a
  `requires` clause is still `List Int` in the def, or `h_body`'s call
  would be ill-typed. The certificate's `translator_ir` binder types are
  authoritative on top of usage: a parameter declared `[t]`/`array<t>`
  binds `List Int` even when no clause indexes it (e.g. `len(x)`-only
  references), and loop-VC theorem signatures take their binders from the
  same table minus `role: result` (`result` is quantified inside the post
  conjunct).
- If only contracts are supported, the bridge emits the contract-only theorem
  shape (`requires -> ensures`).
- Partial translations and atoms with `manual_lemma_reason` may appear in
  metadata/comments, but must not be silently promoted to automatic proof.
- Generated declarations record translator provenance such as binder mapping,
  `translator_ir` sort, `translator_version`, and `bridge_lemma_hash`.
- The artifact is buildable only with the pinned `lean-toolchain` and committed
  `lakefile.lean`/`MumeiLean` support library.

### Lake build log

`lake build` is the verifier gate between generated source and certificate
export.

- Command: `PATH="$HOME/.elan/bin:$PATH" lake build` from the repository root.
- Normal log location during bridge orchestration: `<out-dir>/lake_build.log`.
- Exit code `0` means the Lean kernel accepted the committed library and
  generated modules.
- Exit code `127` or missing `lake` is classified as `lake_missing`.
- Any generated theorem error, remaining `sorry`, or emitted Lean diagnostic is
  attributed to the owning atom when possible.
- Import-level, infrastructure, or otherwise unattributable Lean failures are
  conservative: no lifted atoms may be marked `lean_verified`.
- `--ci-mode` is deprecated legacy observability mode. During the migration
  window it may preserve generated artifacts and write fallback summaries after
  build failure, while skipping certificate-shaped output for that fallback
  execution. Strict verification consumers should omit `--ci-mode`; see
  [`BRIDGE_CI_MODE_MIGRATION.md`](BRIDGE_CI_MODE_MIGRATION.md).

### Certificate-shaped output and proof promotion

The word "export" covers two concepts that must stay separate:

- **certificate-shaped output** means a `.lean-cert.json`-shaped file was
  written. Dry runs, failed builds, missing-toolchain runs, and incomplete
  scans may still write such diagnostic artifacts when export is requested.
- **proof promotion** means per-atom evidence actually upgrades an atom to
  `z3_check_result = "lean_verified"` and `status = "verified"` after the
  Lean kernel, translator freshness, manual-review, and axiom-audit gates pass.

A written unresolved certificate is diagnostic evidence, never acceptance
evidence. Artifact preservation is independent of process exit status: logs,
generated Lean files, failure reports, replay evidence, and certificate-shaped
artifacts may be written before a nonzero exit.

This terminology repair closes a contract mismatch in the previous wording:
the implementation was not violating an already-explicit prohibition; the old
contract had not separated certificate-shaped file output from proof promotion
clearly enough.

### `.lean-cert.json`

Lean certificates are resolver-facing output artifacts.

- Location: `--lean-cert-out`; directories are created by the bridge/exporter.
- Shape: original ProofCertificate or ProofBundle plus Lean fields.
- Required top-level Lean fields:
  - `lean_cert_schema_version`
  - `lean_version`
  - `harness_contract`
- Successful atom upgrade:
  - `z3_check_result = "lean_verified"`
  - `status = "verified"`
  - current `translator_version`
  - current `bridge_lemma_hash`
  - `lean_metadata.status = "lean_verified"`
- Unresolved atoms retain their original solver/status fields and receive
  `lean_metadata.status` explaining the gate that stopped export, such as
  `manual_lemma_required`, `partial_translation`, or `stale_translator`.
- Atom hashes, dependency hashes, effects, and source metadata are forwarded
  verbatim. If any atom is upgraded, stale certificate-level hashes are dropped
  rather than reused.
- Export never upgrades an atom solely because a generated file exists; the atom
  must be in the proved set and outside all failure gates.

### Summary JSON

Summary JSON is the harness-facing telemetry artifact.

- Location: `--summary-json`.
- Written for scan mode even when no unknown atoms are found.
- Includes `harness_contract.policy = "mumei-lean-bridge-harness/v1"` and the
  additive producer capability `execution_object_schema_versions: [1]`.
- Includes `input_kind`, `acceptance_path`, `build_mode`, `module_prefix`, and
  `state_paths.generated_lean_dir` / `state_paths.lean_cert_out`.
- Includes the versioned orthogonal `execution` object validated by
  `schema/bridge-execution.schema.json`:

  ```json
  {
    "schema_version": 1,
    "input_state": "candidates_found",
    "operational_state": "completed",
    "build_state": "success",
    "certificate_output_state": "written",
    "promotion_state": "complete"
  }
  ```

- `input_state` is one of `invalid_input`, `no_candidates`, or
  `candidates_found`. Invalid primary scan/certificate input exits early with
  `operational_state = "input_rejected"` rather than looking like a completed
  lane.
- `operational_state` is `in_progress`, `input_rejected`, `degraded`, or
  `completed`. `degraded` is used for the legacy `--ci-mode` fallback.
- `build_state` is `not_applicable`, `not_requested`, `pending`, `success`,
  `failed`, or `toolchain_missing`.
- `certificate_output_state` is `not_applicable`, `not_requested`, `pending`,
  `written`, or `skipped_build_failure`. `written` only means a
  certificate-shaped file exists; it does not imply proof success.
- `promotion_state` is `not_applicable`, `not_run`, `no_candidates`, `none`,
  `partial`, or `complete`. It is a derived aggregate over per-atom
  certificate/status evidence; per-atom evidence remains authoritative.
- Reports generated module counts, candidate counts, proved/failed atom sets,
  transitional `ci_mode_fallback` compatibility status, and escalation metrics.
- Aggregates metrics by atom, logic fragment, and failure reason.
- Per-atom metadata records theorem name, proof path, translator contract
  fields, diagnostics, and mapped failure taxonomy.
- The structured failure report carries `failure_classes` containing
  `generated_proof_failure`, `lake_or_infrastructure_failure`, and/or
  `lake_toolchain_missing` so generated proof failure is machine-distinguishable
  from Lake/toolchain/infrastructure failure.

Strict mode (the default, without `--ci-mode`) returns nonzero when the
requested Lake execution fails. Process status is not a flattened proof state:
a strict scan can be evidence-incomplete even when the build command itself
succeeds, and consumers detect that through `execution.promotion_state` and
per-atom evidence. This includes scans whose candidates produce no generated
proof atoms. `--no-build --no-export` is the explicit generation-only
diagnostic path and remains successful when generation itself succeeds.

## Failure Taxonomy

| Class | Trigger | Harness behavior |
| --- | --- | --- |
| `manual_lemma_required` | Atom carries `manual_lemma_reason` or generated proof depends on a hand-written witness not supplied by the automatic bridge | Keep atom unresolved; emit metadata/diagnostics; never auto-promote to `lean_verified` |
| `translator_ir` | `translator_ir` is missing required provenance, fails compliance checks, records partial lowering, or cannot represent the Mumei contract/body faithfully | Treat as translator work; generated Lean may be omitted or marked partial; keep atom unresolved |
| `bridge_lemma_hash` | Atom metadata carries a `bridge_lemma_hash` that differs from the current bridge lemma set | Treat as stale proof dependency; regenerate or re-ingest before trusting Lean output |
| `stale_translator` | `translator_version` or bridge lemma metadata does not match the current bridge/exporter | Keep atom unresolved and attach `lean_metadata.status = "stale_translator"` |
| `lake_missing` | `lake` is absent from `PATH` or returns command-not-found (`127`) | No atoms are proven; caller may retry after Lean/Lake setup; summaries should identify setup failure |
| `lean_verified` | Lean build succeeds for the generated theorem, translator metadata is current, no manual lemma gate applies, and no build-log attribution marks the atom failed | Mark atom `z3_check_result = "lean_verified"` and `status = "verified"` in `.lean-cert.json` |

Additional implementation statuses such as `partial_translation`,
`lean_proof_unresolved`, `ci_mode_fallback`, and `no_unknown_atoms` may appear
in diagnostics or aggregate summaries, but the classes above are the stable
artifact contract vocabulary consumed by downstream harnesses.

## Harness Metadata

Bridge invocations attach a versioned harness contract to summary JSON and
exported `.lean-cert.json` files:

```json
{
  "policy": "mumei-lean-bridge-harness/v1",
  "input_kind": "cert",
  "acceptance_path": [
    "collect_unknown_atoms",
    "translate_to_lean",
    "run_lake_build",
    "export_lean_certificate"
  ],
  "build_mode": "lake_build",
  "module_prefix": "Generated",
  "producer_capabilities": {
    "execution_object_schema_versions": [1]
  },
  "state_paths": {
    "generated_lean_dir": "generated",
    "lean_cert_out": "out/std_math.lean-cert.json"
  },
  "artifact_contracts": [
    "Only atoms with z3_check_result == unknown are lifted into Lean.",
    "Generated Lean theorem paths are recorded per atom in lean_metadata.proof_path.",
    "Lake failures are attributed conservatively; unattributable failures prove no atoms.",
    "Exported certificates preserve original atom hashes and mark only proved atoms as lean_verified."
  ],
  "verifier_gates": {
    "translator_contract": "translator_version and bridge_lemma_hash must match the current bridge.",
    "lean_build": "lake build exits 0 without sorry or generated theorem errors.",
    "manual_review": "partial translations, stale translator metadata, and manual lemma reasons remain unverified."
  }
}
```

Versioning decision: the outer policy remains
`mumei-lean-bridge-harness/v1` because the execution object is additive and
does not rename or remove any v1 field. Consumers distinguish old and new
producers through `harness_contract.producer_capabilities.execution_object_schema_versions`;
the nested object carries its own `execution.schema_version = 1` so a future
breaking execution-state change can advance independently of the harness
policy.

Atom-level `lean_metadata.harness` records the compact stage metadata:

- `harness_policy`
- `harness_stage`
- `input_kind`
- `build_mode`
- `module_prefix`
- `artifact_contract`
- `verifier_gate`
- `failure_taxonomy`

These metadata fields are the handoff contract for mumei-agent, mumei-demo, and
downstream mumei resolver checks. The resolver remains the authority on whether
the returned certificate is accepted.
