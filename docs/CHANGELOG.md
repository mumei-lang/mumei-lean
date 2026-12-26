# Changelog

## Unreleased: world-parameterized effect trace model (mumei#2117)

- Added `MumeiLean.EffectTraceWorld`, a Lean model of mumei's line-read effect
  trace classifier including the world parameters of mumei#2079, with theorems
  about what a `checked` verdict implies.
- Added a conformance corpus recorded from the Rust checker and
  `scripts/check_effect_trace_world.py`, which replays it through the model.
  Diagnostic only: no certificate, verdict or translator version changes. See
  [`EFFECT_TRACE_WORLD_MODEL.md`](EFFECT_TRACE_WORLD_MODEL.md).

## Unreleased: `kernel_statement` metadata export (N2)

- Added optional `kernel_statement` string to exported Lean result metadata
  (`lean_result_metadata` / `lean_metadata` and `lean_dual_check`) for profile
  `mumei.kernel-statement-correspondence.int-scalar/v1`.
- Captured directly from the exact `def` (when body semantics are used) and
  `theorem` header strings written to the generated `.lean` file (without
  ` := by` and the proof) on the default `int` render path of
  `scripts/ingest_cert.py::render_theorem` with no external proof; omitted for
  `bv64`, smart-contract trace, sort/swap/induction bridges, finite-field
  proofs, loop-VC, `task_group:any` membership, known witnesses, external/AI
  proofs, and `open Classical`/`noncomputable` defs.
- Evidence metadata only (non-promoting); `translator_version`,
  `bridge_lemma_hash`, generated theorem text, and certificate verdicts are
  unchanged.

## Unreleased: `=>` implication and body-def argument order

- Mumei's `=>` implication now translates to Lean `→` like `==>`. A chain
  `a => b => c` keeps Mumei's left grouping as `(a → b) → c`.
- The generated `h_body` applies the body def in the order its binders are
  declared. Before, a def whose binders were grouped by type (scalars before
  lists) was applied in the atom's parameter order, which did not type-check.

## Unreleased: generated CLI reference

- Added a generated reference for bridge-script argparse options and the
  `MUMEI_REPO` / `MUMEI_AGENT_REPO` environment fallbacks.

## Unreleased: Lean dual-check producer

- Added opt-in `scripts/bridge.py --dual-check` support for independently
  proving verified Z3-unsat atoms. Results are recorded in `lean_dual_check`
  with kernel axiom audit evidence, without changing the original Z3 result,
  proof status, or trust.

## 2026-10-24: Trusted atoms in `all_verified` (#136)

- Aligned `scripts/export_cert.py` and native `CertWriter.lean` certificate
  exports: trusted atoms count toward `all_verified` only when the spec is not
  explicitly unsatisfiable; a passing Z3 or Lean result follows the same
  satisfiability condition.
- The native path now reads
  `spec_validation_result.is_satisfiable`. Missing satisfiability metadata is
  treated as satisfiable for compatibility, and the Python exporter preserves
  the existing value when it performs no atom upgrade.
- No certificate JSON schema change.

## 2026-09-22: Statement-sequence-middle `task_group` lowering (P31 close-out)

- New lowering rules `task_group_all_seq_lowering` / `task_group_any_seq_lowering` (spec §4.7): a `task_group:all|any { task {…}; … }` segment in the *middle* of a statement sequence no longer stays partial. The group's value is discarded in statement position; only the children's writes to names `let`-bound in the enclosing sequence are observable. `_statement_sequence_tail` now tracks binding *environments* (one per `any` winner scenario) instead of a single binding list: `task_group:all` applies every child's writes in declaration order (codegen join order; a verified atom never has two children racing on one name), while `task_group:any` branches the continuation into one scenario per child — when the scenarios disagree on the tail, the block lowers to the same candidate-value `List Int` shape as a value-position `any` group (`result ∈ <def>` + `fin_cases`), when they agree it collapses to the plain tail. Winner-scenario fan-out is capped at `_MAX_SEQ_SCENARIOS` (16).
- This closes the last P31 gap: the `read_cancellable_write` shape (`{ let total = n; task_group:any { task { total = total + 1; total }; task { n } }; total }`) now lowers to `[(n + 1), n]` — the parent-observed value is cancellation-dependent, which the candidate set models exactly. The atom remains `expected: FAIL` upstream (the verifier's `CancelDependentRead` check hard-rejects it before Lean escalation), so no live path is added.
- Statement-position rules are deliberately distinct from the value-position names: `render_theorem` keys the `List Int` def / `result ∈` hypothesis on `task_group_any_lowering`, and that shape is only correct when the body actually produces the candidate list — a write-free mid-sequence `any` group must still emit `result = <Int def>`.
- Child-body analysis (`_task_child_writes`): task-local `let` bindings resolve into write expressions without escaping, `perform` drops like the top-level path, `name = expr` writes must target an enclosing `let`-bound name, and the child's own tail is discarded but must translate (a partial tail or a nested task/group — whose writes this analyzer cannot see — keeps the block partial). Candidate tails inherit the value-position `Int`-typedness check.
- Catalog unchanged — the seq-position shapes reuse the existing `concurrency_obligation` lemmas (`task_group_any_result_mem` for the `∈` shape), so `bridge_lemma_hash` stays `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9` and `translator_version` is unchanged (the `lowering_rules` field already exists; no IR schema change). Regression gates: `PYTHONPATH=scripts MUMEI_LEAN_SKIP_LIVE=1 python -m pytest -q` (529 pass) and `lake build` both green.

## 2026-09-21: Machine-readable bridge lemma catalog and contract sync

- Added `bridge_lemma_catalog.json` as the single source of truth for the
  translator version and obligation-class bridge lemmas. The stdlib-only
  `scripts/sync_contract_constants.py` generator/checker updates all pinned
  mumei-lean, mumei, and mumei-agent targets without changing the current
  contract constants.

## 2026-09-19: Loop-VC post conjunct binds `result` at the declared return type

- Spec §4.8 follow-up: the while-loop VC's post conjunct previously ∀-bound `result : Int` unconditionally, so a `-> [i64]` atom emitted `len(result)`/`result[i]` ensures against a scalar binder — the generated theorem failed to elaborate and the atom stayed `unknown`. `render_theorem` now resolves `result` from the certificate's `translator_ir` `role: "result"` binder (`_declared_result_lean_type`): the declared `lean_type` is used when safe, otherwise the `mumei_type` maps through the new `expr_translator.declared_lean_type` (`[t]`/`array<t>` → `List t`, nested arrays parenthesised, scalars via `_FORMAL_SPEC_TYPE_MAPPINGS`). Without a resolvable declared type the declared-array partition still yields `List Int` (e.g. a `[foo]` return whose element type does not map), with `Int` as the final default — an unresolvable declared type keeps `Int` rather than emitting an unsafe guess.
- Pinned by unit tests (`declared_lean_type` mapping table; loop-VC render asserts `∀ (result : List Int)` for both `[i64]` and `array<i64>` result binders, `Int` default without `translator_ir`) and a live e2e: `tests/fixtures/svcomp_style_list_returning_loop.proof-cert.json` (`benchmarks/svcomp_style/list_returning_loop.mm::copy_prefix`, `ensures: len(result) >= 0`) builds `Generated.Benchmarks.Svcomp_style.List_returning_loop` and reaches `lean_verified` via `--external-proofs` (`test_loop_vc_list_result_provable_via_external_proof`). `bridge_lemma_hash` unchanged at `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9`.

## 2026-09-19: Declared array types are authoritative; 群 3 B-4 route demonstrated on a real certificate

- Real-cert finding from the 群 3 demonstrator run: a parameter declared `[i64]`/`array<t>` in the certificate's `translator_ir` binders but never indexed in any clause was mistyped `Int` by the usage scan — `benchmarks/domain_compliance/regtech_exhaustiveness.mm::all_transactions_within_limit` rendered `(amounts : Int)` and `mumei_len amounts` even though the declared type is a list. `_declared_array_names(translator_ir)` now unions certificate-declared array names into `atom_array_names` and the signature merge, so `len(amounts)` lowers to `((amounts.length : Int))` and the binder binds `List Int` (spec §4.8). Loop-VC theorem signatures now also come from the certificate's `translator_ir` binders (`role: result` excluded — it is quantified in the post conjunct), falling back to the usage-scan partition when the certificate carries no binder table. A declared `[i64]` parameter used scalar-ly in a clause now emits an ill-typed theorem that stays `unknown` instead of verifying a self-consistent but mistyped contract — the safe direction.
- 群 3 / B-4 external-proof route demonstrated on a real emitted certificate: `all_transactions_within_limit` (Z3 `unknown` flip on the real proof cert) emits its loop-VC theorem, builds `Generated.Benchmarks.Domain_compliance.Regtech_exhaustiveness`, and reaches `lean_verified` through `--external-proofs` (`ai_proof_used = true`, `known_witness_used = false`), pinned by `test_loop_vc_declared_array_types_provable_via_external_proof` (`tests/fixtures/domain_compliance_regtech_loop.proof-cert.json` carries the real emitted fields).
- **forall_constraints ingest (gap closed, same-day follow-up):** the emitted certificate now carries `forall_constraints` (`{q_type, var, start, end, condition}` — mumei serializes them since the same-day mumei PR), and `collect_unknown_atoms` restores each as a `forall(var, start, end, cond)` conjunct in `requires` before translation, so `∀ i, 0 ≤ i → i < n → arr.get! i.toNat ≥ 0` lands inside the VC hypothesis. With the hypothesis restored, **all three 群 3 atoms reach `lean_verified` via `--external-proofs` on real emitted certs** — pinned by `test_loop_vc_forall_constraints_provable_via_external_proof` for `sum_array` (`svcomp_style_loop_invariant_forall` fixture) and `queue_total_is_nonnegative` (`domain_compliance_rtgs_loop_forall` fixture). The `domain_compliance_regtech_loop` fixture was regenerated from the current emitter so it carries `forall_constraints` too (the restored hypothesis is an extra ignored conjunct — the pinned proof script still verifies).

## 2026-09-19: While-loop invariant bodies emit verification-condition theorems (B-4 input surface)

- New lowering rule `while_loop_invariant_lowering` (spec §4.8): a body `{ let-init*; while c invariant: I [decreases: D] { assigns }; tail }` lowers to the loop's verification conditions on `TranslationResult.loop_vc`. `render_theorem` emits the VC conjunction as the goal — `requires → I[init] ∧ (∀ carried, I ∧ c → I[σ']) ∧ (∀ carried, I ∧ c → 0 ≤ D ∧ D[σ'] < D) ∧ (∀ carried, I ∧ ¬c → result = tail → ensures)` — with carried vars universally quantified inside the conjuncts, `result` bound inside the post conjunct, and no `def`/`h_body` emitted. Post-state substitution is simultaneous (`_substitute_simultaneous`), so `i ↦ i + 1` cannot rewrite inside the `sum ↦ sum + arr[i]` image; sequential rebinds compose through a substitution env. This mirrors the mumei verifier's own loop checks, and requiring `I` inside each conjunct keeps the statement sound when the invariant is only assumed.
- These theorems intentionally stay `unknown` under the deterministic tactic ladder — the point is that while-loop atoms now reach emission at all (the `proof_atoms` gate used to drop every partial body), making them usable B-4 external-proof inputs. `tests/test_lean_bridge_e2e.py` pins both directions: `sum_array` stays `manual_lemma_required` under `mumei_arith_deep`, and a supplied tactic script verifies it as `lean_verified` through the external-proof path.
- Enabler fix: `len(arr)` on an identifier that is also indexed (`arr[i]`) or used as a `sum`/`count` first argument now lowers to `((arr.length : Int))` — `mumei_len : Int → Int` previously forced every such contract partial. A scalar-only `len(x)` still lowers to `(mumei_len x)`. The array-name scan is atom-level (`atom_array_names(requires, ensures, body)` shared into every clause and every loop/task piece), so `len(arr)` in `ensures` or a loop condition sees `arr[j]` indexing that only occurs elsewhere. Related emit-side fix in `render_theorem`: the `def <atom>Result` parameter types now use the same atom-level array/string/predicate merges as the theorem signature (previously body-local), so a name array-typed only in `requires` no longer makes `h_body`'s call ill-typed.
- Carried loop vars are removed from the theorem's parameter list and `translator_ir.binders` only when they are `let`-initialised before the loop — an externally bound carried var (a parameter) stays in the signature so the base conjunct reads on that entry value rather than an unbound identifier. All loop pieces share one array-name scan over the whole loop source, so `len(arr)` in the condition correctly lowers even when `arr[j]` indexing only occurs inside the invariant. Conservative partials cover: a `while` that is not the second-to-last segment, missing `invariant:`, non-scalar-assign or nested-loop bodies, a missing tail, or any partial piece.
- `bridge_lemma_hash` unchanged at `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9` (no catalog change); live generated theorem path count stays **20** — loop-VC theorems are emitted but not `lean_verified` until a proof arrives. New fixture `tests/fixtures/svcomp_style_loop_invariant.proof-cert.json` models `benchmarks/svcomp_style/loop_invariant.mm::sum_array` (群 3 / B-4 input set).

## 2026-09-19: `task_group:any` lowering as 20th live generated theorem path

- `task_group:any { task { e₁ }; …; task { eₙ } }` now lowers (spec §4.7): the group's value is whichever task finishes first, modelled as list membership over the candidate values — the body lowers to `[e₁, …, eₙ]` (`result_type = "List Int"`), `render_theorem` emits `def <atom>Result … : List Int` with `h_body : result ∈ <atom>Result …` (the `result` binder stays scalar `Int`), and the generated proof is `fin_cases h_body <;> <tactic>`, which substitutes `result := eᵢ` per goal and closes each under `requires`. Every element must be Int-typed; non-Int or partially-lowering siblings keep the group partial — still tagged `concurrency_obligation` for triage, without recording `task_group_any_lowering`.
- Recorded the 20th live generated theorem path `concurrency/task_group_any_winner.mm::race_two_replicas` (`tests/fixtures/concurrency_task_group_any.proof-cert.json`): Z3 `unknown` obligation whose `task_group:any` body previously flagged `unknown_token`, now building `Generated.Concurrency.Task_group_any_winner.race_two_replicas_correct` with `known_witness_used = false`.
- Catalog unchanged: `task_group_any_result_mem` already shipped with the `concurrency_obligation` class, so `bridge_lemma_hash` stays `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9` and no lockstep bump is needed. Remaining P31 gap: `task_group` segments in the middle of a statement sequence (`read_cancellable_write` shape) still stay partial.

## 2026-09-19: Residual concurrency/ownership surfaces stay partial (self-review follow-up)

- Extended the residual-token coverage beyond `task`/`task_group`: `async`, `await`, `cancel`, `send`, `recv`, `chan`, `acquire`, `consume`, `exclusive`, `shared`, `ref`, `as`, `invariant`, `decreases` are now statement keywords, so surfaces like `{ acquire r { x } }` (real body syntax) or `{ send ch v }` stay partial instead of leaking raw mumei tokens into the emitted Lean. Added a raw-source guard for the channel send/recv arrow and `->`: `ch <- v` tokenises as `<` `-` and would otherwise have been silently reinterpreted as the comparison `ch < -v` — it now flags `channel_arrow_requires_manual_lemma` (legitimate `x < -1` comparisons are unaffected; the check keys on adjacency in the source). Extra enclosing braces around an already-lowered `task`/`task_group` body are now transparent (`{ { task_group:all {…} } }` no longer re-flags the consumed surface), matching the existing `perform`/`let` rule. No obligation-class or catalog change — `bridge_lemma_hash` stays `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9`.

## 2026-09-18: Structured-concurrency lowering as 19th live generated theorem path (first `concurrency_obligation` class)

- Added lowering rules `task_value_lowering` / `task_group_all_lowering` (`docs/LEAN_TRANSLATOR_SPEC.md` §4.7, §8): a bare `task { e }` evaluates to `e`, and `task_group:all { task {…}; … }` yields the last task's value — sibling tasks' effects are ordering obligations carried by effect metadata, not part of the group value (mirroring §4.3 `perform` handling). Every task item must be a `task {…}` block and every task body must lower cleanly — a partial sibling anywhere keeps the group partial. Task bodies recurse through `translate_body`, so let sequences, nested conditionals, and struct projections compose inside them. Also added: `x = e` rebind segments on `let`-bound names inside statement sequences (`rebind_statement_lowering`), needed by the `per_task_local_writes` shape. `task` / `task_group` are statement keywords, so a residual task surface (`task { a } + x`, an empty `task { }`, `let x = task { 5 }; x`) stays partial instead of leaking raw mumei braces into emitted Lean. `task_group:any {…}` stays partial — its value is list membership over the task results, which needs a different generated theorem shape.
- New obligation class `concurrency_obligation` (spec §10) backed by three new `MumeiLean.Concurrency` bridge lemmas (`task_group_all_result_last`, `task_group_any_result_mem`, `task_value_result`). This is the first catalog change since the `smart_contract_*` extension, so `bridge_lemma_hash` bumped from `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347` to `5716cfdd945d68b4a0d75d75c5ade1934cbd76e0dfe16734a8f3dd723cfdd8e9` — updated in lockstep across `scripts/expr_translator.py`, `scripts/export_cert.py`, `MumeiLean/CertWriter.lean`, all fixture `.proof-cert.json` files, the pinned docs (`LEAN_TRANSLATOR_SPEC` §9, `LEAN_HARNESS_CONTRACT`, `BRIDGE_HARNESS_SPEC`, `INTEGRATION`), `tests/test_lean_bridge_e2e.py`/`test_contract_vocabulary.py`, plus mumei (`mumei-core/src/verification/types.rs`, `tests/fixtures/proof-cert/verified_sample.proof-cert.json`, `docs/PROOF_CERTIFICATE.md`) and mumei-agent (`agent/strategies/foreign_code_strategy_helpers.py`). `translator_version` stays `mumei-lean-translator-ir-v2`.
- Recorded the 19th live generated theorem path `concurrency/task_group_all.mm::join_all_last_result` (`tests/fixtures/concurrency_task_group_all.proof-cert.json`): a Z3 `unknown` linear-arithmetic obligation whose `task_group:all` body previously flagged `unknown_token`, now building `Generated.Concurrency.Task_group_all.join_all_last_result_correct` with `known_witness_used = false` (discharged by tactic search via `omega`).

## 2026-09-18: Struct-projection lowering as 18th live generated theorem path

- Added lowering rule `struct_projection_lowering` (`docs/LEAN_TRANSLATOR_SPEC.md` §4.6, §8): a `base . field` member access lowers to a fresh scalar binder `base_field` (`p.x` → `p_x`) identically across `requires` / `ensures` / `body`, so the generated theorem quantifies the projected value directly (`takePointResult (p_x : Int) : Int := p_x`). Chained access `p.x.y` nests to `p_x_y`. Non-field shapes stay partial: qualified effect names (`perform Eff.op`), method calls (`p.f(…)`), postfix access on a call result (`f(p).x`), non-identifier members (`p.5`), and projected names colliding with an existing binder (`p.x` next to a real `p_x`).
- Recorded the 18th live generated theorem path `concurrency/task_struct_capture_double_move_fail.mm::take_point` (`tests/fixtures/concurrency_task_struct_projection.proof-cert.json`): a Z3 `unknown` linear-arithmetic obligation whose `p.x` body previously flagged `unknown_token`, now building `Generated.Concurrency.Task_struct_capture_double_move_fail.take_point_correct` with `known_witness_used = false` (discharged by `mumei_arith_deep`).
- Lowering only: opaque renaming changes no obligation class (`arithmetic_obligation`) and requires no bridge lemma, so `translator_version` stays `mumei-lean-translator-ir-v2` and `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`. Fourth and final construct of the Wave 5 "B-1 続き" follow-up — the C-1 inventory group 1 (23 atoms, mumei `docs/ROADMAP.md` P30) is now fully lowered.

## 2026-09-18: Nested-`if` lowering as 17th live generated theorem path

- Added lowering rule `nested_if_lowering` (`docs/LEAN_TRANSLATOR_SPEC.md` §4.5, §8): `_parse_braced_if` splits `if c { a } else { b }` by brace depth instead of the previous flat `[^{}]+` regex, so branches may carry nested conditionals and `else if` chains (`{ if x < lo { lo } else { if x > hi { hi } else { x } }` → `if x < lo then lo else if x > hi then hi else x`). The rule is recorded only when a branch actually carried braces — flat conditionals keep their prior rule set. Malformed shapes (trailing tokens after the else block, `else ifx`, missing `else`, a nested `if` without `else`) stay partial.
- Recorded the 17th live generated theorem path `arithmetic/saturating.mm::clamp_to_range` (`tests/fixtures/arithmetic_saturating_nested_if.proof-cert.json`): a Z3 `unknown` linear-arithmetic obligation whose nested-if body previously flagged `unsupported_syntax`, now building `Generated.Arithmetic.Saturating.clamp_to_range_correct` with `known_witness_used = false` (discharged by `mumei_arith_deep`'s `split <;> omega` stage — no new ladder candidate).
- Lowering only: `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347` and `translator_version` stays `mumei-lean-translator-ir-v2`. Also fixed a metadata-consistency gap: lowering rules recorded by a nested step now survive `_attach_translator_ir`'s IR rebuild, and braces around an already-lowered statement sequence no longer re-flag the consumed `;` / `perform` surface as `unknown_token`. Third construct of the Wave 5 "B-1 続き" follow-up (C-1 inventory, mumei `docs/ROADMAP.md` P30).

## 2026-09-18: `let` statement-sequence lowering as 16th live generated theorem path

- Added lowering rule `let_statement_lowering` (`docs/LEAN_TRANSLATOR_SPEC.md` §4.4, §8): a brace-enclosed body block whose top-level `;`-separated leading segments are `let <name> = <expr>` (interleavable with `perform` segments, §4.3) followed by a non-empty tail denotes the tail with each binding substituted. Substitution is sequential, so a later binding may reference earlier names (`{ let x = a; let x = x + 1; x }` → `(a + 1)`), and `normalize_body_source` applies the same lowering for result-type inference. Conservative fallbacks keep the block partial: a bound name rebound inside the tail (`let` / `forall` / `exists` binder), a bound name in call position, a trailing `let`/`perform` segment, or `==` in place of `=`.
- Recorded the 16th live generated theorem path `concurrency/linear_ownership.mm::move_once` / `read_before_move` (`tests/fixtures/concurrency_linear_ownership_let_sequence.proof-cert.json`): Z3 `unknown` linear-arithmetic obligations whose `let` sequence bodies previously flagged `unknown_token`, now building `Generated.Concurrency.Linear_ownership.move_once_correct` / `read_before_move_correct` with `known_witness_used = false`.
- Lowering only: textual substitution of a pure binding changes no obligation class and requires no bridge lemma, so `translator_version` stays `mumei-lean-translator-ir-v2` and `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`. This is the second construct of the Wave 5 "B-1 続き" follow-up, covering the 2-atom `let`-sequence group of the C-1 inventory (mumei `docs/ROADMAP.md` P30).

## 2026-09-18: `perform` statement-sequence lowering as 15th live generated theorem path

- Added lowering rule `perform_statement_lowering` (`docs/LEAN_TRANSLATOR_SPEC.md` §4.3, §8): a brace-enclosed body block of leading `perform <Effect>.<op>` statements followed by a pure tail denotes the tail, so `translate_body` lowers `{ perform Vault.check; perform Vault.update; perform Vault.interact; balance - amount }` to `balance - amount`. `normalize_body_source` strips the same prefix so result-type inference sees the tail. Non-matching shapes (a `perform` in tail position, a non-`perform` statement in the prefix, an empty tail, braces not enclosing the whole source, or a bare `perform` keyword as tail) stay partial.
- Recorded the 15th live generated theorem path `defi/invariants.mm::cei_compliant_withdraw` / `guarded_state_update` (`tests/fixtures/defi_invariants_perform_sequence.proof-cert.json`): Z3 `unknown` linear-arithmetic obligations whose `perform` sequence bodies previously flagged `unknown_token`, now building `Generated.Defi.Invariants.cei_compliant_withdraw_correct` / `guarded_state_update_correct` with `known_witness_used = false`.
- Lowering only: the obligation class stays `arithmetic_obligation` and no bridge lemma is required, so `translator_version` stays `mumei-lean-translator-ir-v2` and `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`. This is the first construct of the Wave 5 "B-1 続き" follow-up, covering the 19-atom `perform`-sequence group of the C-1 inventory (mumei `docs/ROADMAP.md` P30).

## 2026-08-30: Modular exponentiation ladder stage as 14th live generated theorem path

- Added the 17th tactic ladder candidate `mumei_ff_pow` (`MumeiLean/Tactics.lean`, `docs/LEAN_TRANSLATOR_SPEC.md` §12.2), appended after `mumei_induct` so no previously adopted candidate changes. It extends `mumei_ff_mod` with the `Int.toNat` exponent-literal reduction and the new supporting lemma `MumeiLean.Algebra.emod_pow_emod`, collapsing a `mumei_ff_pow` term into a single `polynomial % p`.
- Recorded the 14th live generated theorem path `std/algebra/finite_field.mm::ff_pow_square_expands` (`tests/fixtures/std_algebra_finite_field_ff_pow_square_expands.proof-cert.json`): a Z3 `unknown` finite-field obligation that exhausted the 16-candidate ladder, now adopted as `mumei_ff_pow`, building `Generated.Std.Algebra.Finite_field.ff_pow_square_expands_correct` with `known_witness_used = false`.
- `emod_pow_emod` is a supporting lemma, not an obligation-class catalog entry, so `translator_version` stays `mumei-lean-translator-ir-v2` and `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`.

## 2026-08-02: Live path count synced to thirteen

- Synced the live generated theorem path count from **eleven** to **thirteen** in `docs/LEAN_HARNESS_CONTRACT.md` and `.agents/skills/testing-mumei-lean-live-generated/SKILL.md`, matching `docs/ROADMAP.md`, `docs/ARCHITECTURE.md`, `docs/LEAN_TRANSLATOR_SPEC.md`, and the E2E fixtures. `translator_version` stays `mumei-lean-translator-ir-v2` and `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`.
- Recorded the 12th live generated theorem path `std/algebra/finite_field.mm::ff_mul_add_distributive` (`tests/fixtures/std_algebra_finite_field_ff_mul_add_distributive.proof-cert.json`): a `finite_field_obligation` that no bridge lemma template covers, adopted by the deterministic tactic search (`scripts/tactic_search.py`, §12) as `mumei_ff_mod`, building `Generated.Std.Algebra.Finite_field.ff_mul_add_distributive_correct` with `known_witness_used = false`.
- Recorded the 13th live generated theorem path `std/core_predicates.mm::predicate_guard_collapse` (`tests/fixtures/std_core_predicates_guard_collapse.proof-cert.json`): a predicate-parametric, classically-valid guard collapse discharged by `tauto` from the widened 16-candidate ladder (§12.2), building `Generated.Std.Core_predicates.predicate_guard_collapse_correct` with `known_witness_used = false`. Both search-adopted paths substitute tactics only, so `bridge_lemma_hash` is unchanged.

## 2026-07-26: Finite-field associativity bridge as 11th live generated theorem path

- Added the 11th live generated theorem path `std/algebra/finite_field.mm::ff_mul_associative` (§5.15): an `ff_eq` obligation comparing a left-associated `ff_mul` body with its right-associated form (Z3 `unknown` on the nested `%` interaction), discharged by rewriting with `MumeiLean.Algebra.ff_mul_assoc_mod` and closing with `ff_eq_refl`, `known_witness_used = false`. `ff_add` is covered by the same lowering through `ff_add_assoc_mod`.
- The path is selected by the explicit `translator_ir.bridge_pattern == "finite_field_associativity"` marker (as in §5.12 / §5.13), so an `ensures` that is not the re-association of the body falls back to `mumei_arith_deep`; a negative-control test pins that behaviour.
- Both backing lemmas already exist in the catalog, so `bridge_lemma_hash` stays `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347`.
- Documented the two completed roadmap items with their originating PRs: RTGS `balance_conservation` (#8, extended in #44) and contract-expression translator / `mumei_arith` expansion (#100); CertParser/CertWriter native implementation (#3).
- Live path count synced from **ten** to **eleven** across `docs/ARCHITECTURE.md`, `docs/LEAN_HARNESS_CONTRACT.md`, `docs/ROADMAP.md`, `docs/LEAN_TRANSLATOR_SPEC.md`, and `.agents/skills/testing-mumei-lean-live-generated/SKILL.md`.

## 2026-07-26: Finite-field commutativity bridge as 10th live generated theorem path

- Added the 10th live generated theorem path `std/algebra/finite_field.mm::ff_mul_commutative`: an `ff_eq` obligation whose operands are a swapped `ff_mul` call (Z3 `unknown` on the nonlinear `%` interaction) discharged through the new `MumeiLean.Algebra.ff_mul_comm_eq` bridge lemma with `known_witness_used = false`. `ff_add` is covered by the same lowering through `ff_add_comm_eq`.
- Added lowering rule `finite_field_commutativity_lowering` (§5.14) and brace-unwrapping for finite-field helper bodies, so `{ ff_mul(a, b, p) }` lowers to the same Lean term as the bare call instead of falling back to the contract-only theorem shape.
- Extended the bridge lemma catalog: `MumeiLean/Algebra.lean` (`ff_add_comm_eq`, `ff_mul_comm_eq`, `ff_add_assoc_mod`, `ff_mul_assoc_mod`, `ff_pow_zero`, `ff_inv_zero`, `group_pow_zero`, `group_pow_add`, `group_conj_inv`, `mumei_group_pow_zero_int`), `MumeiLean/Quantifiers.lean` (`bounded_forall_imp`, `bounded_forall_of_field_range`, `nested_bounded_forall_intro`), `MumeiLean/Crypto.lean` (`hmac_modulus_bounds`, `commitment_modulus_bounds`), `MumeiLean/AdvancedPatterns.lean` (`finite_field_commutativity_pattern`, `group_conjugation_pattern`).
- `MumeiLean/Tactics.lean`: `mumei_arith` / `mumei_arith_deep` now try `ring1` and `field_simp`, and the new `mumei_field` cascade automates finite-field and group goals. `ring1` is used instead of `ring` because mathlib's `ring` succeeds after normalising an unclosed goal, which would swallow later stages of the cascade.
- `bridge_lemma_hash` bumped to `ee8cd3ba96c3318b3f07445f4755619744d4e1f9a662af94f3cbce6d41ed4347` (derived from the catalog); all pinned docs, fixtures, `scripts/export_cert.py`, and mumei-agent's `_SOLIDITY_GUARD_TRACE_BRIDGE_LEMMA_HASH` updated in the same change set.
- `MumeiLean/CertWriter.lean` keeps `z3_result_class` as parsed when a proof succeeds (previously overwritten with `lean_verified`), matching `scripts/export_cert.py`; `tests/test_cert_roundtrip.py` now pins `z3_result_class` / `escalation_reason` / `logic_fragment_tags` across the native round trip.
- Synced the live path count from **eight** to **ten** (including the previously undocumented RTGS conservation path) across `docs/LEAN_HARNESS_CONTRACT.md`, `docs/ARCHITECTURE.md`, `docs/ROADMAP.md`, and `.agents/skills/testing-mumei-lean-live-generated/SKILL.md`.

## 2026-07-17: Live generated theorem paths expanded from 5 to 8

- Added the 6th live generated theorem path `std/math/patterns.mm::poly_bound_monotone`: a single non-conjunction nonlinear-arithmetic obligation (`result >= 0` over `x*x + 2*x + 1`) lowered through the generic body-semantics path and discharged by `mumei_arith_deep`. Certificate solver class is `unknown`.
- Added the 7th live generated theorem path `std/list.mm::exists_pivot_partition`: a forall/exists quantifier-alternation obligation (Z3 `spurious_candidate`) discharged through `MumeiLean.Quantifiers.forall_exists_swap_of_finite` with an explicit identity choice witness.
- Added the 8th live generated theorem path `std/math/patterns.mm::sum_nonneg_inductive`: a natural-number induction obligation (Z3 `unknown`) discharged through `MumeiLean.AdvancedPatterns.int_nonnegative_induction_pattern`.
- `scripts/ingest_cert.py` selects the ∀∃ and induction proof shapes via explicit `translator_ir.bridge_pattern` markers (`forall_exists_swap`, `int_nonnegative_induction`), mirroring the sort branch; the nonlinear-monic path reuses the existing body-semantics route.
- All three new paths build with `known_witness_used = false` and no `sorry`, reuse existing backing lemmas, and therefore leave `bridge_lemma_hash` unchanged.
- Added fixtures `tests/fixtures/std_math_patterns_poly_bound.proof-cert.json`, `tests/fixtures/std_list_exists_pivot_partition.proof-cert.json`, `tests/fixtures/std_math_patterns_sum_nonneg.proof-cert.json` and unit/E2E coverage in `tests/test_ingest_cert.py`, `tests/test_expr_translator.py`, `tests/test_lean_bridge_e2e.py`, `tests/test_export_cert.py`.
- Synced the path count from **five** to **eight** across `README.md`, `docs/LEAN_HARNESS_CONTRACT.md`, `docs/LEAN_TRANSLATOR_SPEC.md` (new §5.12/§5.13, extended §5.8), `docs/ARCHITECTURE.md`, `docs/ROADMAP.md`, and `.agents/skills/testing-mumei-lean-live-generated/SKILL.md`.

## 2026-06-30: Sort ascending-preservation as 5th live generated theorem path

- Added a fifth live generated theorem path for `tests/fixtures/sort_ascending.mm::verified_insertion_sort_ascending`, backed by a proof-certificate fixture whose solver class is `unknown` due to Z3 Array+forall quantifier timeout on the `forall(i, 0, n-1, arr[i] <= arr[i+1])` ensures surface.
- `MumeiLean/Sort.lean` provides bridge lemmas `insertion_sort_ascending_bridge` and `sorted_adjacent_le` backed by mathlib's `List.insertionSort` and `List.Sorted`.
- Updated `docs/ROADMAP.md` live generated theorem coverage from four to **five** paths.

## 2026-06-28: Live generated Lean bridge coverage

- Added a fourth live generated theorem path for `std/algebra/finite_field.mm::ff_zero_eq_zero`, backed by a finite-field proof-certificate fixture whose solver class is `unknown` and whose `body_expr` lowers to `ff_zero(p)`.
- Extended generated theorem automation so finite-field equality obligations of the form `ff_eq(result, 0, p)` are discharged through `MumeiLean.Algebra.ff_eq_refl` without a known-witness override.
- Added a second live generated theorem path for `std/math/patterns.mm::bounded_mul_with_overflow_check`, backed by a proof-certificate fixture whose solver class is `unknown` and whose `body_expr` lowers to a complete Lean proof obligation.
- Extended generated theorem automation so body-semantics nonlinear postcondition conjunctions can be discharged by Lake without a known-witness override; successful exports keep `known_witness_used = false`.
- Updated roadmap and translator docs to mark the Lean fallback unknown-obligation bridge implemented while preserving the invariant that only Z3 `unknown` candidates with current `translator_version` and `bridge_lemma_hash` can become `lean_verified`.
