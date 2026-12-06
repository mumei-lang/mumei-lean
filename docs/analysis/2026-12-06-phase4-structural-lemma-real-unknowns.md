# Phase 4 structural lemma lane — measured std unknowns

Date: 2026-12-06
Status: v0.7.4 readiness analysis only; no proof or verdict changes.

## Verdict

The full `std/**/*.mm` scan covered **59 modules / 356 atoms: 350 verified,
3 unknown, 0 failed, 3 skipped**. Structural lemma lane v1 applicability was
**0/3 (0.0%)** among certificate `unknown` atoms. **0/356** atoms produced a
naturally occurring Z3 solver `Unknown`. The three certificate `unknown`
rows are real std source obligations, but all three were routed away from
Z3 before a solver query for the obligation. The solver-unknown cohort is
empty; there is no structural-lane success rate to compute for that cohort.

This result is specific to the measured source and toolchain. It does not
establish translator correctness or prove that no future workload will
produce an in-slice unknown.

## Reproduction and scope

- **mumei:** clean HEAD
  `fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3`, built from source with
  `LLVM_SYS_170_PREFIX=/usr/lib/llvm-17 LIBCLANG_PATH=/usr/lib/x86_64-linux-gnu cargo build`.
  The resulting `target/debug/mumei` reported `mumei 0.7.3`.
- **Z3:** `z3 --version` reported `Z3 version 4.14.1 - 64 bit`; the
  debug binary linked `/opt/z3-4.14.1/lib/libz3.so.4`. All 59
  certificates recorded `z3_version: "4.14.1"`.
- **mumei-lean:** `develop` at `c489eeac9b47f90339969e7fa16f016e22a04573`
  (the squash merge of [PR #176](https://github.com/mumei-lang/mumei-lean/pull/176)).
  [`lean-toolchain`](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/lean-toolchain) pins `leanprover/lean4:v4.15.0`.
  Lean was used for the separate structural catalog audit, not the std scan.
- **Scan:** use mumei's [stdlib proof gate](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/.github/workflows/stdlib-proof-gate.yml#L69-L81)
  verification flags, with the rebuilt debug binary. The Lean-side
  [`scan std for unknown atoms` job](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/.github/workflows/ci.yml#L399-L442) reads
  existing certificates and does not run Z3 over the source. From a fresh
  git-archived std tree, run each module once in sorted relative-path order,
  sequentially, with fresh `HOME` and `XDG_CACHE_HOME` per process,
  `MUMEI_QUERY_CACHE=off`, `LD_LIBRARY_PATH=/opt/z3-4.14.1/lib`,
  default solver options/timeouts, no proof store, and no `--escalate-lean`.
  Only tracked `std/**/*.mm` files were counted; no probes or test fixtures
  were part of the scan.

```bash
mumei_bin=/home/ubuntu/repos/mumei/target/debug/mumei
# Run from the corresponding source snapshot; set the path variables first.
"$mumei_bin" verify --proof-cert --output "$cert" "$source"
"$mumei_bin" verify --emit escalation-bundle --output "$bundle" std/algebra/finite_field.mm
"$mumei_bin" verify-cert "$abs_cert" std/math/abs.mm
```

The bundle command ran separately against a fresh source snapshot and
produced the same three candidate names as the proof-only scan. The
`verify-cert` spot check matched the certificate hash and reported
`All verified: true` with one proven atom. The scan produced 58 exit-0
modules and one exit-3 module (`finite_field.mm`, inconclusive). The three
`prelude.mm` skips were imported, contract-trusted atoms, not cache hits.

## Per-module atom counts

| Module | Verified | Unknown | Failed | Skipped |
|---|---:|---:|---:|---:|
| `std/algebra/finite_field.mm` | 0 | 3 | 0 | 0 |
| `std/alloc.mm` | 26 | 0 | 0 | 0 |
| `std/bitwise.mm` | 5 | 0 | 0 | 0 |
| `std/compliance.mm` | 7 | 0 | 0 | 0 |
| `std/concurrency/aviation.mm` | 1 | 0 | 0 | 0 |
| `std/container/binary_heap.mm` | 5 | 0 | 0 | 0 |
| `std/container/bounded_array.mm` | 8 | 0 | 0 | 0 |
| `std/container/deque.mm` | 7 | 0 | 0 | 0 |
| `std/container/priority_queue.mm` | 3 | 0 | 0 | 0 |
| `std/container/ring_buffer.mm` | 5 | 0 | 0 | 0 |
| `std/container/safe_list.mm` | 8 | 0 | 0 | 0 |
| `std/container/safe_queue.mm` | 8 | 0 | 0 | 0 |
| `std/container/set.mm` | 3 | 0 | 0 | 0 |
| `std/container/sorted_list.mm` | 3 | 0 | 0 | 0 |
| `std/container/sorted_map.mm` | 10 | 0 | 0 | 0 |
| `std/container/stack.mm` | 4 | 0 | 0 | 0 |
| `std/container/verified_vector.mm` | 5 | 0 | 0 | 0 |
| `std/contracts.mm` | 15 | 0 | 0 | 0 |
| `std/core.mm` | 11 | 0 | 0 | 0 |
| `std/core_guards.mm` | 4 | 0 | 0 | 0 |
| `std/core_predicates.mm` | 3 | 0 | 0 | 0 |
| `std/core_ranges.mm` | 4 | 0 | 0 | 0 |
| `std/crypto/hash.mm` | 4 | 0 | 0 | 0 |
| `std/crypto/hmac.mm` | 3 | 0 | 0 | 0 |
| `std/crypto/primitives.mm` | 4 | 0 | 0 | 0 |
| `std/crypto/signature.mm` | 3 | 0 | 0 | 0 |
| `std/effects.mm` | 0 | 0 | 0 | 0 |
| `std/file.mm` | 5 | 0 | 0 | 0 |
| `std/hash.mm` | 4 | 0 | 0 | 0 |
| `std/http.mm` | 12 | 0 | 0 | 0 |
| `std/http_secure.mm` | 8 | 0 | 0 | 0 |
| `std/http_server.mm` | 4 | 0 | 0 | 0 |
| `std/iter.mm` | 5 | 0 | 0 | 0 |
| `std/json.mm` | 20 | 0 | 0 | 0 |
| `std/libc.mm` | 9 | 0 | 0 | 0 |
| `std/list.mm` | 26 | 0 | 0 | 0 |
| `std/math/abs.mm` | 1 | 0 | 0 | 0 |
| `std/math/clamp.mm` | 4 | 0 | 0 | 0 |
| `std/math/factorial.mm` | 2 | 0 | 0 | 0 |
| `std/math/fibonacci.mm` | 2 | 0 | 0 | 0 |
| `std/math/fixed_point.mm` | 12 | 0 | 0 | 0 |
| `std/math/gcd.mm` | 5 | 0 | 0 | 0 |
| `std/math/log2.mm` | 1 | 0 | 0 | 0 |
| `std/math/min_max.mm` | 3 | 0 | 0 | 0 |
| `std/math/patterns.mm` | 5 | 0 | 0 | 0 |
| `std/math/pow.mm` | 2 | 0 | 0 | 0 |
| `std/math/pow_nat.mm` | 2 | 0 | 0 | 0 |
| `std/math/safe_div.mm` | 2 | 0 | 0 | 0 |
| `std/math/safe_mul.mm` | 2 | 0 | 0 | 0 |
| `std/math/sqrt.mm` | 1 | 0 | 0 | 0 |
| `std/option.mm` | 11 | 0 | 0 | 0 |
| `std/ownership.mm` | 5 | 0 | 0 | 0 |
| `std/prelude.mm` | 0 | 0 | 0 | 3 |
| `std/result.mm` | 12 | 0 | 0 | 0 |
| `std/settlement.mm` | 7 | 0 | 0 | 0 |
| `std/stack.mm` | 5 | 0 | 0 | 0 |
| `std/string/validator.mm` | 2 | 0 | 0 | 0 |
| `std/string_utils.mm` | 9 | 0 | 0 | 0 |
| `std/trait/iterable.mm` | 3 | 0 | 0 | 0 |
| **Total (59 modules, 356 atoms)** | **350** | **3** | **0** | **3** |

## Classification of the three certificate unknowns

All three are in [`std/algebra/finite_field.mm`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/std/algebra/finite_field.mm).
The declarations take `i64` parameters, have `requires: p > 0`, and record
`encoding: int` and logic fragment tag `finite_field`. The body result is
bound to `result` in the postcondition.

| Atom and source lines | Body → ensures | Why structural v1 does not apply | Separate finite-field path |
|---|---|---|---|
| `ff_zero_eq_zero` (6–11) | `ff_zero(p)` → `ff_eq(result, 0, p)` | Equality modulo a variable positive modulus is not equality over the v1 Nat model. | Zero-specific bridge template using `ff_eq_refl`. |
| `ff_mul_add_distributive` (17–22) | `ff_mul(a, ff_add(b, c, p), p)` → `ff_eq(result, ff_add(ff_mul(a, b, p), ff_mul(a, c, p), p), p)` | Signed integer arithmetic with nested modular reductions; ordinary Nat addition and multiplication do not model those reductions. | Modular normalization and distributivity via `mumei_ff_mod`. |
| `ff_pow_square_expands` (29–34) | `ff_pow(a, 2, p)` → `ff_eq(result, ff_mul(a, a, p), p)` | Modular exponentiation requires both remainder and exponentiation, neither represented by v1. It also carries the `nonlinear_arithmetic` tag. | Exponent-aware modular normalization via `mumei_ff_pow`. |

[`mumei-core/src/verification/fragment.rs`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/mumei-core/src/verification/fragment.rs#L1006)
recognizes the finite-field helpers in the contract/body.
[`src/commands/verify.rs::verify_single_atom_inner`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/src/commands/verify.rs#L1048)
inserts `("unknown", "unknown")` and returns before solver verification.
The raw log prints `Z3 returned unknown` together with
`finite-field semantics require Lean bridge` for each of the three.
That message comes from the pre-solver branch, not from a solver result.
Likewise, the bundle's `z3_unknown` reasons (two rows) and
`nonlinear_arithmetic` reason (one row) do not establish solver execution.

[PR #173](https://github.com/mumei-lang/mumei-lean/pull/173)'s
[audit-only v1 catalog](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/structural/structural_lemma_catalog_v1.json)
and [Lean model](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/MumeiLean/StructuralLemmas/Boolean.lean) cover
binder-free Nat arithmetic, comparison, Boolean and conditional expressions.
They do not provide a production translation to those models. The dedicated
finite-field bridge instead lowers these operations to integer modular
semantics. Its code and [existing E2E coverage](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/tests/test_lean_bridge_e2e.py)
establish which paths handle
the shapes above; this measurement did not re-run those paths on the new
artifacts. A finite-field proof cannot count as a structural-lane
`lean_verified` promotion.

[PR #174](https://github.com/mumei-lang/mumei-lean/pull/174)'s
[docs-first binder design](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/docs/analysis/2026-12-06-binder-migration-phase3-design.md)
recommends de Bruijn indices, shifting and substitution for bound
variables, leaving the representation of free variables open. Atom
parameters do not introduce binding constructs inside these expressions.
None of the three needs capture-avoiding substitution; binder migration
would not supply modular semantics or production integration.

## Re-entry criteria

Do not broaden v1 or start binder migration for this population. Reopen
scope for binders, arrays, quantifiers or recursion only when a real,
naturally occurring obligation is recorded with a **solver-emitted**
`Unknown`, falls outside existing dedicated lanes, and demonstrably
requires the proposed construct. Pin the source and raw solver evidence,
show that a faithful model can represent the obligation without weakening
it, and then seek review for the smallest necessary extension. For binders,
keep the PR #174 design review and its open free-variable decision ahead
of implementation. Do not count synthetic probes, routing skips or
dedicated-lane proofs as structural successes.

## Separate exact-axiom-set follow-up

The live run of [`scripts/check_structural_lemmas.py`](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/scripts/check_structural_lemmas.py)
reported `Structural lemma build and axiom audit: PASS`. All **8/8**
kernel-checked theorems matched the catalog set `{propext}`. In the
negative control, a stubbed successful audit returned `axioms: []` for
each theorem while the catalog was unchanged; `check()` incorrectly
returned `True`. The checker rejects observed axioms outside the allowed
set but does not reject missing cataloged axioms. Track exact set equality
and regression coverage in a separate focused fix PR. The negative
control is not live Lean output.

## Evidence pins

Raw run files are VM-local, preserved under
`/home/ubuntu/phase4_std_measurement/`, and not committed with this report.
`manifest.json` contains the full scan, per-atom statuses, commands, and
artifact identities. The catalog and baseline are committed inputs, not
live evidence. For the merged (19) runbook, the patch bytes are
`patch_digest_input = git diff --binary --full-index <merge>^1 <merge>` at
the PR #176 merge above; its Git blob SHA used `git hash-object --stdin`.

| Artifact | SHA-256 | Bytes | Git blob SHA |
|---|---|---:|---|
| `raw/std/algebra/finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12783 | `dbce6be120fed82b50c88a36a4d8c76d73ea8794` |
| `raw/std/algebra/finite_field.escalation-bundle.json` | `39c6dda786dfe9ce396b30d69304256c84007fefea124dcdab78f49cfeca7430` | 8572 | `9bbd308671df8079e36cb7e70f839aa926f1b022` |
| `manifest.json` | `30bde7cdbdcd0be4f8cff15aee729380c8ce875ec9af09301ba29031c13e177d` | 88487 | `33038d626e8bc0f9457ad045ff58013063c067ba` |
| `structural-audit/structural_axiom_audit.json` | `415841527edce89c220ea415d6deaa28e00a80a3d4676dae01f805e3380323a6` | 1476 | `f82159f1325309753f5869ae7e87299063a721ce` |
| `structural-negative-control/structural_axiom_audit.json` | `7584e42655d24fcac9507012943a5231e1c1b028db14e352172b71280406ed3f` | 1276 | `23709ae77f729db375549adcb509c44dbacb5f39` |
| `mumei-lean:structural/structural_lemma_catalog_v1.json` | `bd6e159a17d6eab35114134db7c643c8b58b0a3a5872845ced8f767c6dadfaf7` | 6428 | `1c2fe712258c1b2457284499fd9485f3979a978a` |
| `mumei:scripts/std_proof_baseline.json` | `ddc8bbd0f1fc233f8d36b75660a4d9a5772eae3da8f71639a249c69b45a16055` | 753 | `aa03ed61bd6382bba2c8861bab96bb1418bfd3cb` |
| `pr176.patch` | `7ffb19e6148f2393ba5160542b50ae96cde482de61b2e0c6a6e9fc75ec99dd97` | 78269 | `4844fed60cbbff117781f6d2f68279e8acebda01` |
