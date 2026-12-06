# Phase 4 std unknowns — finite-field taxonomy and live replay

Date: 2026-12-06
Status: v0.7.4 readiness analysis only; no proof or verdict changes.

## Executive summary

All three certificate `unknown` atoms from the [vendored std scan](https://github.com/mumei-lang/mumei-lean/pull/180)
already reach **3/3 `lean_verified`** through the existing finite-field
bridge on `develop`. This held separately for the vendored proof certificate
and escalation bundle. The live kernel axiom sets were `{}`, `{propext}`,
and `{propext}`, respectively. On both outputs, live
`verify_axiom_audit.py` returned `overall_status: pass`.

Structural lemma lane v1 applicability remains **0/3 (0.0%)**. The
finite-field proofs do not count toward that lane. No separate bridge
lemma, tactic, or translator implementation PR is needed for these three
atoms. The candidates below are initial-build or latency optimizations,
or possible future generalizations.

## Pinned raw input evidence

Inputs are from the [#180 merge](https://github.com/mumei-lang/mumei-lean/commit/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a)
(`5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a`), under
`docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/`. Replay used the
same `mumei-lean` commit and pinned Lean v4.15.0. The original scan used
mumei `fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3` and Z3 4.14.1.

| Raw file | SHA-256 | Bytes | Git blob SHA |
| --- | --- | ---: | --- |
| `finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12783 | `dbce6be120fed82b50c88a36a4d8c76d73ea8794` |
| `finite_field.escalation-bundle.json` | `39c6dda786dfe9ce396b30d69304256c84007fefea124dcdab78f49cfeca7430` | 8572 | `9bbd308671df8079e36cb7e70f839aa926f1b022` |

Both raw inputs and both bridge exports preserve these atom identities:

| Atom | `proof_hash` |
| --- | --- |
| `ff_zero_eq_zero` | `8dad6224dc6c8bea641ab092db5f644b3fe2ddb46f9d2e4bf3543590f7ea89e5` |
| `ff_mul_add_distributive` | `615d1a5ca314267175d41944d78cbc81f740e13075faffd0d4adff9184685270` |
| `ff_pow_square_expands` | `f5ee24d389fd602edd9bef7c20ac55be92d7b2c8bedea7ff38c1e7da08890a4f` |

**Why the original scan reported `unknown`:** In the pinned mumei code,
[`fragment.rs`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/mumei-core/src/verification/fragment.rs#L1006-L1017)
recognizes finite-field helpers in the source. When the atom has the
`finite_field` tag,
[`verify_single_atom_inner`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/src/commands/verify.rs#L1048-L1065)
records `("unknown", "unknown")` and returns before the solver call for
that obligation. The vendored proof certificate has
`solver_process_metadata.process_start_time: ""` for all three. Its
`unknown_fragment` spec status and the
[raw scan log](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/docs/evidence/2026-12-06-phase4-std-scan/logs/proof/std/algebra/finite_field.log)
are consistent with this route. The log's `Z3 returned unknown` wording and
the bundle's `z3_unknown` reason are not solver results. The std scan did
not run Lean escalation; these replays do not rewrite its outcomes.

## Per-atom taxonomy and live replay

All three atoms have `encoding: int` and `requires: p > 0`; the bundle
classifies each as a `postcondition`. On both input routes, the translator
classifies the precondition as `arithmetic_obligation` and the body and
postcondition as `finite_field_obligation`. There were **0 partial
translations** and no unsupported syntax or manual-lemma reasons. The raw
`translator_ir` does not supply an atom-level `obligation_class`, so
[`obligation_class_of`](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/scripts/tactic_search.py#L120-L133)
uses the primary fragment tag as the tactic-history key, not the local
expression class.

| Atom and raw fragment tags | Body → postcondition | Replay on both input routes |
| --- | --- | --- |
| [`ff_zero_eq_zero`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/std/algebra/finite_field.mm#L6-L11): `finite_field`; reason `z3_unknown` | `ff_zero(p)` → `ff_eq(result, 0, p)` | `_finite_field_zero_eq_proof` rewrites by `h_body`, unfolds the generated result, and closes with the cataloged `MumeiLean.Algebra.ff_eq_refl`. No build error for this theorem and no ladder search. Axioms: `{}`. |
| [`ff_mul_add_distributive`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/std/algebra/finite_field.mm#L17-L22): `finite_field`; reason `z3_unknown` | `ff_mul(a, ff_add(b, c, p), p)` → `ff_eq(result, ff_add(ff_mul(a, b, p), ff_mul(a, c, p), p), p)` | No dedicated distributivity template. Initial `mumei_arith_deep` left `Finite_field.lean:41:148: unsolved goals`. At `build_failure`, history key `finite_field` moved `mumei_ff_mod` first; it was adopted immediately. The tactic normalizes the nested modular sums and products using the existing `emod_add_emod_*` and `emod_mul_emod_*` lemmas. Axioms: `{propext}`. |
| [`ff_pow_square_expands`](https://github.com/mumei-lang/mumei/blob/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3/std/algebra/finite_field.mm#L29-L34): `nonlinear_arithmetic`, `finite_field`; reason `nonlinear_arithmetic` | `ff_pow(a, 2, p)` → `ff_eq(result, ff_mul(a, a, p), p)` | No dedicated square template. Initial `mumei_arith_deep` left `Finite_field.lean:54:99: unsolved goals`. The `nonlinear_arithmetic` history key did not reorder the ladder. `mumei_ff_mod` did not close the goal; the final `mumei_ff_pow` adds `Int.reduceToNat` and `emod_pow_emod` and was adopted. Axioms: `{propext}`. |

The square's recorded candidate order was `omega`, `linarith`,
`nlinarith`, `positivity`, `norm_num`, `ring` (emits `ring1`),
`field_simp`, `decide`, `simp_arith`, `mumei_field`, `mumei_ff_mod`,
`aesop`, `tauto`, `mumei_list`, `mumei_order`, `mumei_induct`,
`mumei_ff_pow`. These are proof-search steps, not changes to the generated
theorem statements.

Both runs rebuilt successfully after tactic search. All exported atoms had
`known_witness_used: false` and `scoped_allowance_applied: false`. The live
consumer audit checked the producer audit JSON, toolchain pin and fresh
`#print axioms` output; all raw and effective verdicts were `passed`.

### Reproduction and generated file pin

Replay outputs are VM-local under
`/home/ubuntu/repos/ff-bridge-probe.22YXUq/{cert_run,bundle_run}/replay/`.
Use two isolated copies of the pinned `mumei-lean` tree with Lake
dependencies available. Run this from the parent of those copies, leaving
the main checkout's `generated/` untouched. Use the
[committed tactic history](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/data/tactic_search_history.json)
from that commit, not history learned from other runs. Run in fresh copies
to retain the same first-build behavior.

```bash
export PATH="$HOME/.elan/bin:$PATH"
raw=docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra
replay() (
  cd "$1" || exit 1
  mkdir -p generated/Generated &&
  python scripts/bridge.py "$2" "$raw/$3" \
    --repo-dir "$PWD" --out-dir "$PWD/replay" \
    --tactic-search-history "$PWD/data/tactic_search_history.json" \
    --lean-cert-out "$PWD/replay/finite_field.lean-cert.json" \
    --summary-json "$PWD/replay/summary.json" &&
  python scripts/verify_axiom_audit.py \
    --cert replay/finite_field.lean-cert.json --raw-audit replay/axiom_audit.json \
    --toolchain-file lean-toolchain --run-lean --repo-dir "$PWD" > replay/consumer-audit.json
)
replay cert_run --cert finite_field.proof-cert.json &&
replay bundle_run --escalation-bundle finite_field.escalation-bundle.json
```

Both runs generated byte-identical Lean source:

| Path relative to `replay/` | SHA-256 | Bytes | Git blob SHA |
| --- | --- | ---: | --- |
| `Generated/Std/Algebra/Finite_field.lean` | `c899706e95d9eaf33ac471f0e4338dc0da311f134957a0d56369a1d0b23be769` | 3823 | `7b7c96735f696955f0e60ddb10680805510cce4a` |

## Resolution candidates and trust impact

| Candidate | Benefit and applicability | Soundness and trust impact |
| --- | --- | --- |
| Dedicated distributivity or square lemma in [`MumeiLean/Algebra.lean`](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/MumeiLean/Algebra.lean) | Could avoid the first-build failure for those two shapes. Zero already has a dedicated proof template using the general reflexivity lemma. | Match the same body and postcondition under the same precondition. Kernel-check the lemma and its use, then re-audit the generated theorems; adding a lemma to the catalog changes the bridge lemma hash and requires regenerated, compatible evidence. |
| Tune the [tactic ladder](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/scripts/tactic_search.py) or its history | `mumei_ff_mod` is already first for the observed distributivity key. Earlier `mumei_ff_pow` for matching modular exponentiation could reduce search work; this replay does not benchmark such an optimization. | Keep the generated statement and `h_body` unchanged. Validate that ranking does not hurt other obligations, and recheck the final build and kernel axiom sets. Do not treat probe success alone as a proof. |
| Extend the [translator](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/scripts/expr_translator.py) | Not needed for any of these three; reserve for genuinely unsupported source forms. | A wider translation requires a separate semantic correspondence argument for source integers, modular operations and exponentiation versus Lean `Int` (including narrowing/overflow or exponent-domain behavior where relevant). Kernel checking alone cannot supply that argument. |

Lean's kernel checks the **proof of the generated theorem**; the axiom
audit checks the proof's axiom dependencies against policy. Neither
establishes that the translator preserves source semantics or that the source contract is
adequate. Any future change must keep the original specifications, regenerate
certificates and hashes rather than edit them, and check that no `sorryAx`
or other additional axiom appears. The observed sets `{}` and `{propext}`
are the baseline for these atoms.

**Decision:** Do not open an implementation PR for these three atoms.
Keep the finite-field bridge and structural lemma lane strictly separate.
