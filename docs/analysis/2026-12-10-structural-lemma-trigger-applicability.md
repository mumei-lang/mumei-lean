# Structural-lemma lane trigger applicability assessment

Date: 2026-12-10
Status: audit-only evidence assessment; no proof, verdict, translator, or production integration change.

## Verdict

**Implementation is not required for the measured std-unknown population.** The current pinned evidence still gives structural lemma lane v1 applicability of **0/3** among certificate `unknown` atoms and **0/3** structural-lane re-entry triggers. There is also **0/356** solver-emitted `Unknown` evidence in the scanned atom population: all three certificate `unknown` rows are consistent with finite-field routing before a solver query, not solver output.

No human or external dependency blocks this assessment. Future lane expansion remains blocked on new evidence, not on implementation effort: a real, naturally occurring obligation must produce solver-emitted `Unknown`, fall outside dedicated lanes, and have a faithful structural model pinned without weakening the obligation.

## Exact trigger conditions

The structural lane is audit-only. It does not currently promote atoms or change certificates. Under the existing scoping and re-entry criteria, all of the following are required before implementation scope should reopen:

1. a real, naturally occurring obligation in a tracked input population — synthetic probes do not count;
2. solver-emitted `Unknown` established from pinned solver/raw process evidence — routing inserts, certificate strings, or escalation reasons alone do not count;
3. the obligation falls outside existing dedicated lanes such as the finite-field bridge;
4. the obligation either fits a catalogued structural fragment or demonstrably requires the smallest proposed extension;
5. a faithful model can represent the obligation without weakening it, with source and raw solver evidence digest-pinned;
6. the result remains audit evidence only unless a separate reviewed integration design changes that boundary.

The v1 catalog covers only the narrow fragments `binder_free_boolean_over_nat_arithmetic` and `binder_free_conditional_arithmetic`. It has no production translation or renderer-fidelity integration.

## Current evidence recomputation

The assessor reread all **59** vendored std proof certificates under the phase-4 scan evidence and recomputed **356** atom rows: **350 `unsat`, 3 `unknown`, 3 `skipped`**. This matches the scan manifest after its `verified`/`unsat` vocabulary difference is accounted for. The only unknown rows remain:

| atom | certificate evidence | solver boundary | structural v1 applicability | trigger |
| --- | --- | --- | --- | --- |
| `ff_zero_eq_zero` | `unknown`, tags `[finite_field]`, encoding `int` | `solver_process_metadata.process_start_time` empty; consistent with pre-solver finite-field routing | outside scope: modular finite-field semantics, not v1 Nat arithmetic | no |
| `ff_mul_add_distributive` | `unknown`, tags `[finite_field]`, encoding `int` | same | outside scope: nested modular arithmetic, not v1 Nat arithmetic | no |
| `ff_pow_square_expands` | `unknown`, tags `[nonlinear_arithmetic, finite_field]`, encoding `int` | same | outside scope: modular exponentiation/nonlinear arithmetic, not v1 Nat arithmetic | no |

Totals recomputed into `assessment.json`:

| measure | count |
| --- | ---: |
| certificate `unknown` atoms | 3 |
| solver-emitted unknown atoms established | 0 |
| atoms with pre-solver finite-field routing evidence | 3 |
| structural v1 applicable atoms | 0 |
| structural lane re-entry trigger atoms | 0 |

Thus the state has **not changed** from the prior 0/3 applicability assessment. The structural catalog digest is unchanged from the prior report. The only structural checker change since then is the exact axiom-set enforcement fix; it does not broaden the catalog fragments or alter std scan inputs.

## Finite-field routing, solver unknowns, and live replay are separate evidence lanes

- **Finite-field routing:** the pinned certificates carry `finite_field` in `logic_fragment_tags` and an empty solver process start time. The pinned mumei source at `fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3` routes finite-field atoms to `("unknown", "unknown")` before solver verification. This explains the certificate rows but is not a solver result.
- **Solver unknown:** no pinned solver response bytes establish solver-emitted `Unknown` for these rows. The scan log wording `Z3 returned unknown` and bundle reasons are routing/diagnostic text, not raw solver output.
- **Finite-field live replay:** both vendored replay routes report **3/3 `lean_verified`** generated-theorem outcomes for the same proof hashes, with `known_witness_used: false`, `scoped_allowance_applied: false`, and consumer audit `overall_status: pass`. This is evidence about the dedicated finite-field bridge's generated Lean theorems only. It does not count as structural-lane success, does not rewrite the original scan outcomes, and does not establish translator semantic preservation.
- **Structural audit:** the current structural audit-only lane was rerun for this assessment. It reported PASS, **8/8** theorems audited, every observed axiom set exactly `{"propext"}`, and no problems. This confirms the narrow audit lane builds at the current evidence revision; it does not make any std unknown applicable to that lane.

## Decision

**Decision: implementation not required.** Do not broaden v1, start binder migration, or add finite-field work as a structural-lane implementation for this population. The finite-field atoms already have separate dedicated-lane generated-theorem evidence, and the structural trigger conditions are absent.

**Not blocking:** this assessment itself.

**Evidence-blocked future trigger:** a new solver-emitted `Unknown` outside dedicated lanes, with source and solver bytes pinned and a faithful structural model. Until then there is no structural-lane success rate to compute.

## Digest pins

### New assessment artifacts

| artifact | SHA-256 | bytes |
| --- | --- | ---: |
| `docs/evidence/2026-12-10-structural-lemma-trigger-applicability/assessment.json` | `ffc15ec05fb57bc7ce239bdc2149e52fd0c104cba3097b2041ef265ab23e8539` | 10,814 |
| `docs/evidence/2026-12-10-structural-lemma-trigger-applicability/SHA256SUMS` | `11108f10c06d7388158908c69ffd0ffff015c513806cd5764010a5843dcc1882` | 473 |
| `docs/evidence/2026-12-10-structural-lemma-trigger-applicability/current-structural-audit/structural_axiom_audit.json` | `415841527edce89c220ea415d6deaa28e00a80a3d4676dae01f805e3380323a6` | 1,476 |
| `docs/evidence/2026-12-10-structural-lemma-trigger-applicability/current-structural-audit/MumeiLean_StructuralLemmas_Boolean.build.log` | `8df8beb2335aeca15919818fe84c8a328d655e41d0b3406e35642a97d651e687` | 124 |
| `docs/evidence/2026-12-10-structural-lemma-trigger-applicability/current-structural-audit/MumeiLean_StructuralLemmas_Boolean.audit.log` | `2d1f8e354eac73004fa3bb55ef73ec7525af1c542d019803b24ced25d14233e2` | 701 |
| `scripts/assess_structural_lemma_trigger_applicability.py` | `fa9e95e68413f4440674d5d91296f2d5bc8f63f96d2242d0963b67b29d47f7dc` | 14,422 |
| `tests/test_structural_lemma_trigger_applicability.py` | `021d9afc0d7a907efe865d528bdf0b48deeffc5bdf2eb7e64de60dfdf977cbe3` | 7,352 |

### Assessment inputs

| artifact | SHA-256 | bytes |
| --- | --- | ---: |
| `docs/evidence/2026-12-06-phase4-std-scan/SHA256SUMS` | `3092a386e8598790954d2276873ce03ff9bab92a9b0518d41541691b266f0e98` | 12,819 |
| `docs/evidence/2026-12-06-phase4-std-scan/manifest.json` | `30bde7cdbdcd0be4f8cff15aee729380c8ce875ec9af09301ba29031c13e177d` | 88,487 |
| `docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12,783 |
| `docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.escalation-bundle.json` | `39c6dda786dfe9ce396b30d69304256c84007fefea124dcdab78f49cfeca7430` | 8,572 |
| `docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay/SHA256SUMS` | `25b536e1c566f2494d35213165e14df780ced38273c419963d7a7dda636f6dbb` | 2,128 |
| `docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay/cert_run/replay/finite_field.lean-cert.json` | `46839a8dbb0b724b0ebdea4567381083df2d467db24c79ad9381da779970d233` | 63,001 |
| `docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay/bundle_run/replay/finite_field.lean-cert.json` | `604de2488d67a1ace63148ff8f3e54b5f99d5f275f8c94fa793186cf1d0c7eb9` | 59,038 |
| `structural/structural_lemma_catalog_v1.json` | `bd6e159a17d6eab35114134db7c643c8b58b0a3a5872845ced8f767c6dadfaf7` | 6,428 |
| `MumeiLean/StructuralLemmas/Boolean.lean` | `f5ebcb61a3e784895dc4608ba96372386943efa91cdf72d20aa4f7d4ed5fc258` | 8,305 |
| `scripts/check_structural_lemmas.py` | `211cb2e0e72f84fd91302ca736004b348f51c5982910875ca81d7f241ab22212` | 6,376 |

### External source pins used for routing interpretation

These are git-object pins at mumei `fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3`; they are references for interpretation, not vendored live solver evidence.

| source | SHA-256 | bytes | git blob SHA |
| --- | --- | ---: | --- |
| `mumei:src/commands/verify.rs` | `fd84a36c39f9d1cdf44c5f547f7803bb10fc0f0bcd9977b1437e40f43b82a986` | 142,218 | `64245bbe7e1a11c58143ff3056cae703193c571b` |
| `mumei:mumei-core/src/verification/fragment.rs` | `b32cb7ec43855d1a3002bc330bad88ae3e0dca9e06a32dcb742f814661f1f96e` | 92,184 | `8ac7b68a7bfc9015111e3b320e2ea0708770779a` |
| `mumei:std/algebra/finite_field.mm` | `67a93d3423ce56ed8154ee35986d9720484f2f6748bbd98b5b61784a387cb183` | 1,411 | `44c411b48b136519e07e1c6f37e9ba6cca6b1796` |

## Reproduction commands

```bash
# Verify the vendored scan and finite-field replay pinlists.
(cd docs/evidence/2026-12-06-phase4-std-scan && sha256sum -c SHA256SUMS)
(cd docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay && sha256sum -c SHA256SUMS)

# Rerun the current structural audit-only lane.
mkdir -p /tmp/structural-audit
PATH="$HOME/.elan/bin:$PATH" \
  python3 scripts/check_structural_lemmas.py --out-dir /tmp/structural-audit

# Recompute the trigger applicability assessment.
python3 scripts/assess_structural_lemma_trigger_applicability.py \
  --output /tmp/structural-lemma-trigger-assessment.json
sha256sum /tmp/structural-lemma-trigger-assessment.json \
  docs/evidence/2026-12-10-structural-lemma-trigger-applicability/assessment.json
cmp /tmp/structural-lemma-trigger-assessment.json \
  docs/evidence/2026-12-10-structural-lemma-trigger-applicability/assessment.json

# Validate the assessment artifact and boundary tests.
PYTHONPATH=scripts python3 -m pytest \
  tests/test_structural_lemma_trigger_applicability.py -q
```

Expected assessment digest at this revision: `ffc15ec05fb57bc7ce239bdc2149e52fd0c104cba3097b2041ef265ab23e8539` when reproduced from the same repository bytes. Expected pytest result: **14 passed**.

## Remaining `not_established`

1. Translator semantic preservation from mumei source semantics to generated Lean theorems.
2. Production renderer fidelity or renderer/model joins.
3. Any future workload with solver-emitted `Unknown` outside dedicated lanes.
4. Structural-lane success rate for solver-emitted unknowns; the cohort is empty.
5. Correctness, adequacy, soundness, completeness, approval, productivity, or outcome quality of the measured programs.
