# Structural lemma lane — natural-case applicability scan

Date: 2026-12-11
Status: negative applicability assessment; no proof, translator, or specification change.

## Verdict

The scan found **no established naturally occurring case to which structural
lemma lane v1 can be applied**. Across **2,214 commit-pinned JSON artifacts**,
it recorded **591 artifact-level unknown atom instances** in 41 files and
**135 operationally distinct content/proof keys**. Every instance was either:

- **585 smart-contract dedicated-lane instances** (132 distinct keys), or
- **6 finite-field dedicated/prerouted artifact instances** (3 distinct keys).

No unknown atom fell outside those existing dedicated or prerouted lanes.
Therefore the correct state of the roadmap item is **dormant prerequisite
unmet**, not successful structural-lane application. This report does not
broaden structural v1, start binder migration, or claim a structural-lane
success rate.

## Scope and method

The scanner read git blobs at fixed repository commits, without executing
solvers or proofs. The `mumei-lean` pin includes the narrow std-cohort trigger
assessment merged in [#184](https://github.com/mumei-lang/mumei-lean/pull/184);
this scan does not replace that assessment, but broadens the artifact inventory
across measurement/audit evidence in three pinned repositories:

| Repository | Commit | Roots |
|---|---|---|
| `mumei-demo` | `d5b88abe8352f52924029a5fa5ccc67430c5df80` | `docs/analysis/evidence`, `proofs`, `specimens` |
| `mumei-agent` | `f939d7c355d072ac2da17d4380669636275639c5` | `reports` |
| `mumei-lean` | `f75e68c140f889e03c68a45eaa45d2de8e4cb34b` | `docs/evidence` |

Every `.json` file under those roots was strict-parsed with duplicate-object-key
and non-finite-number rejection. Nested objects named `atoms` were scanned for unknown markers:
`z3_check_result == "unknown"` or `z3_result_class == "unknown"`. This marker
criterion deliberately includes the finite-field live-replay artifact, whose
three rows keep `z3_result_class == "unknown"` after `z3_check_result` became
`lean_verified`; those rows are artifact copies, not additional distinct cases.
All 585 smart-contract instances have both fields equal to `unknown`. Counts are
artifact instances: repeated measurement rounds or copies can repeat the same
logical atom. The distinct-key count is only an operational content/proof-key
deduplication count, not a semantic-equivalence claim.

The scan excludes test fixtures, standalone synthetic probes,
`mumei-audit-consumer-pilot` vendored copies, and the `mumei` std proof
baseline summary. Planted specimen/benchmark artifacts remain inside the scan
as overinclusive measurement/audit inputs; the scan does not relabel their
provenance as natural occurrence. The raw std scan certificates and their
later live-replay copies are included through the `mumei-lean` evidence root.

## Classification

| Classification | Artifact instances | Operational distinct keys | Structural v1 result |
|---|---:|---:|---|
| Smart-contract dedicated lane | 585 | 132 | Outside v1 and already owned by the smart-contract lane |
| Finite-field dedicated/prerouted | 6 | 3 | Outside v1; finite-field modular semantics require their own path |
| Other/unclassified | 0 | 0 | No candidate for manual structural-lane review |
| **Total** | **591** | **135** | **0 established structural-v1 applications** |

Structural v1 covers narrow binder-free Nat arithmetic, Boolean/comparison,
and conditional arithmetic Lean models. The smart-contract rows concern guard
traces, access control, and checks-effects-interactions-style contract
obligations. The finite-field rows concern equality, multiplication,
addition, and exponentiation modulo a variable positive modulus. Neither
population is represented faithfully by the v1 model, and treating either as
a structural-v1 success would be spec expansion rather than measurement.

## Solver-emission boundary

The inventory does **not** infer solver execution from `z3_result_class` or
`escalation_reason`. For the finite-field std rows, the pinned verifier source
shows that the finite-field branch inserts `("unknown", "unknown")` and returns
before solver verification; the raw log's text `Z3 returned unknown` is therefore
not proof that Z3 emitted `unknown` for those obligations. The smart-contract
rows do not need a solver-emission decision for this assessment because they
are already inside an existing dedicated lane and are outside structural v1.

Accordingly, this scan establishes absence of candidates **outside existing
dedicated/prerouted lanes** in the scanned artifact population. It does not
prove that Z3 never emits `unknown` in any future workload.

## Dormant prerequisite and re-entry rule

Do not broaden structural v1 or start binder migration for the scanned
population. Reopen scope only when a real, naturally occurring obligation is
recorded with solver-emitted `Unknown`, outside existing dedicated lanes, with
pinned source and raw solver evidence. Before implementation, demonstrate a
faithful model without weakening the obligation and obtain review for the
smallest necessary extension. Synthetic probes, routing skips, dedicated-lane
proofs, and artifact copies do not count as structural-lane applications.

## Validation

`python3 scripts/validate_structural_lemma_natural_case_scan.py` returned
`outcome: verified` with no problems. The validator strict-parses the inventory,
checks exact schema/key sets and scan inputs, recomputes classifications and
summary counts, cross-checks file/atom inventory consistency, requires zero
unclassified candidates, and pins the builder script bytes.

Reproduction requires sibling repository object stores containing the pinned
commits:

```bash
python3 scripts/build_structural_lemma_natural_case_scan.py \
  --output /tmp/structural-lemma-natural-case-scan-inventory.json
python3 scripts/validate_structural_lemma_natural_case_scan.py
```

## Evidence pins

The scanner's raw output inventory contains per-file sha256, byte count, git
blob id, commit, path, parseability, and unknown-atom counts for every scanned
input artifact. The figures above are recomputed from that inventory by the
validator.

| Artifact | sha256 | Bytes | Git blob |
|---|---|---:|---|
| `docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json` | `b9881cce804db556c6e3b86acb56c96bb0f8de853d314b75e81cd3236b1b74d2` | 1258313 | `65d91d36787aebaa64889f1ee902b5bc98715b08` |
| `scripts/build_structural_lemma_natural_case_scan.py` | `cbc753593bc79f290934a57318ab2f2afeb11f6949a06fbba3993afe9115e7d1` | 11163 | `225d91327bea3bd8f28ef3a4f6437a16b5173c79` |
| `scripts/validate_structural_lemma_natural_case_scan.py` | `baee52f00c0b6dd3ef1457c50ec8f617e0ee23b8c5d393be0a74dc01667e760c` | 12396 | `373c5fdb7546751c827826195e2e0c703dd5ff8e` |
| `docs/evidence/2026-12-06-phase4-std-scan/logs/proof/std/algebra/finite_field.log` | `cc267335a5f71170e64529d5449d2c2f6668097872012471411e38b0f1e63376` | 750 | `f6013298491bced8205eb295245110c3b9dfb466` |
| `docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12783 | `dbce6be120fed82b50c88a36a4d8c76d73ea8794` |
| `docs/evidence/2026-12-06-phase4-std-scan/manifest.json` | `30bde7cdbdcd0be4f8cff15aee729380c8ce875ec9af09301ba29031c13e177d` | 88487 | `33038d626e8bc0f9457ad045ff58013063c067ba` |
| `structural/structural_lemma_catalog_v1.json` | `bd6e159a17d6eab35114134db7c643c8b58b0a3a5872845ced8f767c6dadfaf7` | 6428 | `1c2fe712258c1b2457284499fd9485f3979a978a` |
| `MumeiLean/StructuralLemmas/Boolean.lean` | `f5ebcb61a3e784895dc4608ba96372386943efa91cdf72d20aa4f7d4ed5fc258` | 8305 | `26e628b073f3122987ade212bf874ed257106804` |
| `mumei@fb5b4652:src/commands/verify.rs` | `fd84a36c39f9d1cdf44c5f547f7803bb10fc0f0bcd9977b1437e40f43b82a986` | 142218 | `64245bbe7e1a11c58143ff3056cae703193c571b` |
| `mumei@fb5b4652:mumei-core/src/verification/fragment.rs` | `b32cb7ec43855d1a3002bc330bad88ae3e0dca9e06a32dcb742f814661f1f96e` | 92184 | `8ac7b68a7bfc9015111e3b320e2ea0708770779a` |
| `mumei@fb5b4652:std/algebra/finite_field.mm` | `67a93d3423ce56ed8154ee35986d9720484f2f6748bbd98b5b61784a387cb183` | 1411 | `44c411b48b136519e07e1c6f37e9ba6cca6b1796` |

## Boundary

This is artifact-inventory evidence only. It classifies recorded unknown atoms
by recorded fragment/lane metadata and pinned verifier behavior. It does not
execute solvers or proofs, does not establish translator correctness, proof
adequacy, semantic equivalence, defect absence, approval, or production
acceptance, and does not make the dormant structural-lane roadmap item
complete.
