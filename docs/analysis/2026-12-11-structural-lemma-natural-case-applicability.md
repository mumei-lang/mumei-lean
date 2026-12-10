# Structural lemma lane — natural-case applicability scan

Date: 2026-12-11
Status: negative applicability assessment; no proof, translator, or specification change.

## Verdict

The scan found **no established naturally occurring case to which structural
lemma lane v1 can be applied**. Across **5,616 commit-pinned `.json`/`.jsonl`-suffixed artifacts**,
it recorded **806 artifact-level unknown atom instances** in 60 files and
**138 operationally distinct content/proof keys**. Every instance was either:

- **779 smart-contract dedicated-lane instances** (132 distinct keys), or
- **27 finite-field dedicated/prerouted artifact instances** (6 distinct keys).

In the scanned population, no unknown atom fell outside those existing dedicated or prerouted lanes.
Therefore the correct state of the roadmap item is **dormant prerequisite
unmet**, not successful structural-lane application. This report does not
broaden structural v1, start binder migration, or claim a structural-lane
success rate.

## Scope and method

The scanner read git blobs at fixed repository commits, without executing
solvers or proofs. The `mumei-lean` pin includes the narrow std-cohort trigger
assessment merged in [#184](https://github.com/mumei-lang/mumei-lean/pull/184);
this scan does not replace that assessment, but broadens the artifact inventory
across measurement/audit evidence in five pinned repositories. The input commits
intentionally predate this scan; this is a snapshot, not a claim about artifacts
created after those pins:

| Repository | Commit | Roots |
|---|---|---|
| `mumei-demo` | `d5b88abe8352f52924029a5fa5ccc67430c5df80` | `docs`, `proofs`, `specimens`, `reports`, `evidence`, `scenarios`, `rehearsal`, `cross_spec.json`, `scripts/machine_tv_stability_pins.json` |
| `mumei-agent` | `f939d7c355d072ac2da17d4380669636275639c5` | `reports`, `artifacts`, `evidence`, `docs`, `examples`, `forge_log.json` |
| `mumei-lean` | `f75e68c140f889e03c68a45eaa45d2de8e4cb34b` | `docs/evidence` |
| `mumei-audit-consumer-pilot` | `0a7e7b295afed6ccb1bea833f330d2528ff1d2ee` | `evidence`, `metrics`, `series`, `docs`, `audit-baseline.json` |
| `mumei` | `becfff7bcabd343dc3539afed9efd8711ab5917d` | `docs/evidence`, `benchmarks`, `scripts/std_proof_baseline.json` |

Every `.json` or `.jsonl`-suffixed file under those roots was read and strict-parse
was attempted with duplicate-object-key and non-finite-number rejection. JSONL
inputs were parsed line by line with blank lines rejected; all 171 JSONL inputs
strict-parsed. **5,604/5,616** files strict-parsed. The 12 exceptions are tiny plaintext committed-draft
control files under `evidence/multi-round-measurement/measurement-output/committed-drafts/`
that are merely misnamed with a `.json` suffix; they are retained as
unparseable inventory rows and contribute zero atom rows rather than being
silently dropped. The scanner recursively retained atom-like records carrying
`z3_check_result` or `z3_result_class`, whether they appeared under `atoms`,
`candidates`, module summaries, or per-atom metrics. It records the artifact-internal
`scan_key_path` for each row so sparse summary rows are not silently detached
from their module context. Rows were counted when either field was `"unknown"`.
This marker criterion deliberately includes finite-field live-replay rows whose
`z3_result_class` remains `"unknown"` after `z3_check_result` became
`lean_verified`; those rows are artifact copies, not additional distinct cases.
The 27 finite-field instances span raw scan certificates, escalation bundles,
live-replay certificates/summaries, release-artifact copies, and the std proof
baseline. They are repeated copies of the same finite-field cohort, not 27
distinct cases: the six operational keys are three full-content keys plus three
sparse-summary keys. All 779 smart-contract instances have both fields equal to
`unknown`. Three of those smart-contract rows come from real-OSS dogfood audit
reports in `mumei-agent`; they remain dedicated-lane rows, not structural-v1
candidates. Counts are artifact instances: repeated measurement rounds or copies
can repeat the same logical atom. The distinct-key count is only an operational
content/proof-key deduplication count, not a semantic-equivalence claim.

The scan excludes test fixtures, standalone synthetic probes, schema definitions,
editor/deploy configuration, and task-input files because those are not
measurement/audit result artifacts. Consumer-vendored copies and the `mumei`
std proof baseline summary are included as evidence artifacts; the distinct-key
count deduplicates by content/proof material across repositories, so copying
alone does not create a distinct operational key. Planted specimen/benchmark
artifacts remain inside the scan as overinclusive measurement/audit inputs; the
scan does not relabel their provenance as natural occurrence. The raw std scan
certificates and their later live-replay copies are included through the
`mumei-lean` evidence root. When a retained atom record contains nested Lean or
result metadata carrying the same z3 marker, that nested metadata is treated as
a copy inside the retained row rather than as another artifact row.

## Classification

| Classification | Artifact instances | Operational distinct keys | Structural v1 result |
|---|---:|---:|---|
| Smart-contract dedicated lane | 779 | 132 | Outside v1 and already owned by the smart-contract lane |
| Finite-field dedicated/prerouted | 27 | 6 | Outside v1; finite-field modular semantics require their own path |
| Other/unclassified | 0 | 0 | No candidate for manual structural-lane review |
| **Total** | **806** | **138** | **0 established structural-v1 applications** |

Structural v1 covers narrow binder-free Nat arithmetic, Boolean/comparison,
and conditional arithmetic Lean models. The smart-contract rows are owned by
an existing dedicated lane and concern guard traces, access control, and
checks-effects-interactions-style contract obligations rather than the v1
fragment. The finite-field rows concern equality, multiplication, addition,
and exponentiation modulo a variable positive modulus, which the v1 model does
not faithfully represent. Treating either population as a structural-v1
success would be spec expansion rather than measurement.

## Solver-emission boundary

The inventory does **not** infer solver execution from `z3_result_class` or
`escalation_reason`. For the finite-field std rows, the pinned verifier source
shows that the finite-field branch inserts `("unknown", "unknown")` and returns
before solver verification; the raw log's text `Z3 returned unknown` is therefore
not proof that Z3 emitted `unknown` for those obligations. The smart-contract
rows do not need a solver-emission decision for this assessment because they
are already inside an existing dedicated lane and are outside structural v1.

Accordingly, under the recorded fragment/lane metadata classification, this
scan establishes absence of candidates **outside existing dedicated/prerouted
lanes** in the scanned artifact population. It does not prove that Z3 never
emits `unknown` in any future workload.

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
checks exact schema/key sets and scan inputs, recomputes fragment/tag and
artifact-internal key-path classifications plus summary counts, cross-checks file/atom inventory consistency, rejects unknown
atom counts on unparseable files, requires zero unclassified candidates, and
pins the builder script bytes, the inventory digest, and the exact scan population counts.

Reproduction requires sibling repository object stores containing the pinned
commits:

```bash
python3 scripts/build_structural_lemma_natural_case_scan.py \
  --output /tmp/structural-lemma-natural-case-scan-inventory.json
cmp /tmp/structural-lemma-natural-case-scan-inventory.json \
  docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json
python3 scripts/validate_structural_lemma_natural_case_scan.py
```

## Evidence pins

The scanner's raw output inventory contains per-file sha256, byte count, git
blob id, commit, path, parseability, and unknown-atom counts for every scanned
input artifact. The figures above are recomputed from that inventory by the
validator.

| Artifact | sha256 | Bytes | Git blob |
|---|---|---:|---|
| `docs/evidence/2026-12-11-structural-lemma-natural-case-scan/inventory.json` | `03189f93a06b79ef11f3f2b529f3b42ffe92bda5296e05fc531252748c4ec170` | 2755794 | `e74b1d7854cf2e0adc6c10d44bd4c2decdde6d7f` |
| `scripts/build_structural_lemma_natural_case_scan.py` | `e46ad85fca92f1f9d455e75a150ac1e9561042c8d7571223f474d4175f4c63b0` | 12954 | `5a791a7e1ca6ff56c3bdc88c05b9791387c415da` |
| `scripts/validate_structural_lemma_natural_case_scan.py` | `f3d254d4ea976c960904d423443e143420d025e79c448f091465e43ccb91b8fd` | 14832 | `03d01cf1311d0c5c0ecd459bfe5e22c04b83c05f` |
| `docs/evidence/2026-12-06-phase4-std-scan/logs/proof/std/algebra/finite_field.log` | `cc267335a5f71170e64529d5449d2c2f6668097872012471411e38b0f1e63376` | 750 | `f6013298491bced8205eb295245110c3b9dfb466` |
| `docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12783 | `dbce6be120fed82b50c88a36a4d8c76d73ea8794` |
| `docs/evidence/2026-12-06-phase4-std-scan/manifest.json` | `30bde7cdbdcd0be4f8cff15aee729380c8ce875ec9af09301ba29031c13e177d` | 88487 | `33038d626e8bc0f9457ad045ff58013063c067ba` |
| `structural/structural_lemma_catalog_v1.json` | `bd6e159a17d6eab35114134db7c643c8b58b0a3a5872845ced8f767c6dadfaf7` | 6428 | `1c2fe712258c1b2457284499fd9485f3979a978a` |
| `MumeiLean/StructuralLemmas/Boolean.lean` | `f5ebcb61a3e784895dc4608ba96372386943efa91cdf72d20aa4f7d4ed5fc258` | 8305 | `26e628b073f3122987ade212bf874ed257106804` |
| `mumei-agent@f939d7c355d072ac2da17d4380669636275639c5:agent/strategies/foreign_code_strategy_helpers.py` | `bbebe636a78c0162c0fb26433d542b868a498b77e7491bd842b75d7c9c3ae2d1` | 748558 | `9164ac8d58637b35894c7a77a4df42004d5c09f2` |
| `mumei@fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3:src/commands/verify.rs` | `fd84a36c39f9d1cdf44c5f547f7803bb10fc0f0bcd9977b1437e40f43b82a986` | 142218 | `64245bbe7e1a11c58143ff3056cae703193c571b` |
| `mumei@fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3:mumei-core/src/verification/fragment.rs` | `b32cb7ec43855d1a3002bc330bad88ae3e0dca9e06a32dcb742f814661f1f96e` | 92184 | `8ac7b68a7bfc9015111e3b320e2ea0708770779a` |
| `mumei@fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3:std/algebra/finite_field.mm` | `67a93d3423ce56ed8154ee35986d9720484f2f6748bbd98b5b61784a387cb183` | 1411 | `44c411b48b136519e07e1c6f37e9ba6cca6b1796` |

## Boundary

This is artifact-inventory evidence only. It classifies recorded unknown atoms
by recorded fragment/lane metadata and pinned verifier behavior. It does not
execute solvers or proofs, does not establish translator correctness, proof
adequacy, semantic equivalence, defect absence, approval, or production
acceptance, and does not make the dormant structural-lane roadmap item
complete.
