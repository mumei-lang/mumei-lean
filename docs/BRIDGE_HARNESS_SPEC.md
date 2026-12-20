# Bridge Harness Specification

This document externalizes the `mumei-lean` escalation bridge as an NLAH-style
harness contract. The bridge remains deterministic Python + Lean 4 execution;
the contract below describes which artifacts are accepted, how state flows
between steps, and when an atom may be marked `lean_verified`.

For the artifact-level contract covering `.proof-cert.json`, generated Lean,
`lake build`, `.lean-cert.json`, and summary JSON, see
[`LEAN_HARNESS_CONTRACT.md`](LEAN_HARNESS_CONTRACT.md).

Vocabulary is inherited from the cross-project roadmap: `harness_contract`, `intent_fidelity`, `artifact_paths`, `budget_policy_fingerprint`, and `lean_verified` are the only canonical field names.

## Distributed bundle verification

Consumers of a distributed `std-proof-bundle.json` should use its
`artifact_paths` to locate the packaged per-module certificate and source, then
check the corresponding `lean_provenance` entry. Promotion requires
`z3_check_result == "lean_verified"` plus matching `translator_version` and
`bridge_lemma_hash`; `manual_lemma_reason` must be inspected and must not hide an
unresolved manual obligation. Re-run the packaged certificate with
`mumei verify-cert <certificate> <source> --strict`. Where the mumei acceptance
path allows Lean results, add `--allow-lean-verified` explicitly. Any metadata
mismatch remains `stale_translator` and is not proven.

## Evidence-generation consumer gate

mumei proof certificates may carry per-atom `evidence_generation` metadata.
The only schema interpreted by this repository is exactly
`mumei.evidence-generation/v1`. The v1 object is closed: unknown schema values,
`null`, unknown nested fields, missing required dimensions, non-v1 enum values,
or an integer encoding that disagrees with the legacy `encoding` selector are
fail-closed input errors. Consumers must not strip or downgrade an extension to
make it look like v1. Error diagnostics use stable reason names and do not echo
untrusted schema values.

Certificate-consuming paths are classified as follows:

| Path | Classification | Legacy metadata absent | Present malformed/unsupported metadata |
| --- | --- | --- | --- |
| `ingest_cert.py`, bridge candidate collection, scan/build without certificate export | Candidate discovery / independent recheck, not evidence promotion | Usable as unknown-generation input | Rejected before translation |
| `bridge.py` or `export_cert.py` when writing `.lean-cert.json` | Semantic-sensitive evidence production | Fail-closed as unknown-generation evidence | Rejected before translation/export |
| proof bundles and escalation bundles | Same per-atom rule as single certificates | Same per-atom rule | Same per-atom rule |
| `verify_axiom_audit.py` | Independent assurance validation | Standard-axiom rows remain auditable; semantic-dependent scoped allowances fail closed | Rejected as invalid input |
| `lean_to_executable.py` certificate pairing | Transport/copying, not evidence promotion | May transport the artifact | Rejected rather than propagated |
| `assess_structural_lemma_trigger_applicability.py` certificate rows | Audit-only measurement, not evidence promotion | May measure unknown-generation artifacts | Rejected rather than silently ignored |

Unknown-generation evidence is never recorded or treated as default-mode
evidence. In particular, the `bv64` axiom-audit scoped allowance requires exact
v1 metadata whose `semantic_model.integer_encoding` is `bv64`; the legacy
`encoding` field alone is not generation evidence. A legacy certificate can
still be scanned, translated as a candidate, or byte-audited for non-scoped
axiom policy, but those operations do not promote it as semantic evidence.

mumei-lean does not implement a separate evidence-pin evaluator. When a
consumer uses `mumei verify-cert --evidence-pin`, the pin result is only a
recorded-metadata comparison: `matched` is not independently consumable
evidence. Consumability still depends on the separate certificate integrity,
source content, dependency freshness, verdict/coverage, toolchain, strict Lean
audit, and runtime-Z3 gates; `blocking_checks` names the gate families that
blocked consumption. If a future mumei-lean consumer compares metadata itself,
semantic dimensions must use exact equality or explicit wildcard while
additional-safety and assurance dimensions use minimum-strength comparison,
matching the core `mumei.evidence-pin/v1` semantics.

Measurement/report scripts under `scripts/` and `docs/analysis/` are audit-only
unless they are one of the acceptance paths above. They may cite certificate
fields as measurements, but they do not promote atoms or establish semantic
evidence identity. A future measurement or audit path that aggregates solver
outcomes as evidence for a promotion/acceptance decision is semantic-sensitive
and must use the strict gate rather than this audit-only legacy allowance.

Artifact-only readers such as contract-constant synchronization, structural
inventory scans, schema/digest validation, and translator replay acceptance do
not themselves upgrade a certificate to semantic evidence. They may use bytes,
hashes, recorded statuses as inventory measurements, or same-run artifact shape
for freshness/integrity checks, but their outputs are not evidence-generation
decisions. Translator replay evidence does
not yet propagate per-atom generation metadata; its certificate-promotion
surface is correspondingly not a consumer-grade semantic-generation decision
(see [`TRANSLATOR_ACCEPTANCE_SURFACE.md`](TRANSLATOR_ACCEPTANCE_SURFACE.md)).

## Unknown obligation bridge contract

The existing Lean promotion path is:

1. Scan mumei proof certificates for atoms whose `z3_result_class == "unknown"` or `z3_check_result == "unknown"`.
2. Translate each candidate to generated Lean with `translator_ir` metadata, `logic_fragment_tags`, and any `manual_lemma_reason` preserved.
3. Run `lake build` for the generated target unless the command is explicitly in `--no-build` dry-run mode.
4. Export `.lean-cert.json` with `lean_result_metadata` and the top-level atom fields `translator_version` and `bridge_lemma_hash`.
5. mumei accepts `lean_verified` only when those fields match its current constants; mismatches are `stale_translator` and must not be treated as proven.

Field handling is fixed:

| Field | Meaning |
| --- | --- |
| `z3_result_class` | Normalized solver class used for routing; only `unknown` is a Lean escalation candidate. |
| `escalation_reason` | Why Z3 could not close the obligation, such as timeout/resource limits, quantified reasoning, recursion, or a domain-specific fragment. |
| `logic_fragment_tags` | Ordered fragment tags used for bridge lemma selection, metrics, and mumei certificate parity. |
| `translator_ir` | Typed lowering contract emitted into generated Lean and copied into `.lean-cert.json` for mumei-side auditing. |
| `manual_lemma_reason` | Stable reason a generated theorem needs human lemma work; dry runs should emit `manual_lemma_required`, not `lean_verified`. |
| `stale_translator` | mumei-side rejection when `translator_version` or `bridge_lemma_hash` differs from the current mumei/mumei-lean contract. |
| `lean_dual_check` | Separate Lean proof and kernel-audit metadata for an opted-in, verified Z3-unsat atom; it does not alter proof status or trust. |

Current contract constants are `translator_version = mumei-lean-translator-ir-v2` and `bridge_lemma_hash = 849a80d4e0bbf5ffaa418b0bb2252d8adaee550d84f707ebacb251883de56136`.

## Z3-unsat dual-check route

Pass `--dual-check` to additionally collect only atoms with
`z3_check_result == "unsat"` and `status == "verified"`. Trusted atoms are
never selected. The producer writes the result to `lean_dual_check`, leaving
the original Z3 result, status, `lean_metadata`, `lean_result_metadata`,
atom-level translator identifiers, `escalation_reason`, and `all_verified`
unchanged. A theorem is counted in `dual_check_passed` only when its metadata
has `status == "lean_verified"`, current translator identifiers,
`axiom_audit == "passed"`, and a `kernel_axioms` list. Build failures,
manual-lemma requirements, stale contracts, and rejected or missing audits
remain visible as non-passing metadata. `dual_checked` and `dual_check_passed`
are reported at the top level, per module, and in each source detail. In this
mode, escalation metrics continue to describe only unknown/spurious
escalations; verified Z3-unsat dual-check candidates are excluded from
`escalation_attempts`, `lean_successes`, and all `by_*` buckets. The flag is
off by default; without it, the existing unknown-only behavior and output
remain unchanged.

This field records an independent proof, not a change in trust or proof status.
mumei Claim Book can use it for G5 only when `--allow-lean-verified` is
explicitly enabled.

## Scope

Covered entrypoints:

- `python scripts/bridge.py --cert <file.proof-cert.json>`
- `python scripts/bridge.py --bundle <std-proof-bundle.json>`
- `python scripts/bridge.py --escalation-bundle <file.escalation-bundle.json>`
- `python scripts/bridge.py --scan-unknown <mumei-repo>`

Runtime owners:

- `scripts/ingest_cert.py`: collect `unknown` atoms and emit generated Lean.
- `scripts/expr_translator.py`: lower Mumei contracts/body expressions to Lean.
- `lake build`: type-check generated proofs and tactics.
- `scripts/export_cert.py`: conservatively merge Lean results into Mumei
  certificates.
- `scripts/bridge.py`: orchestrate the full pipeline and write summaries.

## Acceptance Path

| Stage | Input | Output | Verifier gate | Stop condition |
| --- | --- | --- | --- | --- |
| B0 Input selection | `--cert`, `--bundle`, `--escalation-bundle`, or `--scan-unknown` | payload list | JSON parses; scan only returns certs with `z3_check_result == "unknown"` | no unknown atoms yields a zero-unknown summary |
| B1 Candidate collection | ProofCertificate / ProofBundle / escalation bundle | `IngestedAtom[]` | every candidate preserves atom name, module key, contract text, translator metadata, and escalation reason | partial translations remain candidates but are not emitted as proof atoms |
| B2 Lean source generation | proof-capable `IngestedAtom[]` | `generated/<Module>.lean` | module path is deterministic from module key and `--module-prefix` | generated files written or dry-run stops |
| B3 Lean build | generated Lean sources, `lakefile.lean`, pinned `lean-toolchain` | `generated/lake_build.log` | `lake build` exits 0 and produced no `sorry` or generated theorem errors | `--no-build`, deprecated `--ci-mode` fallback, lake missing, or build complete |
| B4 Failure attribution | build log, generated file paths | per-payload failed theorem names | unattributable or unrecognised build failures prove no atoms | attributed failures collected |
| B5 Certificate export | original cert(s), proved/failed atom names, metadata | `.lean-cert.json` | only atoms with current translator contract, no manual lemma reason, and no attributed failure become `lean_verified` | certificate written or `--no-export` |
| B6 Summary/reporting | candidate/module/metrics state | `--summary-json` payload | summary is JSON-serializable and includes harness contract metadata | summary written |

## Artifact Contracts

### Input certificate or bundle

- Must be valid JSON.
- Candidate atoms must have `z3_check_result == "unknown"`.
- Non-unknown atoms are forwarded unchanged.
- Translator contract fields (`translator_version`, `binder_mapping`,
  `bridge_lemma_hash`, `manual_lemma_reason`, `translator_ir`) are preserved
  when present.

### Generated Lean source

- Location: `--out-dir`, default `generated/`.
- One generated file per module key.
- Each proof-capable atom gets a theorem named `<atom>_correct`.
- For `std/math_abs`, the live theorem path is `generated/Generated/Std/Math/Abs.lean` with theorem `Generated.Std.Math.Abs.abs_saturating_correct`.
- Partial translations and manual lemma candidates remain visible in metadata
  but do not become false automatic proofs.

### Lake build log

- Location: `<out-dir>/lake_build.log`.
- `lake` missing is encoded as return code `127`.
- Any unattributable infrastructure or import-level failure is conservative:
  every lifted atom is treated as failed.
- `--ci-mode` is deprecated legacy observability mode. During the migration
  window it may preserve generated artifacts and skip certificate-shaped output
  after a build failure, but must set `ci_mode_fallback` in summaries. Strict
  consumers should omit it; see `BRIDGE_CI_MODE_MIGRATION.md`.

### Lean certificate-shaped output

- Location: `--lean-cert-out`.
- A written file is only certificate-shaped output. It becomes acceptance
  evidence only for atoms independently promoted to `lean_verified` by the
  per-atom verifier gates; unresolved output is diagnostic evidence.
- Schema: original mumei ProofCertificate/ProofBundle plus
  `lean_cert_schema_version`, `lean_version`, and `harness_contract`.
- Atom-level result:
  - success: `z3_check_result = "lean_verified"`, `status = "verified"`;
  - unresolved: original status retained with `lean_metadata.status` explaining
    `manual_lemma_required`, `partial_translation`, or `stale_translator`.
- Atom hashes and dependency/effect fields are forwarded verbatim.

### Summary JSON

- Location: `--summary-json`.
- Always written for scan mode, including zero-unknown scans.
- Contains `harness_contract`, module counts, transitional CI fallback status,
  the versioned orthogonal `execution` object (`schema_version = 1`), and
  metrics grouped by atom, logic fragment, and failure reason.
- `execution.certificate_output_state` reports only file output, while
  `execution.promotion_state` is a derived aggregate over per-atom evidence.
  Structured failure reports include machine-readable `failure_classes` for
  generated-proof versus Lake/toolchain/infrastructure failure.
- With `--dual-check`, includes separate top-level, per-module, and per-source
  `dual_checked` / `dual_check_passed` counts.

## Failure Taxonomy

| Class | Trigger | Harness behavior |
| --- | --- | --- |
| `proved` | Lean theorem builds and current translator metadata matches | mark atom `lean_verified` |
| `partial_translation` | translator cannot fully lower contract/body | keep unresolved and require follow-up translator/lemma work |
| `manual_lemma_required` | source atom carries manual lemma reason | keep unresolved; do not auto-trust generated proof text |
| `stale_translator` | `translator_version` or `bridge_lemma_hash` mismatch | keep unresolved; regenerate with current bridge |
| `lean_proof_unresolved` | theorem-level Lean failure, `sorry`, or unattributed proof failure | keep unresolved and attach diagnostics |
| `lake_missing` | `lake` absent from `PATH` | no atoms proven; caller may retry after toolchain setup |
| `known_witness_fallback` | generated path cannot be promoted but a committed witness such as `MumeiLean.StdMathAbs` validates | export explicit `known_witness_used = true` metadata; never mark the live path as passed |
| `ci_mode_fallback` | CI build failure under deprecated `--ci-mode` | preserve generated artifacts and skip certificate-shaped output during the migration window |
| `no_unknown_atoms` | scan found no candidates | write deterministic empty summary |

## Harness Metadata

`scripts/bridge.py` now attaches a versioned harness contract to summaries and
exported certificates:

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
  }
}
```

The outer policy intentionally remains `mumei-lean-bridge-harness/v1` because
the execution object is additive and no v1 field is renamed or removed.
Consumers detect the new producer through
`producer_capabilities.execution_object_schema_versions`; nested execution
state uses its own `schema_version` for future orthogonal evolution.

Atom-level `lean_metadata.harness` records the same policy at the candidate
stage, the artifact paths, the verifier gate, and the mapped failure taxonomy.

## Integration Expectations

- `mumei-agent` should call this bridge only for genuine Z3 `unknown`, timeout,
  or resource-limit obligations, not ordinary syntax/type errors.
- `mumei-demo` scenarios should treat `.lean-cert.json` and summary JSON paths
  as first-class artifacts when demonstrating L3 escalation.
- `mumei` resolver logic remains the authority for whether a returned
  certificate can be trusted; the bridge never bypasses content hashes or
  translator contract checks.
