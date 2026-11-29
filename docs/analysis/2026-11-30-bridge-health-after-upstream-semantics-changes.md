# Bridge health after the upstream verification-semantics changes

2026-11-30. Health check of the mumei ↔ mumei-lean bridge against the current mumei develop binary (`024f2691`), which carries the recent verification-semantics changes: recursion admission (#1543/#1547), quantified/fold contracts (#1553/#1561), the bounded smt tactic retry (#1562/#1565), the large-stack worker thread (#1557), and the execution log (#1563).

## Result: the bridge is healthy — no incompatibility found

Measured end to end on this machine with the pinned Lean toolchain (`leanprover/lean4:v4.15.0`):

- **lake build**: full build of the pinned toolchain checkout completes successfully.
- **offline suite**: 572 passed, 10 skipped (`MUMEI_LEAN_SKIP_LIVE=1`, `-m "not lake_available"`).
- **live generated-theorem e2e**: `test_body_semantics_bridge_e2e_exports_lean_verified` passes unskipped — `lean_verified` export with the live generated theorem, no known-witness fallback.
- **full live suite**: **628 passed, 0 failed** in 335 s.
- **fresh-certificate pipeline** (the decisive upstream-compat test): a proof certificate generated *by the current develop binary* for a trivially verifiable atom was bridged with `--dual-check`: ingestion accepted 1 candidate, the translator emitted `Generated/Abs.lean`, `lake build` passed, the dual check passed, and the exported `.lean-cert.json` carries `lean_dual_check.status == "lean_verified"` with `lean_theorem_name == "Generated.Abs.abs_saturating_correct"`.

## Compatibility notes on the current certificate shape

- The current certificate carries `translator_version: mumei-lean-translator-ir-v2` and `bridge_lemma_hash`, so the stale-translator gates accept it — translator IR versioning is aligned between the repos.
- Upstream's new additive atom fields (`binder_mapping`, `dependency_hashes`, `forall_constraints`, `logic_fragment_tag(s)`, `solver_process_metadata`, `symbol_provenance`, `spec_validation_result`) flow through the pipeline without disturbing ingestion; the logic-fragment tags surface in the dual-check diagnostics (`logic_fragments=linear_arithmetic`), which is the correct additive-evidence behavior.
- Atoms that verify cleanly in Z3 are not escalation candidates by design (0 ingested without `--dual-check`); the bridge's purpose is the unknown/spurious-escalation and dual-check lanes, and both lanes function.

## Conclusion

No remediation PR is needed. The upstream semantics wave did not break the certificate contract the bridge depends on; the evidence above is the replicable record (commands per `.agents/skills/testing-mumei-lean-live-generated`).
