# Bridge pipeline architecture

See [`BRIDGE_HARNESS_SPEC.md`](BRIDGE_HARNESS_SPEC.md) for the end-to-end
harness flow and [`LEAN_HARNESS_CONTRACT.md`](LEAN_HARNESS_CONTRACT.md) for
the artifact contract covering `.proof-cert.json`, generated Lean, `lake build`,
`.lean-cert.json`, and summary JSON.

```mermaid
flowchart TD
    M["mumei .proof-cert.json"] --> I["scripts/ingest_cert.py"]
    I --> C["collect unknown AtomCertificate entries"]
    C --> T["translate requires / ensures"]
    C --> B{"body_expr present?"}
    B -->|simple arithmetic / if / match| D["emit def <atom>Result"]
    B -->|complex or absent| F["contract-only fallback"]
    D --> G["emit theorem with h_body, rw, unfold"]
    F --> H["emit theorem requires -> ensures"]
    G --> L["lake build"]
    H --> L
    L --> E["scripts/export_cert.py"]
    E --> O[".lean-cert.json with lean_verified atoms"]
```

Simple `body_expr` terms let generated theorems prove postconditions
from body semantics before tactic automation runs. Unsupported body
forms remain safe: the bridge keeps the previous contract-only theorem
shape and any unresolved proof still surfaces as a `sorry` warning.

## Cost report: phases and units

Keep the counts for each phase separate. They describe different things and
cannot be converted into one another or added together.

| Phase | Count | What it measures |
| --- | --- | --- |
| Mumei postcondition verification | SMT assertions (`smt_assertion`) | Active assertions in the first query for each postcondition conjunct, including the negated conjunct. This is the size of the query, not the work the solver did to find a proof. |
| Lean translation | Generated goals | One goal per theorem declaration emitted for checking. This does not count subgoals created during proof search. |
| Lean checking | Check invocations | One invocation each time the bridge starts a checker for the generated proof, including a retry if it starts one. A single invocation can check several goals. |

The bridge already writes `total_generated` to its
[`--summary-json`](CLI_REFERENCE.md) output. It counts the atoms passed to
the renderer, so it is a low-cost translation-side proxy for a fixed input
and configuration, not an exact goal count: the renderer can omit an atom
instead of emitting a theorem. It does not count checks. This note adds no
new counters or output fields.

Leave an unmeasured count unset (or report `null` with a reason); reserve
zero for a measured absence. Report wall-time timeout status separately
from counts. A timeout does not erase an observed count, and a check that
did not run does not establish that it finished without a timeout.

For now, compare repeat runs with the same input, toolchain, and settings.
Revisit counting every phase when each phase has a clear counting boundary
and stable obligation identifiers for matching observations across runs.
Revisit reproducibility across machines or parallelism settings when those
comparisons are needed and the same fixtures can be run with pinned
toolchains, documented settings, and explicit cache and retry conditions.
