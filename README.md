# mumei-lean

External **Lean 4** proof backend for the [mumei](https://github.com/mumei-lang/mumei) formal verification language. It picks up contracts that Z3 classifies as `unknown`, proves them in Lean 4/mathlib4, and emits mumei-compatible `.lean-cert.json` certificates for the existing Proof Certificate Chain.

For P9-G NLAE integration, mumei-lean is the Fidelity Checker: it confirms that reconstructed `.mm` obligations can become `lean_verified` certificates, including live generated theorem paths.

## Distributed proof bundle verification

mumei release bundles expose per-module certificates and a bundle-level
`lean_provenance` index. Consumers use `artifact_paths` to locate each
certificate and source, confirm `z3_check_result: "lean_verified"` together
with the current `translator_version`, `bridge_lemma_hash`, and
`manual_lemma_reason`, and re-run:

```bash
mumei verify-cert <certificate> <source> --strict
```

Use `--allow-lean-verified` explicitly on mumei acceptance paths that permit
Lean results. A translator or bridge-lemma mismatch is `stale_translator`, not
a successful proof.

## Unknown obligation bridge contract

The promoted path is: select Z3 `unknown` atoms, translate them with typed metadata, build generated Lean, export a certificate with `translator_version` and `bridge_lemma_hash`, and let mumei accept only matching `lean_verified` results. Twenty live generated theorem paths are covered: `abs_saturating`, `bounded_mul_with_overflow_check`, `constant_time_eq_flag`, `ff_zero_eq_zero`, `verified_insertion_sort_ascending`, `poly_bound_monotone`, `exists_pivot_partition`, `sum_nonneg_inductive`, `rtgs_transfer_conservation`, `ff_mul_commutative`, `ff_mul_associative`, `ff_mul_add_distributive`, `predicate_guard_collapse`, `ff_pow_square_expands`, `cei_compliant_withdraw` / `guarded_state_update`, `move_once` / `read_before_move`, `clamp_to_range`, `take_point`, `join_all_last_result`, and `race_two_replicas`. See [`docs/LEAN_HARNESS_CONTRACT.md`](docs/LEAN_HARNESS_CONTRACT.md) for per-path details.

Bridge summary JSON carries a versioned `execution` object that separates input validity, operational completion, Lake build state, certificate-shaped file output, and proof promotion. A written unresolved certificate is diagnostic only. `--ci-mode` is deprecated legacy observability mode; strict consumers omit it and follow [`docs/BRIDGE_CI_MODE_MIGRATION.md`](docs/BRIDGE_CI_MODE_MIGRATION.md).

## Bridge acceptance invariant

An atom is `lean_verified` only when it came from Z3 `unknown`, generated Lean builds without unresolved manual lemmas, current translator metadata matches, and the kernel axiom audit passes (allowing only `propext`, `Classical.choice`, and `Quot.sound`). Audit failures block promotion; see [`docs/LEAN_HARNESS_CONTRACT.md`](docs/LEAN_HARNESS_CONTRACT.md) for fail-closed behavior and result locations. Audits run one Lean module at a time. After an aggregate build fails, each module is rebuilt before its audit; a module that does not build in this run is marked as an error and is never audited from a previous run's artifacts. Module build and audit logs are written under `<out-dir>/axiom_audit_logs/`, with dots replaced by underscores in module names.

## Architecture in one picture

In the four-repository Mumei ecosystem, this repository is the independent Lean 4
escalation backend: it translates solver-hard obligations, checks generated proofs
with the Lean kernel, and emits certificates for Mumei to re-check. It does not own
the source language semantics, audit policy, source/native correspondence, or
blanket proof acceptance. The cross-repository ownership boundary is defined in
[mumei's verification-native architecture](https://github.com/mumei-lang/mumei/blob/develop/docs/VERIFICATION_NATIVE.md).

For an independent, limited record-access model (not a new certificate or
bridge route), see [Single-record authorization model](docs/AUTHORIZATION_MODEL.md).
It binds principal, target, operation and current state, with a fail-closed
model build and kernel axiom audit. It does not establish host-runtime or
deployment safety.

```mermaid
graph TD
    M["mumei verify --proof-cert"] -->|".proof-cert.json"| ML["mumei-lean"]
    M2["mumei build --emit verified-json"] -->|".verified.json"| ML
    ML -->|"Lean 4 theorem + TranslatorIRMetadata"| LP["Lean Proof Check"]
    LP -->|"kernel-audited .lean-cert.json"| MR["mumei resolver (verify_import_certificate)"]
    MR -->|"mark_verified()"| MV["mumei verification pipeline"]
    AG["mumei-agent (proliferate / forge)"] -->|"Z3 unknown atoms"| ML
    ML -->|"lean_verified export"| DEMO["mumei-demo Evaluation Loop"]
```

See [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`docs/BRIDGE_PIPELINE.md`](docs/BRIDGE_PIPELINE.md), and [`docs/INTEGRATION.md`](docs/INTEGRATION.md).

## Quick start

Install the pinned Lean toolchain:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan toolchain install $(cat lean-toolchain)
```

Run the bridge against a certificate:

```bash
python scripts/bridge.py --cert /path/to/.proof-cert.json --lean-cert-out out/.lean-cert.json
```

Run tests/builds:

```bash
python -m pytest -v
lake build
```

The complete build, test, CI smoke, and fallback guide is [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md).
The [CLI reference](docs/CLI_REFERENCE.md) lists bridge-script options and repository environment variables.
The generated [option surface mapping](docs/OPTION_SURFACE_MAPPING.md) relates those surfaces
and the bridge CI job to the shared Mumei taxonomy; it is not a runtime or acceptance report.

## Repository layout

Top-level modules are `MumeiLean/` (Lean library), `scripts/` (translator and bridge), `tests/` (Python bridge tests), `generated/` (generated theorem sources), and `docs/`. Full layout: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

## Design constraints

Preserve the typed translator contract, keep mumei unchanged, use Python as the production bridge, retain the intentionally small supported expression surface, and target Z3-`unknown` rather than replace Z3. Details are in [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

AI-generated Lean proofs (mumei-agent Task 2-D, `--enable-lean-ai-proof`) already run against this repo: mumei-agent re-runs `scripts/ingest_cert.py` for the trusted theorem statement, lets an LLM write only the tactic script, and promotes to `lean_verified` solely after its own `lake build` in this checkout. The mumei-lean-side acceptance surface for such proofs (B-1 / B-2 / B-3 in [`docs/ROADMAP.md`](docs/ROADMAP.md)) is implemented: `scripts/bridge.py --external-proofs proofs.json` injects a supplied tactic script / witness lemma as the proof body, promotes only through the regular `export_cert.py` gates, writes `ai_proof_used` provenance, and emits per-atom structured `lake build` failures (`lake_build_failures.json`).

## Documentation

| Document | Contents |
|---|---|
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Architecture, repository layout, supported surface, and design constraints |
| [Cross-Repo Adoption Guide](https://github.com/mumei-lang/mumei/blob/develop/docs/ADOPTION_GUIDE.md) | Minimal safe defaults, CI maturity, and option-risk boundaries across mumei/mumei-agent/mumei-lean |
| [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) | Build, test, CI smoke, and Lean fallback development guide |
| [`docs/LEAN_HARNESS_CONTRACT.md`](docs/LEAN_HARNESS_CONTRACT.md) | Bridge acceptance invariant and live theorem paths |
| [`docs/LEAN_TRANSLATOR_SPEC.md`](docs/LEAN_TRANSLATOR_SPEC.md) | Translator IR, lowering rules, and contract constants |
| [`docs/TRANSLATOR_ACCEPTANCE_SURFACE.md`](docs/TRANSLATOR_ACCEPTANCE_SURFACE.md) | Replayable evidence schema, acceptance dimensions, bounded-integer semantic-anchor pilot, and integer-bounds bridge inventory boundary |
| [`docs/BRIDGE_PIPELINE.md`](docs/BRIDGE_PIPELINE.md) | Body-semantics bridge pipeline |
| [`docs/INTEGRATION.md`](docs/INTEGRATION.md) | mumei-side certificate integration |
| [`docs/BRIDGE_HARNESS_SPEC.md`](docs/BRIDGE_HARNESS_SPEC.md) | Escalation and harness contract |
| [`docs/BRIDGE_CI_MODE_MIGRATION.md`](docs/BRIDGE_CI_MODE_MIGRATION.md) | `--ci-mode` deprecation and strict execution migration policy |
| [`docs/MATHLIB4_INTEGRATION.md`](docs/MATHLIB4_INTEGRATION.md) | Mathlib integration |
| [`docs/LEAN_EXECUTABLE.md`](docs/LEAN_EXECUTABLE.md) | Lean executable usage |

## License

Apache-2.0; see [`LICENSE`](./LICENSE).
