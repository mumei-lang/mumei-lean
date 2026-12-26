# mumei-lean

External Lean 4 backend for [mumei](https://github.com/mumei-lang/mumei); it translates selected Z3 obligations and exports certificates for Mumei acceptance.

## Why use it

- Escalate selected obligations that Z3 leaves `unknown`.
- Fail closed on stale metadata or axiom-audit failure; Mumei consumers decide certificate acceptance.

## Ecosystem

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 240}}}%%
flowchart TB
  dev["<b>Developer or AI coding agent</b><br/>[Person]"]
  subgraph eco["Mumei ecosystem [Software System]"]
    agent["<b>mumei-agent</b><br/>[Container: Python CLI, MCP]<br/>Proposes: audit, extract-spec, migrate, heal"]
    core["<b>mumei</b><br/>[Container: Rust CLI, Z3]<br/>Decides .mm contracts"]
    lean["<b>mumei-lean</b><br/>[Container: Python, Lean 4]<br/>Decides selected Z3 unknowns"]
    demo["<b>mumei-demo</b><br/>[Container: scenarios, benchmarks]<br/>Measures; never strengthens evidence"]
  end
  llm["<b>LLM provider</b><br/>[External System, optional]"]
  ci["<b>Consumer or CI</b><br/>[External System]<br/>verify-cert, claims"]
  dev -- "existing code or spec" --> agent
  dev -- ".mm contracts" --> core
  agent -- "candidate .mm" --> core
  agent -. "generation, repair" .-> llm
  core -- "unknown obligations" --> lean
  lean -- "lean_verified" --> core
  core -- "counterexample → heal" --> agent
  core -- "proof certificate" --> ci
  demo -. "measures" .-> core
  classDef person fill:#08427b,stroke:#073b6f,color:#fff
  classDef container fill:#438dd5,stroke:#3c7fc0,color:#fff
  classDef ext fill:#999999,stroke:#8a8a8a,color:#fff
  class dev person
  class agent,core,lean,demo container
  class llm,ci ext
  style eco fill:none,stroke:#444,stroke-dasharray:5 5
```

Zoom in or out: [C4 context, container and component views](https://github.com/mumei-lang/mumei/blob/develop/docs/ARCHITECTURE.md#c4-views).

Across the ecosystem, LLMs, agents, and adapters propose; Mumei Core + Z3, the Lean kernel, and explicit acceptance rules decide; the demo measures results and never strengthens evidence. See the canonical [Verification-Native boundary](https://github.com/mumei-lang/mumei/blob/develop/docs/VERIFICATION_NATIVE.md).

| Repository | Role | Authority | Start here when |
| --- | --- | --- | --- |
| [`mumei`](https://github.com/mumei-lang/mumei) | Language, Z3 verifier, compiler, proof certificates and evidence checks | Decides: Core + Z3 and explicit acceptance rules | you write or verify `.mm` contracts |
| [`mumei-agent`](https://github.com/mumei-lang/mumei-agent) | Audit, specification extraction, generation, repair and verifier orchestration (CLI and MCP) | Proposes: candidates and observations only | you start from existing code or a natural-language spec |
| **[`mumei-lean`](https://github.com/mumei-lang/mumei-lean)** | Lean 4 backend for obligations Z3 leaves `unknown` | Decides selected obligations: Lean kernel, then Mumei acceptance | Z3 returns `unknown`, or you want a dual check |
| [`mumei-demo`](https://github.com/mumei-lang/mumei-demo) | Reproducible scenarios, benchmark lanes and negative controls | Measures: never strengthens evidence | you want evidence of what works and what does not |

## Trust boundary

- Only selected Z3 `unknown` atoms enter Lean; `sat`, `unsat`, and parser failures are not promoted. `lean_verified` requires a successful generated build, current translator metadata, and a passing kernel axiom audit; mismatches are `stale_translator`. Mumei consumers re-check certificates.
- The audited translator profile records supported cases, semantic gaps, and unsupported cases; it does not establish translation correctness. `kernel_statement` is optional metadata, and dual checks do not change the Z3 result or proof status.

## Install

Install Elan, then install the pinned Lean toolchain, build the library, and run the bridge on a mumei proof certificate:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan toolchain install "$(cat lean-toolchain)"
mkdir -p generated/Generated && lake build
python scripts/bridge.py --cert /path/to/module.proof-cert.json --lean-cert-out out/module.lean-cert.json
```

## Try it

From the repository root with Elan/Lake and pytest installed; no Mumei binary, `MUMEI_BIN`, sibling checkout, or `PYTHONPATH` is needed:

```bash
PATH="$HOME/.elan/bin:$PATH" python -m pytest tests/test_bridge.py::test_body_semantics_bridge_e2e_exports_lean_verified -q
```

```text
1 passed in 211.41s (0:03:31)
```

Runs a mumei proof certificate for `abs_saturating` through generated Lean and checks it exports `lean_verified` without a known witness (~4 min).

## Capabilities

| Area | Details |
| --- | --- |
| Bridge & certificates | `scripts/bridge.py` translates selected Z3 `unknown` obligations to Lean statements and `.lean-cert.json`; promotion requires a successful build, current `translator_version` / `bridge_lemma_hash`, and a passing kernel axiom audit. |
| Additional checks | `--dual-check` records eligible verified Z3-unsat checks in `lean_dual_check` without changing status; `--external-proofs` still pass through regular build and export gates. |
| Translation | Profile-boundary audit classifies supported, semantic-gap, and unsupported inputs but does not establish translator correctness or promote results; chained comparisons preserve source meaning. |
| Metadata & tests | Optional default-`int` `kernel_statement` records the generated definition and theorem header without promotion. Twenty live generated theorem paths are covered; see the [Lean harness contract](docs/LEAN_HARNESS_CONTRACT.md). |

## Documentation

- **Start/use:** [Development guide](docs/DEVELOPMENT.md), [Integration guide](docs/INTEGRATION.md), [documentation hub](docs/README.md), [bridge pipeline](docs/BRIDGE_PIPELINE.md), [Lean executable](docs/LEAN_EXECUTABLE.md).
- **Reference/trust:** [CLI reference](docs/CLI_REFERENCE.md), [translator specification](docs/LEAN_TRANSLATOR_SPEC.md), [harness contract](docs/LEAN_HARNESS_CONTRACT.md), [Architecture](docs/ARCHITECTURE.md), [translator acceptance surface](docs/TRANSLATOR_ACCEPTANCE_SURFACE.md), [canonical ecosystem boundary](https://github.com/mumei-lang/mumei/blob/develop/docs/VERIFICATION_NATIVE.md).
- **Project:** [Roadmap](docs/ROADMAP.md), [changelog](docs/CHANGELOG.md).

## License

Apache-2.0; see [`LICENSE`](LICENSE).
