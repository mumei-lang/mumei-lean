# mumei-lean

External Lean 4 proof backend for [mumei](https://github.com/mumei-lang/mumei). It translates selected solver obligations into Lean theorem checks and exports certificates for mumei to validate.

## Why use it

- Escalate selected obligations that Z3 leaves `unknown`.
- Fail closed when translator metadata is stale or the kernel axiom audit fails.
- Keep final certificate acceptance with Mumei consumers.

## Ecosystem

![Mumei ecosystem: mumei-agent proposes, mumei and mumei-lean decide, mumei-demo measures](docs/assets/ecosystem.svg)

Across the ecosystem, LLMs, agents, and adapters propose; Mumei Core + Z3, the Lean kernel, and explicit acceptance rules decide; the demo measures results and never strengthens evidence. See the canonical [Verification-Native boundary](https://github.com/mumei-lang/mumei/blob/develop/docs/VERIFICATION_NATIVE.md).

| Repository | Role | Authority | Start here when |
| --- | --- | --- | --- |
| [`mumei`](https://github.com/mumei-lang/mumei) | Language, Z3 verifier, compiler, proof certificates and evidence checks | Decides: Core + Z3 and explicit acceptance rules | you write or verify `.mm` contracts |
| [`mumei-agent`](https://github.com/mumei-lang/mumei-agent) | Audit, specification extraction, generation, repair and verifier orchestration (CLI and MCP) | Proposes: candidates and observations only | you start from existing code or a natural-language spec |
| **[`mumei-lean`](https://github.com/mumei-lang/mumei-lean)** | Lean 4 backend for obligations Z3 leaves `unknown` | Decides selected obligations: Lean kernel, then Mumei acceptance | Z3 returns `unknown`, or you want a dual check |
| [`mumei-demo`](https://github.com/mumei-lang/mumei-demo) | Reproducible scenarios, benchmark lanes and negative controls | Measures: never strengthens evidence | you want evidence of what works and what does not |

## Trust boundary

Only selected Z3 `unknown` atoms enter the Lean fallback path; `sat`, `unsat`, and parser failures are not promoted through that path. A result becomes `lean_verified` only after the generated Lean builds, translator metadata is current, and the kernel axiom audit passes; a mismatch is reported as `stale_translator`. Mumei consumers re-check certificates under their own acceptance rules.

The bridge does not establish that every source-language construct is translated correctly. The audited translator profile records supported cases, semantic gaps, and unsupported cases. `kernel_statement` is optional metadata, not proof acceptance; a dual check is recorded separately and does not change the original Z3 result or proof status.

## Try it

The live generated-theorem test checks that `abs_saturating` reaches `lean_verified`:

```bash
PATH="$HOME/.elan/bin:$PATH" python -m pytest tests/test_bridge.py::test_body_semantics_bridge_e2e_exports_lean_verified -q
```

```text
1 passed in 211.41s (0:03:31)
```

The test also asserts `known_witness_used` is `false`.

## Install

Install Elan, then install the pinned Lean toolchain, build the library, and run the bridge on a mumei proof certificate:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan toolchain install "$(cat lean-toolchain)"
mkdir -p generated/Generated && lake build
python scripts/bridge.py --cert /path/to/module.proof-cert.json --lean-cert-out out/module.lean-cert.json
```

## Capabilities

| Area | Details |
| --- | --- |
| Bridge & certificates | `scripts/bridge.py` translates selected Z3 `unknown` obligations to Lean statements and `.lean-cert.json`; promotion requires a successful build, current `translator_version` / `bridge_lemma_hash`, and a passing kernel axiom audit. |
| Additional checks | `--dual-check` records eligible verified Z3-unsat checks in `lean_dual_check` without changing status; `--external-proofs` still pass through regular build and export gates. |
| Translation | Profile-boundary audit classifies supported, semantic-gap, and unsupported inputs but does not establish translator correctness or promote results; chained comparisons preserve source meaning. |
| Metadata & tests | Optional default-`int` `kernel_statement` records the generated definition and theorem header without promotion. Twenty live generated theorem paths are covered; see the [Lean harness contract](docs/LEAN_HARNESS_CONTRACT.md). |

## Documentation

- **Start:** [Development guide](docs/DEVELOPMENT.md), [Integration guide](docs/INTEGRATION.md), and the complete [documentation hub](docs/README.md).
- **Use:** [Bridge pipeline](docs/BRIDGE_PIPELINE.md), [Lean executable](docs/LEAN_EXECUTABLE.md).
- **Reference:** [CLI reference](docs/CLI_REFERENCE.md), [translator specification](docs/LEAN_TRANSLATOR_SPEC.md), [harness contract](docs/LEAN_HARNESS_CONTRACT.md).
- **Trust and design:** [Architecture](docs/ARCHITECTURE.md), [translator acceptance surface](docs/TRANSLATOR_ACCEPTANCE_SURFACE.md), and the [canonical ecosystem boundary](https://github.com/mumei-lang/mumei/blob/develop/docs/VERIFICATION_NATIVE.md).
- **Project:** [Roadmap](docs/ROADMAP.md), [changelog](docs/CHANGELOG.md).

## License

Apache-2.0; see [`LICENSE`](LICENSE).
