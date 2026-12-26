# mumei-lean documentation

This hub organizes the top-level guides, references, and design records for the mumei-lean bridge.

## Getting started

- [`DEVELOPMENT.md`](DEVELOPMENT.md) — Build, test, CI smoke, and Lean fallback development guide.
- [`INTEGRATION.md`](INTEGRATION.md) — How to wire mumei-lean into an existing mumei project without modifying the compiler.
- [`README.md`](README.md) — This hub organizes the top-level guides, references, and design records for the mumei-lean bridge.

## Bridge and tool usage

- [`BRIDGE_CI_MODE_MIGRATION.md`](BRIDGE_CI_MODE_MIGRATION.md) — Migration guidance for the deprecated `--ci-mode` legacy observability alias.
- [`BRIDGE_PIPELINE.md`](BRIDGE_PIPELINE.md) — Bridge pipeline architecture and its role in translating unknown obligations.
- [`LEAN_EXECUTABLE.md`](LEAN_EXECUTABLE.md) — Using Lean 4 as an executable implementation language for Mumei.

## Reference and inventories

- [`CLI_REFERENCE.md`](CLI_REFERENCE.md) — Generated bridge-script options and repository environment variables.
- [`OPTION_SURFACE_MAPPING.md`](OPTION_SURFACE_MAPPING.md) — Static mapping of the option surface to the shared Mumei taxonomy.

## Language and translator semantics

- [`LEAN_TRANSLATOR_SPEC.md`](LEAN_TRANSLATOR_SPEC.md) — Formal Mumei-to-Lean lowering contract and generated theorem surface.

## Evidence, trust, and acceptance

- [`AUTHORIZATION_MODEL.md`](AUTHORIZATION_MODEL.md) — Limited record-access model with explicit authority and fail-closed checks.
- [`BRIDGE_HARNESS_SPEC.md`](BRIDGE_HARNESS_SPEC.md) — Harness contract for the deterministic Python and Lean escalation bridge.
- [`CONSUMER_AXIOM_AUDIT_PROCEDURE.md`](CONSUMER_AXIOM_AUDIT_PROCEDURE.md) — Consumer procedure for checking Lean escalation evidence and Z3-unsat dual checks.
- [`LEAN_HARNESS_CONTRACT.md`](LEAN_HARNESS_CONTRACT.md) — Contract for Lean verification of obligations that Z3 returns as `unknown`.
- [`TRANSLATOR_ACCEPTANCE_SURFACE.md`](TRANSLATOR_ACCEPTANCE_SURFACE.md) — Replay evidence and bounded acceptance dimensions for translator input and output.

## Native artifacts and correspondence

- [`OBLIGATION_ID_POC.md`](OBLIGATION_ID_POC.md) — Reader for the opt-in `obligation_id_poc` object in canonical contract JSON.

## Design notes and studies

- [`ARCHITECTURE.md`](ARCHITECTURE.md) — End-to-end bridge architecture, consumed contracts, supported surface, and design constraints.
- [`MATHLIB4_INTEGRATION.md`](MATHLIB4_INTEGRATION.md) — Design for using Lean and mathlib4 as the escalation backend for solver-unknown obligations.

## Project

- [`CHANGELOG.md`](CHANGELOG.md) — Release and unreleased changes to mumei-lean.
- [`ROADMAP.md`](ROADMAP.md) — Verification-Native roadmap for the independent proof backend.

[`docs/analysis/`](analysis/) and [`docs/evidence/`](evidence/) contain dated analysis and evidence records.
