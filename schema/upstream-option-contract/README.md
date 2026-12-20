# Mumei option contract pin

These JSON files are byte-for-byte copies from
[`mumei-lang/mumei@0a36806baf91e2cbf6445ea2c50a7f8c0457990e`](https://github.com/mumei-lang/mumei/tree/0a36806baf91e2cbf6445ea2c50a7f8c0457990e):
the three schemas from `schema/` and the two vocabulary instances from `conformance/`.
The upstream repository owns their meanings and compatibility rules. Vendoring keeps
generation, validation and offline CI independent of network availability and sibling
checkouts. A pin update must update the file digests in
`scripts/validate_option_mapping.py` and review the vocabulary/schema changes.

Upstream v1 hard-codes `producer_repo: mumei-lang/mumei` in the otherwise repo-local
mapping schema. The Lean validator adapts just that constant in memory; all other
schema constraints and vocabulary IDs remain upstream-owned. The vendored schema
itself is unchanged. Consumers of a Lean mapping must use the same producer adaptation.

When changing a surface, update `scripts/option_surface_annotations.py` against its
real entry point. Preserve an option's argparse destination when changing aliases.
Canonical IDs are not spellings: if an identity must be removed, retain a tombstone
in the generator's `WITHDRAWN_IDS` and never reuse it for a different option. Review
and bump the supported mapping revision when the public contract changes.

```sh
python scripts/generate_option_surface_mapping.py
python scripts/validate_option_mapping.py
python scripts/generate_option_surface_mapping.py --check
```

The inventory describes static effects and conditional applicability. It does not
declare that a feature executed, that a value was applied, that a producer's evidence
passed independent consumer policy, or what users should adopt. In particular, legacy
certificates without `evidence_generation` remain unknown-generation evidence. See
the separate [development guide](../../docs/DEVELOPMENT.md) for usage guidance.
