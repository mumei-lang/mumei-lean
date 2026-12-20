`proof-cert.schema.json` is a synced copy of the proof-certificate schema from `/home/ubuntu/repos/mumei`.

Treat `mumei` as the source of truth for that contract. Refresh this copy when
the schema changes upstream. The additive `evidence_generation` definition is
the same closed `mumei.evidence-generation/v1` object used by the consumer
gate; absence remains unknown-generation evidence rather than a default mode.

`external-check-claim.schema.json` is also synced from mumei, where the
Claim Book consumes the v1 claim. It describes a reported outcome and its
freshness key, not an acceptance or certificate surface.

`translator-replay-evidence.schema.json`, `translator-acceptance-report.schema.json`,
`bridge-inventory.schema.json`, and `bridge-execution.schema.json` are local
mumei-lean evidence contracts. They are intentionally strict v1 schemas and
carry explicit production-correctness boundaries. Optional canonical-contract /
semantic-anchor fields cover only the bounded-integer structural correspondence
pilot; they do not widen those boundaries. See
`docs/TRANSLATOR_ACCEPTANCE_SURFACE.md`.

`bridge-execution.schema.json` validates only the orthogonal summary execution
object. `certificate_output_state` is file-output state, while `promotion_state`
is a derived aggregate over per-atom evidence; neither is standalone acceptance
evidence.
