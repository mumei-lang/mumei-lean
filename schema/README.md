`proof-cert.schema.json` is a synced copy of the proof-certificate schema from `/home/ubuntu/repos/mumei`.

Treat `mumei` as the source of truth for that contract. Refresh this copy when
the schema changes upstream.

`translator-replay-evidence.schema.json`, `translator-acceptance-report.schema.json`,
and `bridge-inventory.schema.json` are local mumei-lean evidence contracts. They
are intentionally strict v1 schemas and carry explicit production-correctness
boundaries; see `docs/TRANSLATOR_ACCEPTANCE_SURFACE.md`.
