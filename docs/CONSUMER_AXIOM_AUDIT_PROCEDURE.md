# Consumer Lean axiom audit (v0.7.4 readiness)

Use this procedure to verify the axiom policy for Lean escalation evidence
and Z3-unsat dual checks. It does not change any certificate or acceptance
verdict. In particular, a passing audit alone does not establish source-to-Lean
translation correctness, theorem equivalence to the source obligation, or
artifact authenticity.

## Verify the evidence

1. Obtain the emitted `.lean-cert.json`, its accompanying `axiom_audit.json`,
   and the producer's pinned `lean-toolchain`. Keep the original bytes and
   compare their SHA-256 values with independently trusted pins; matching JSON
   fields alone are not a provenance check. Retain the source obligation and
   exact generated Lean sources if you will re-audit in Lean.
2. From the verifier checkout, run the byte-only check (no Lean execution):

   ```sh
   python scripts/verify_axiom_audit.py \
     --cert evidence/module.lean-cert.json \
     --raw-audit evidence/axiom_audit.json \
     --toolchain-file evidence/lean-toolchain
   ```

   Both comparison inputs are optional, but omit one only if it is
   unavailable and report that the corresponding comparison was not made.
   Older exports can be checked when they contain the audit fields; the
   legacy `lean_version` can stand in for `lean_toolchain` only if it
   contains the exact pin. An absent or unknown pin cannot pass a requested
   toolchain comparison. A bridge run without a verified pin records
   `lean_toolchain: null`; its display-only `lean_version` cannot substitute.
3. Exit 0 means every applicable row passes this check; exit 1 means a policy,
   evidence, or input failure. Read `overall_status`, the input digests,
   and per-atom `reasons`. A certificate with only `not_applicable` rows
   has no Lean audit evidence. An audited row is checked even when it was
   not promoted; an unaudited Lean attempt does not count as a proof. A
   dual check stays separate, with the original Z3 `unsat` verdict.
4. The policy allows `propext`, `Classical.choice`, and `Quot.sound`
   everywhere. `Lean.ofReduceBool` may be added only as the sole extra axiom
   and only when exact-v1 `evidence_generation.semantic_model.integer_encoding`
   is `bv64`. The legacy atom-level `encoding` selector alone is not
   generation evidence: a legacy metadata-less certificate remains auditable
   for standard-axiom rows, but its scoped bv64 allowance fails closed rather
   than treating unknown-generation evidence as a default mode. Unsupported or
   malformed present `evidence_generation` metadata makes the certificate
   invalid input. The valid scoped row has raw `rejected`, effective `passed`,
   and `scoped_allowance_applied: true`. Producer claims and optional raw entries
   must agree with the independent result. A raw file may contain rows for
   other certificates from the same run; only theorems cited by the supplied
   certificate are compared. Each cited theorem must resolve to exactly one
   atom within the certificate; duplicate claims fail.

## Optional live replay

Use a trusted, isolated Lake project. Verify the source/proof-identity join,
the generated Lean sources and dependency pins before building. Do not build
or import untrusted producer code as part of byte validation. Build the
referenced modules with the pinned toolchain, then rerun the command above
with `--run-lean --repo-dir /path/to/built/project` and Elan on `PATH`.
The verifier checks that project's `lean-toolchain`, uses that exact pin
via Elan, imports the audited module, and queries the named declaration
with `#print axioms`. It checks
the observed axiom set, not the theorem statement. It does not build the
project or follow producer-supplied filesystem paths.

## Fixture handoff

`tests/fixtures/consumer_axiom_audit/` contains a synthetic byte-only golden
certificate and raw audit pair, plus a Lean fixture for live replay tests.
The synthetic JSON pair is a policy control, not an attestation of the
Lean fixture or a naturally occurring Z3 unknown. Its `bv_identity` atom
carries explicit exact-v1 generation metadata so the scoped allowance can be
tested; `z3_only` deliberately remains metadata-less unknown-generation
legacy evidence and must not be reinterpreted as default-mode evidence. The
live test compares against the axioms actually reported for the compiled fixture.

| Fixture | SHA-256 |
|---|---|
| `synthetic-scoped.lean-cert.json` | `28b79fe20bd86f2bd116abf0ce280dd55b0794da1c63cc10d546934f2d91f682` |
| `synthetic-scoped.axiom_audit.json` | `1b16bc0a19c33d67d6192011cec30dff912102e15de9f75eaabfc346d6896003` |
| `ConsumerAuditFixture.lean` | `58305efade54f5e5d944d6f19810015f7371eed9166489a7fed4c214905803f3` |

For `mumei-audit-consumer-pilot`, send this procedure and fixture paths to
owner 54 for independent byte validation; this repository does not edit the
consumer-pilot. Rust `mumei-core` / `mumei verify-cert` currently uses the
standard-only allowlist; aligning its acceptance policy is a separate
`mumei` follow-up, not an effect of this tool.
