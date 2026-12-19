# `--ci-mode` migration note

`--ci-mode` is a deprecated legacy observability alias. During the migration window it keeps its historical meaning: after a `lake build` failure the bridge preserves generated artifacts, skips certificate-shaped output, records `ci_mode_fallback = true`, and returns exit status 0.

Strict verification consumers should omit `--ci-mode`. Without it, the bridge exit status reports the requested build execution result: toolchain/build failure is nonzero. Proof-promotion completeness is reported separately in the versioned `execution` object rather than flattened into process status; strict consumers must validate that object and per-atom evidence. Generated files, logs, failure reports, replay evidence, and certificate-shaped artifacts may still be written before a nonzero exit; artifact preservation is independent of exit status.

## Migration policy

1. **Migration window:** `--ci-mode` remains accepted and emits a deprecation warning. `ci_mode_fallback` remains in summary JSON only as a derived transitional compatibility field.
2. **Consumer action:** workflows that need strict evidence should remove `--ci-mode`, capture the bridge exit code, upload artifacts with `if: always()`, and parse the versioned `execution` object in the summary artifact.
3. **Removal gate:** after downstream consumers have migrated away from relying on fallback exit status, `--ci-mode` should become an explicit error with migration text. The removal should be announced in a release note and accompanied by a consumer scan showing no remaining required use.
4. **No producer report-only mode:** whether a lane blocks CI remains consumer workflow policy. The bridge producer reports execution honestly instead of providing a producer-controlled report-only mode.

A certificate-shaped file written during a failed, partial, dry-run, or fallback execution is diagnostic evidence only. It is not acceptance evidence unless per-atom gates promote atoms to `lean_verified`.
