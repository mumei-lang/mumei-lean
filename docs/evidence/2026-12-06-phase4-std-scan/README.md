# Phase 4 std scan and structural axiom audit evidence

**Status:** v0.7.4 readiness evidence only. This packet does not change any proof or verdict.

## Provenance and scope

- [PR #177](https://github.com/mumei-lang/mumei-lean/pull/177) reports the scan of all 59 tracked std modules at [mumei `fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3`](https://github.com/mumei-lang/mumei/tree/fb5b4652fe9f80d6159bcbdb1fe71e654f8c31b3), using a fresh build of mumei 0.7.3 and Z3 4.14.1. The 356 atoms yielded **350 verified, 3 unknown, 0 failed, 3 skipped**. All three certificate `unknown` results came from finite-field routing before the solver call, not from Z3 returning `Unknown`. The [analysis report](https://github.com/mumei-lang/mumei-lean/blob/7d93e78e8949ea5ebaf4c17b7defafdcb0335a4c/docs/analysis/2026-12-06-phase4-structural-lemma-real-unknowns.md) records the run configuration and classification.
- `manifest.json`, `scan.log`, `verify-cert-spot-check.log`, `raw/` and `logs/` preserve the scan, certificate spot-check and finite-field escalation bytes. The manifest records per-module certificate and source pins, commands, and counts. No synthetic inputs were counted in the scan.
- `structural-audit/` contains the live structural axiom audit, run with Lean v4.15.0 as [pinned on the #176 merge](https://github.com/mumei-lang/mumei-lean/blob/c489eeac9b47f90339969e7fa16f016e22a04573/lean-toolchain). All eight real theorems had the exact axiom set `{propext}`. These files matched the local live audit after the exact-set fix in [PR #178](https://github.com/mumei-lang/mumei-lean/pull/178) byte-for-byte.
- `structural-negative-control/` is a **stubbed** audit, not live Lean output. It records the pre-fix checker accepting empty observed sets when the catalog expected `{propext}`.

This packet provides raw evidence for the #177 scan and the #178 live structural audit. It does **not** substitute for the live consumer verifier run in [PR #176](https://github.com/mumei-lang/mumei-lean/pull/176) or the CI execution in [PR #179](https://github.com/mumei-lang/mumei-lean/pull/179).

## Artifact pins

| Path (relative to this directory) | SHA-256 | Bytes | Git blob SHA |
| --- | --- | ---: | --- |
| `SHA256SUMS` | `3092a386e8598790954d2276873ce03ff9bab92a9b0518d41541691b266f0e98` | 12819 | `917ae5a2f73073b79dc85e246ea296ebca1b36a4` |
| `manifest.json` | `30bde7cdbdcd0be4f8cff15aee729380c8ce875ec9af09301ba29031c13e177d` | 88487 | `33038d626e8bc0f9457ad045ff58013063c067ba` |
| `raw/std/algebra/finite_field.proof-cert.json` | `1a3b5f22c2e349646736686fe7a0df46987b79bebf15b735cc1a3de50939dd14` | 12783 | `dbce6be120fed82b50c88a36a4d8c76d73ea8794` |
| `raw/std/algebra/finite_field.escalation-bundle.json` | `39c6dda786dfe9ce396b30d69304256c84007fefea124dcdab78f49cfeca7430` | 8572 | `9bbd308671df8079e36cb7e70f839aa926f1b022` |
| `structural-audit/structural_axiom_audit.json` | `415841527edce89c220ea415d6deaa28e00a80a3d4676dae01f805e3380323a6` | 1476 | `f82159f1325309753f5869ae7e87299063a721ce` |
| `structural-negative-control/structural_axiom_audit.json` | `7584e42655d24fcac9507012943a5231e1c1b028db14e352172b71280406ed3f` | 1276 | `23709ae77f729db375549adcb509c44dbacb5f39` |

## Resolve paths and verify the raw bytes

In `manifest.json`, resolve `modules[].cert`, `modules[].log`,
`modules[].escalation.bundle`, and `modules[].escalation.log` relative to
this evidence directory. The recorded commands retain their original absolute
`--output` paths: for a vendored file, replace the prefix
`/home/ubuntu/phase4_std_measurement/` with this evidence directory, keeping
the remaining path unchanged. `modules[].module` identifies a source file
relative to the pinned mumei checkout. The recorded binary and Z3 library
paths refer to the measurement host; those binaries and the std source tree
are not vendored here.

To verify the working-tree files, check them out with `core.autocrlf=false`
(also the default when unset), then run this from the repository root.
Changing the setting alone does not undo CRLF conversion in an existing
checkout.

```sh
cd docs/evidence/2026-12-06-phase4-std-scan && sha256sum -c SHA256SUMS
```

If the checkout uses CRLF, or to verify the committed evidence directly,
run this in Bash from the repository root. It reads both the checksum list
and the raw files from Git objects at `HEAD`, bypassing checkout conversion.

```bash
(
  set -o pipefail
  evidence=docs/evidence/2026-12-06-phase4-std-scan
  commit=$(git rev-parse --verify HEAD) || exit 1
  git cat-file blob "$commit:$evidence/SHA256SUMS" |
    (
      count=0
      while IFS=' ' read -r expected path; do
        actual=$(git cat-file blob "$commit:$evidence/$path" | sha256sum) || exit 1
        if [ "${actual%% *}" != "$expected" ]; then
          printf '%s: FAILED\n' "$path" >&2
          exit 1
        fi
        count=$((count + 1))
      done
      [ "$count" -eq 127 ] || exit 1
      printf 'Git blob verification: %s/127 OK\n' "$count"
    )
)
```

The raw JSON files preserve the exact producer bytes, including the absence of a trailing newline in the proof certificates and escalation bundle. Do not run `end-of-file-fixer` or any formatter on the raw files. The checksums cover the 127 raw files; the README and checksum list are not included in the list.
