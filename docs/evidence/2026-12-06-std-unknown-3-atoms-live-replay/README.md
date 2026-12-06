# Phase 4 finite-field live replay — raw outputs

Status: v0.7.4 readiness evidence only.

## Provenance and scope

These are the original live replay outputs used in the
[#181 analysis report](https://github.com/mumei-lang/mumei-lean/blob/8fc06db656e2b0c3f4f8963ec7ab321153dfe179/docs/analysis/2026-12-06-std-unknown-3-atoms-taxonomy.md).
Both runs used mumei-lean commit
[`5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a`](https://github.com/mumei-lang/mumei-lean/commit/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a)
and pinned Lean v4.15.0. The inputs were vendored in [#180](https://github.com/mumei-lang/mumei-lean/pull/180):

- `cert_run/`: [`finite_field.proof-cert.json`](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.proof-cert.json), passed to `bridge.py --cert`.
- `bundle_run/`: [`finite_field.escalation-bundle.json`](https://github.com/mumei-lang/mumei-lean/blob/5df3cfb04a4c73e474fa3ebc15dd0af9802eb41a/docs/evidence/2026-12-06-phase4-std-scan/raw/std/algebra/finite_field.escalation-bundle.json), passed to `bridge.py --escalation-bundle`.

Each route contains ten files copied byte-for-byte from the original
`/home/ubuntu/repos/ff-bridge-probe.22YXUq/<route>/` tree. For a vendored
output, replace that host prefix with the corresponding route directory
here. References to inputs, tactic history, and toolchain files still
refer to the pinned checkouts or measurement host. The initial Lake build
left two unsolved goals; `initial-lake-build.log`
preserves that failure. `bridge.log` records the tactic adoptions and
successful rebuild; `replay/lake_build.log` is the final build log.
The `replay/` subtree also contains the generated Lean, proof export,
producer audit and `#print axioms` log, consumer re-audit JSON, summary,
and final build-failure report. Inputs, build caches and binaries are not
duplicated here. These are the original runs, not the later review reruns.

Each route exported three `lean_verified` atoms and a live consumer
`overall_status: pass`. The kernel axiom sets were `{}` for
`ff_zero_eq_zero` and `{propext}` for both `ff_mul_add_distributive` and
`ff_pow_square_expands`; no scoped allowance was applied. The generated
Lean files are byte-identical across routes. These bytes document the
finite-field replay; they do not change the no-escalation scan outcomes
or count toward the structural lemma lane (still 0/3 applicable).
Lean checks the proof of the generated theorem, and the audit checks
the proof's axiom dependencies against policy. Neither checks that the
translator preserves source semantics or that the source contract is adequate.

## Verify the bytes

Run from the repository root. The local `.gitattributes` disables
line-ending conversion under this directory, including on a fresh
`core.autocrlf=true` checkout.

```sh
(cd docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay && sha256sum -c SHA256SUMS)
```

To check committed bytes directly, run this in Bash from the repository
root. It reads both the checksum list and each evidence file from Git
objects at `HEAD`, regardless of checkout settings.

```bash
(
  set -o pipefail
  evidence=docs/evidence/2026-12-06-std-unknown-3-atoms-live-replay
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
      [ "$count" -eq 20 ] || exit 1
      printf 'Git blob verification: %s/20 OK\n' "$count"
    )
)
```

`SHA256SUMS` covers the 20 raw outputs only, not this README, the checksum
list itself, or `.gitattributes`. Do not run formatters or end-of-file
fixers on the raw outputs.

## Artifact pins

| Path | SHA-256 | Bytes | Git blob SHA |
| --- | --- | ---: | --- |
| `.gitattributes` | `705fd4d6451a31d36b3df7de96f83f30ac976c9b4a6d1e51671d8e2f33e2d0da` | 8 | `fa1385d99a319b43c06f5309d1aae9fdd3adea46` |
| `SHA256SUMS` | `25b536e1c566f2494d35213165e14df780ced38273c419963d7a7dda636f6dbb` | 2128 | `a005763fdad7d91c37b2e9daf76db67b602afa32` |
| `bundle_run/bridge.log` | `11084c8c2b1a64ae3debc9a7554c237d3f2393d87e423a79b48315dec143da14` | 1031 | `a3a97d50d0a00bc7f485caa5bf77f7d634c0f74a` |
| `bundle_run/initial-lake-build.log` | `818c27bef9dc4f7eba0fa9cb1637a4ea753ac68a97e5893883f8eb973548e40f` | 3003 | `78fdb69cde17630b9246de4224e54cccc75f32cd` |
| `bundle_run/replay/Generated/Std/Algebra/Finite_field.lean` | `c899706e95d9eaf33ac471f0e4338dc0da311f134957a0d56369a1d0b23be769` | 3823 | `7b7c96735f696955f0e60ddb10680805510cce4a` |
| `bundle_run/replay/axiom_audit.json` | `b5d5be9b480f2fff6bce381ffc1024340d14742554938342a89afecc922ae446` | 1163 | `dcb63313a513fb582ef8c1586f88e03ba47b460f` |
| `bundle_run/replay/axiom_audit_logs/Generated_Std_Algebra_Finite_field.log` | `144a0f25c74962b9e235054b461270508cabef1b1785f773e5d045a6831d0eb0` | 285 | `9bdbb607f3f9b0a789ceedf7445664024ad1c4c3` |
| `bundle_run/replay/consumer-audit.json` | `bc26c517ba0f7a0984fa4eb4cc623198a84fb82828881910e04086907a194e11` | 1858 | `372da17c135b2df7b7bd78e8a5e6395592900531` |
| `bundle_run/replay/finite_field.lean-cert.json` | `604de2488d67a1ace63148ff8f3e54b5f99d5f275f8c94fa793186cf1d0c7eb9` | 59038 | `46598bdaf8f0e916087a6bf16cfa952a73ee9e7c` |
| `bundle_run/replay/lake_build.log` | `dce873971dbbd101a177eef379a8d23be90c0ca886fa37666e25d30a54b85495` | 297 | `8c9c23031386a638dd47a45ae3bd9b76acb0eb15` |
| `bundle_run/replay/lake_build_failures.json` | `32a02c3d0a0e61b58dc98dcd11c4a4d7374c2e395ad762d050f5cbf5fbfd2e34` | 87 | `0c03511cd3a7b044d582327188d2efab214bef7f` |
| `bundle_run/replay/summary.json` | `7d61fcbbef151b727ee1a43ea72330c434c52165d2659a318a296279fd337b70` | 5400 | `2909b928253c5a962a7856c3ef7a73d636df272c` |
| `cert_run/bridge.log` | `3a537e1f5b079d4ecd7f837fb77ffeeff06aa18aafaa4d714ccaa22f35805d41` | 1014 | `6b0c74de6816cff0cf201d2a4c7484af6b11fdeb` |
| `cert_run/initial-lake-build.log` | `962384d613a879eb6bed51e1a508d5017c5cef1164341eebc356801b409b2101` | 3005 | `f168361372eff3c1c9e6edfce327c56de8241572` |
| `cert_run/replay/Generated/Std/Algebra/Finite_field.lean` | `c899706e95d9eaf33ac471f0e4338dc0da311f134957a0d56369a1d0b23be769` | 3823 | `7b7c96735f696955f0e60ddb10680805510cce4a` |
| `cert_run/replay/axiom_audit.json` | `b5d5be9b480f2fff6bce381ffc1024340d14742554938342a89afecc922ae446` | 1163 | `dcb63313a513fb582ef8c1586f88e03ba47b460f` |
| `cert_run/replay/axiom_audit_logs/Generated_Std_Algebra_Finite_field.log` | `144a0f25c74962b9e235054b461270508cabef1b1785f773e5d045a6831d0eb0` | 285 | `9bdbb607f3f9b0a789ceedf7445664024ad1c4c3` |
| `cert_run/replay/consumer-audit.json` | `bfcda2cb68d51a4dd25d1da9dfef53d8c47982598a31a6bd1060cc6ebebea598` | 1858 | `87532deaa4e47eebb655a5985e4d9b869932f549` |
| `cert_run/replay/finite_field.lean-cert.json` | `46839a8dbb0b724b0ebdea4567381083df2d467db24c79ad9381da779970d233` | 63001 | `ba9afc9511615a4d3c4bd862e31fa657cbd99c49` |
| `cert_run/replay/lake_build.log` | `dce873971dbbd101a177eef379a8d23be90c0ca886fa37666e25d30a54b85495` | 297 | `8c9c23031386a638dd47a45ae3bd9b76acb0eb15` |
| `cert_run/replay/lake_build_failures.json` | `32a02c3d0a0e61b58dc98dcd11c4a4d7374c2e395ad762d050f5cbf5fbfd2e34` | 87 | `0c03511cd3a7b044d582327188d2efab214bef7f` |
| `cert_run/replay/summary.json` | `e232075566617ae4ba3e8c570d1292f6b12ae24360533f961f11ed27fa895d68` | 5376 | `39a5fa1729bcf18d36a9de31fd54775d8b8562a1` |
