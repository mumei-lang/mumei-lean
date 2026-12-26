# World-parameterized effect trace model

`MumeiLean/EffectTraceWorld.lean` is an independent model of mumei's
`single_file_line_read.v1` effect trace classifier, including the world
parameters (scheduler, resources, service response) added in mumei#2079. It
exists to catch mistakes in the Rust classifier, for example a killed prefix
accepted with a normal-exit postcondition
([mumei#2117](https://github.com/mumei-lang/mumei/issues/2117)).

The vocabulary and rules are defined by mumei's
`docs/EFFECT_TRACE_PROFILE.md`; this document does not restate them.

## Decisions

- **The whole classifier is modelled**, not only the world rules. A world
  verdict depends on the scan, so a model of the world layer alone would have to
  trust the Rust scan results and would not be an independent check.
- **Theorems are stated about a `checked` verdict.** They say what acceptance
  implies (normal termination where required, no kill prefix with terminal
  postconditions, every request answered in the declared service world, and so
  on) without referring to how the classifier computes it.
- **Drift is detected with a shared corpus.** The expected reports in
  `tests/fixtures/effect_trace_world/corpus.json` come from the Rust binary.
  This repository replays them through the Lean model; mumei replays a
  byte-identical copy through the Rust checker.
- **Failure detail strings are not compared.** Status, ordered failure kinds,
  counts and the whole `world` object are.

## Running

`lake` must be on `PATH` (for elan, `$HOME/.elan/bin`).

```bash
# Replay the committed corpus (or another one with --corpus, not with --mumei-bin)
python scripts/check_effect_trace_world.py

# Run the full matrix against a built mumei binary
python scripts/check_effect_trace_world.py --mumei-bin ../mumei/target/debug/mumei

# Compare one profile and trace
python scripts/check_effect_trace_world.py --mumei-bin ../mumei/target/debug/mumei \
  --profile profile.json --trace trace.json

# Regenerate the committed corpus
python scripts/check_effect_trace_world.py --mumei-bin ../mumei/target/debug/mumei \
  --write-corpus tests/fixtures/effect_trace_world/corpus.json
```

After regenerating, copy the corpus to mumei's
`tests/fixtures/effect_trace/world_lean_corpus.json`.

## Limits

- The model and the Rust checker agree on the recorded inputs only; the replay
  is testing, not a proof of equivalence.
- The Lean decoder does not check duplicate JSON keys or the input size limit.
  Compare only inputs that the Rust checker accepted.
- As in mumei, a `checked` verdict is about one finite observed trace. Nothing
  here is a deductive claim about all executions, and no certificate is emitted.
