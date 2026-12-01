# Real std contract integration verification (BitVec bridge, post stage 0)

Date: 2026-12-02. Verifies the bv64 bridge lane against real production
contracts from mumei std, per the post-stage-0 integration task.

## Method

Fresh (cache-free) verification of std bitvec modules with
`--emit escalation-bundle`, then bridge runs against the emitted bundles
(pinned Lean toolchain, live lake build).

## Findings

### 1. Z3-BV directly verifies every std bitvec contract

`std/bitwise.mm`, `std/math/safe_mul.mm`, `std/math/fixed_point.mm`,
`std/math/fibonacci.mm`: all atoms verify as `unsat` in Z3 — including the
overflow-check division idiom in `requires` position, multiplication
associativity and distributivity rearrangement probes, deep multiplication
chains, and carry-split style identities. No natural in-slice unknowns
exist in std, consistent with the stage-4 and scoping probe series.

### 2. The natural unknown population is division-reasoning goals

Probe contract `result * y + x % y == x` with `body: { x / y }` (the
Euclidean roundtrip shape) is the first real-shaped contract observed to
produce a genuine Z3 `unknown` escalation candidate with `encoding: bv64`.
Through the bridge, the obligation translates correctly — signed
`BitVec.sdiv`/`srem` rendering verified end to end — and `bv_decide`
SAT-times-out exactly as the width-cliff probe predicted. The candidate
honestly stays unproven and is never certified. This confirms the boundary
on a real shape: division *reasoning* is out of reach for both solvers at
64 bits; the lane's division support covers definitional and hypothesis
positions only.

### 3. Spurious-candidate cross-validation works on real contracts — after one integration fix

`fixed_point.mm` verification emits its nonlinear atoms (`fp_mul` bv64,
`fp_div` int) into the escalation bundle as Z3-`unsat` cross-validation
candidates. These are the primary real-world input for the `--dual-check`
lane. The lane never picked them up: `is_dual_check_candidate` required
`status == "verified"`, but escalation bundles use the status spelling
`escalation_candidate` (the status field in the bundle schema says the
atom was *exported for escalation*; `z3_check_result` carries the solver
verdict). Both predicates — the dict-level one in `ingest_cert.py` and the
`IngestedAtom`-level one in `bridge.py` — now accept either spelling.

With the fix, on the real `fixed_point.mm` bundle: **dual checks: 2
checked, 2 passed**. `fp_mul` closes as a `BitVec 64` theorem with the
division-overflow idiom in requires and `result = BitVec.sdiv (a*b) 10000`
in definitional position — the exact production shape the stage-0 slice
extension targeted. `fp_div` closes through the int lane.

## Verdict

The bridge's practical coverage on real contracts, measured:

- Definitional-division and bitwise contracts (the dominant real shapes):
  close under `bv_decide`, now kernel-verified independently of Z3.
- Division-reasoning goals: unreachable for both Z3 and bv_decide at 64
  bits — an honest, now empirically pinned boundary.
- Spurious-candidate dual verification of real std contracts: working end
  to end after the status-spelling fix.
