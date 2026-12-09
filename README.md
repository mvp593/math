# Simple critical-line zeros at proportion 19/27

This package exports the verifier target
`Race.bound : BigOSpeedrun.CriticalLineZeros.Bound ((19 : ℚ) / 27)`. It proves
unconditionally that for every `ε > 0`, all sufficiently large `T` satisfy

```text
((19 / 27) - ε) * Ncount(0,T) ≤ N0simple(0,T).
```

The trusted counting definitions and parameterized target are copied byte for
byte into `Submission/CriticalLineZerosStatement.lean` from the verifier's
`challenges/other-critical-line-zeros/Statement.lean`. The proof combines the
Bui–Heath-Brown lower bound with a formalized proof of the Riemann Hypothesis.

## Build

The package pins Lean `v4.33.0-rc2` and Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`:

```sh
lake exe cache get
lake build Submission
```

The verifier profile sets `autoImplicit = true` and
`maxSynthPendingDepth = 3` for the complete `Submission` library. Files in the
GRH development that need extra heartbeat budget set it locally.

## Sources and attribution

`Submission/Zeta23/` and the definitions in the trusted statement come from a
published `zeta23` formalization. `Submission/BHBFull.lean` contains Kristian
Muri Knausgård's Bui–Heath-Brown proof. `Submission/GRH/` is a Lean
compatibility port of the compact GRH proof by Levent Alpöge. Max Petersen
(@mvp593) authored the leaderboard adapter, final target wiring, and port
changes. `NOTICE` records the copyright holders, source links, and license
details for each part; `LICENSE` contains the Apache-2.0 text for the
contributor-written material.
