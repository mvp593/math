# Simple critical-line zeros at proportion 35669/50000 (= 71338/100000)

This package exports the verifier target
`Race.bound : BigOSpeedrun.CriticalLineZeros.Bound ((35669 : ℚ) / 50000)`
(35669/50000 = 71338/100000 = 0.71338, stated in reduced form). It proves unconditionally that for every `ε > 0`,
all sufficiently large `T` satisfy

```text
((35669 / 50000) - ε) * Ncount(0,T) ≤ N0simple(0,T).
```

The trusted counting definitions and parameterized target are in
`Submission/CriticalLineZerosStatement.lean` (byte-identical to the published
19/27 package's copy; see `NOTICE` for provenance). The improved bound comes
from Kristian Muri Knausgård's public Riemann.fail certificate
`knausgard-rh-localised-simple-71338` (71338/100000 ≈ 0.71338 simple zeros on
the critical line under RH), vendored as `Submission/PublicKnausgard.lean`
(split into sequential `Part1`..`PartN` modules to fit the verifier memory
cap) and wired to the challenge counting functions in
`Submission/Improved/PublicWire.lean` (`simple_zeta_zeros_improved_cumulative`),
with the RH premise discharged by the formalized GRH proof in
`Submission/GRH/`. This yields the stated bound directly, with no weakening; the weaker Bui–Heath-Brown 19/27 bound (`Race.bound_19_27`) is retained
as a corollary. The mixed-moment assembly development toward the same constant is not
included; only the import closure of `Race.bound` is shipped.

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
published `zeta23` formalization. `Submission/PublicKnausgard.lean`
contains Knausgård's 71338/100000 localised simple-zero proof. `Submission/GRH/` is a
Lean compatibility port of the compact GRH proof by Levent Alpöge. Max Petersen
(@mvp593) authored the leaderboard adapter, final target wiring, and port
changes. `NOTICE` records the copyright holders, source links, and license
details for each part; `LICENSE` contains the Apache-2.0 text for the
contributor-written material.
