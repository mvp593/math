# Simple critical-line zeros at proportion 357507306445001/500000000000000

This package exports the verifier target
`Race.bound : BigOSpeedrun.CriticalLineZeros.Bound ((357507306445001 : ℚ) / 500000000000000)`.
It proves unconditionally that for every `ε > 0`,
all sufficiently large `T` satisfy

```text
((357507306445001 / 500000000000000) - ε) * Ncount(0,T) ≤ N0simple(0,T).
```

The trusted counting definitions and parameterized target are in
`Submission/CriticalLineZerosStatement.lean` (byte-identical to the published
19/27 package's copy; see `NOTICE` for provenance).

Kristian Muri Knausgård's Titan20 certificate, with its integer QR Gram
factors re-rounded by Rafał Wiktorowicz (NovaraX, submission
`novarax-titan20-rerounded-factors`), gives a distinct-zero proportion
of `0.857507252917251` under RH. The `Part69` modules extend the detector
space from degree 6 to degree 32 while retaining the dual witnesses and the
20-denominator hat grid. Ten orthogonal projections add at least
`5352775096/100000000000000000`, giving `κ = 857507306445001/1000000000000000` in
`Distinct67.record32`.

`Part68` uses the fact that every nonsimple zero contributes at least twice
to the total count. This gives the simple-zero proportion `2κ − 1 = 0.715014612890002`.
`Submission/Improved/PublicWire.lean` identifies the counting functions and
uses the formal GRH proof in `Submission/GRH/` to discharge RH.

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
exports the extension of Knausgård's Titan20 proof. `Submission/GRH/` is a
Lean compatibility port of the compact GRH proof by Levent Alpöge. Max Petersen
(@mvp593) authored the leaderboard adapter, final target wiring, and port
changes. `NOTICE` records the copyright holders, source links, and license
details for each part; `LICENSE` contains the Apache-2.0 text for the
contributor-written material.
