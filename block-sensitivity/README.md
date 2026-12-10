# Block sensitivity vs. sensitivity: exponent 3201/1493

`BlockSensitivity.bound_3201_1493` proves that a family of total Boolean
functions satisfies `s(f)^(3201/1493) ≤ bs(f, 0)` at the all-false input,
with block sensitivity tending to infinity. The exponent is approximately
2.144005358, strictly above 2.144. The proof uses the existing ten-stage
cycle but checks the stronger power inequality `R^3201 < B^1493` between
its sensitivity and block-sensitivity growth factors. The campaign form is
`Coupled2144B.SensitivityCampaign.reach_3201_1493`.

## Files

- `Submission.lean` — entry point.
- `Submission/Statement.lean` — the `Bound alpha` statement form.
- `Submission/Campaign2144/Improved.lean` — stronger power comparison and
  all-false bound, using the stages in `Reach2144.lean`.
- `Submission/OAI/Combinatorics/Sensitivity/` — verbatim copy (only import paths
  rewritten `OAI.` → `Submission.OAI.`) of the minimal import closure of upstream
  `OAI.Combinatorics.Sensitivity.Main` from openai/math (51 files, no changes to
  statements or proofs). Definitions `flip/sensitivity/blockSensitivity` are in
  `Model.lean` (identical to ComparatorChallenges `SensitivitySeparation.lean`).
- Key upstream results: `quantitative_separation`, `unbounded_quadratic_separation`,
  `fixed_power_separation` in `Separation.lean`; depth-nine seed in
  `SeedAmplification.lean`/`ConstructedSeed.lean`/`SeparationArithmetic.lean`.

## Build

Pinned: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
(same as upstream openai/math `lean/lean-toolchain` and `lakefile.lean`).

```sh
lake build
```

## Attribution

Max Petersen (@mvp593), building on OpenAI's openai/math formalization
(revision in `lane_setup.md` in the problem folder) and the
ComparatorChallenges `SensitivitySeparation` statement. See NOTICE and LICENSE.
Upstream files preserve their original headers.
