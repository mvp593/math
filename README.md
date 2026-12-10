# Block sensitivity vs. sensitivity: exponent 2.144

This package formalizes Boolean functions separating block sensitivity from
sensitivity: for every constant `C` there is a nonconstant `f` with
`bs(f) > C * s(f)^2` (upstream), and the target is a family with
`s(f)^2.144 ≤ bs(f, 0)` at the all-false input and unbounded block sensitivity.

## Files

- `Submission.lean` — entry point; re-exports the upstream baseline theorem.
- `Submission/Statement.lean` — the `Bound alpha` statement form.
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
