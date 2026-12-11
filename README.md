# Uniform van der Waerden lower bound at 20971441782829/167772160000000

This package exports the verifier target `Race.bound` for
`BigOSpeedrun.VanDerWaerden.Bound ((4173240432643 : ℚ) / 33554432000000)`. It proves that one threshold
`K` works for every `k ≥ K` and every number of colors `r ≥ 2`:

```text
k ^ ((20971441782829 / 167772160000000) * k * floor(log₂ r)) < W_r(k).
```

The trusted `Bound` statement and the definitions of monochromatic arithmetic
progressions and `W r k` are copied byte for byte from the verifier's
`challenges/other-van-der-waerden/Statement.lean`. The proof reuses the
OpenAI model and formalizes the coefficient improvement using ideas developed
in the DaysSky and Rohan Arun van der Waerden refinements.

## Reproduce

With Lean 4.34.1 and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`, run:

```sh
lake exe cache get && lake build
```

The package disables implicit variables and treats warnings as errors.

## Attribution

OpenAI's van der Waerden model and proof development are in
`Submission/OAI/`, from `openai/math` at commit
`1581d4cbdd69a0faf34b2089614fe2a814316a6a`, under Apache-2.0. The verifier's
parameterized statement is in `Submission/VanDerWaerdenStatement.lean`; it
preserves OpenAI's definitions and adds Big O Speedrun's `Bound` target.

The coefficient-improvement formalization in `Submission/Record/` is by Max
Petersen (@mvp593), copyright holder for those files, and is released under
Apache-2.0. Its mathematical argument builds on ideas in DaysSky's and Rohan
Arun's refinements; no source files from those repositories are included.
See `NOTICE` for source and license details.
