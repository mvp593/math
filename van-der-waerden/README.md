# Uniform van der Waerden lower bounds below one eighth

`OAI.QuantitativeVanDerWaerden.uniformTarget_lt_one_eighth` in
`Submission/Record/FixedCoefficient.lean` proves that **for each real c < 1/8**
there is a threshold K(c) such that, for all k ≥ K(c) and all r ≥ 2,

```text
k ^ (c * k * floor(log₂ r)) < W_r(k).
```

There is no claim at 1/8. `bound_lt_one_eighth` gives the corresponding
rational statement. `Race.bound` specializes it to n/d with
`d = 10^1300 - 7` and `n = (d - 1)/8`. The entry point uses explicit digits.
Since `d - 8n = 1`, the fraction is reduced. This is the largest fraction
strictly below 1/8 with at most 1300 digits per integer: a smaller gap with
denominator q would require `q > d` and `q - 8p = 1`, hence `q ≥ d + 8`.

## Proof outline

* `FixedParameters` and `FixedScales` use a cofinal family `c = 1/8 - 2e`
  with positive rational e. Put `a = 1/2 - e`, `b = 1/2 - 2e`,
  `γ = 1/2 - 4e`. The dimension is `D = ceil(k^a)` and the dilation
  cutoff is `M = D ceil(log k)^2`. In the convention `U = 2M`, light means
  `U w ≤ 2k`, equivalently `M w ≤ k`. The closest-return estimate actually
  needs divisibility only through M.
* `RepeatAnchor`, `TwoTests`, and `FixedOuter` implement one outer local
  lemma. Injective full-label words use a global count. Any repeat gives a
  slope description that bounds the number of words through a queried
  label by `exp(O(D log k))`. This pays for the weighted light-position
  test. A heavy label forces an affine return, so all non-affine words
  meet the sharp density test.
* The literal-key flip probability is `2 k^(-b)`; the constant factor is
  absorbed in the logarithmic estimates. `OneNinthRankProbability` and
  `OneNinthSharedDescriptors` use the rank split with margin
  `γ b/2 - c = e/2 + 4e²`. Affine words use the high-light signature and
  low-light run-code bounds in `OneNinthGlobalLowLight` and
  `OneNinthJointChoice`. No long-block coverage condition is required.
* The cyclic transfer gives the uniform threshold in r. Monotonicity and
  rational density extend the result to every fixed real c below 1/8.

## Statement and sources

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
