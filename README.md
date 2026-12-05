# A uniform van der Waerden lower bound at coefficient 47/400

`Record/FortySevenOverFourHundred.lean` proves
`OAI.QuantitativeVanDerWaerden.uniform_lower_bound_forty_seven_over_four_hundred`:
there is one threshold `K` such that for every `k ≥ K` and every `r ≥ 2`,

```
k ^ ((47 / 400) * k * floor(log₂ r)) < W_r(k).
```

This raises the coefficient from `1/9` to `0.1175`. The proof reuses the
sharp outer-coloring balance, start-free digit-rank certificate count,
and cyclic digit-product transfer from the one-ninth construction. The
larger modulus is supported by tightening the errors in the Bernoulli-tail
and rank-stratum estimates and rechecking the affine key-word entropy budget.
`Record/OneNinth.lean` retains the previous theorem as a corollary.

## Verification

With the pinned Lean 4.34.1 toolchain, run:

```sh
lake exe cache get
lake build
```

`Submission.lean` checks the final statement against the independently
extracted frozen model and prints its axioms (`propext`, `Classical.choice`,
and `Quot.sound` only).
The original challenge targets `1/100000`; its placeholder proof is not
imported. This package is not an official verifier submission.

The model, baseline and transfer are inherited from
[openai/math](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a).
The construction formalizes and extends ideas from the
[DaysSky refinement](https://github.com/DaysSky/van-der-waerden-refinement/tree/987c96cfda59b65728ae4dcd5adc8a64ff95bab2)
and the [Rohan Arun refinement](https://github.com/rohanarun/van-der-waerden-refinement).
The previous [one-ninth package](https://github.com/mvp593/math/tree/a682a4816c17d368ca9cefba1e34b4e17006f4bb)
is also available separately.
