# Heilbronn triangle lower bound: saving `1/177022`

`Submission.lean` proves `Race.bound` for the [Big O Speedrun Heilbronn triangle problem](https://bigospeedrun.com/other/heilbronn-triangle). There is a constant `c > 0` such that for every sufficiently large `n` there is a set of exactly `n` points in the unit square with every triangle on three distinct points having area at least `c · n^(-2+1/177022)`.

The formalization follows David Niedbala Giraudin's [*A composite modulus and Frobenius digits in the Heilbronn triangle construction*](https://hexagonmath.org/pdf/2611.00095v1). It verifies the composite-modulus construction and deletion bounds, then interpolates between prime-parameter configurations to cover all sufficiently large sizes. It reuses parts of [OpenAI's Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Geometry/HeilbronnTriangle) and a coefficient-bound lemma from Blinov's Lean work. See `NOTICE` for source credits. `Submission/HeilbronnStatement.lean` is copied unchanged from the verifier.

## Rebuild

With the pinned Lean 4.34.1 toolchain and Mathlib revision:

```sh
lake exe cache get
lake build
```

The entrypoint prints the transitive axiom audit for `Race.bound`.
