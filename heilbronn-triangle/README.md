# Heilbronn triangle lower bound for every rational saving below 1/6518

`Submission.lean` proves `Race.bound` at `η = 1/6519`. For all sufficiently large n, there exist n points in the unit square such that every triangle has area at least `c n^(-2+η)` for a fixed `c > 0`. The theorem `Race.saving_improves` compares this rational with 1/16178. The family theorem `Heilbronn.Giraudin.giraudin_bound_of_lt` covers every rational `0 ≤ η < 1/6518`. The endpoint is open in this argument.

## Shortening the digit window

Write `V(x,y,z) = (y-x)(z-x)(z-y)`. The first two digits produce `V(x,y,z) V(x^p,y^p,z^p)`, invariant under all permutations. Hence the six determinant terms alternate the last factor alone. The alternating sum of `-6 X²Y` is `6 V(X,Y,Z)`. Taking `X=x^(p²)` and likewise for Y and Z gives six times the norm of V. The cubic trace gives the original coefficient `18 Norm(V)`.

`Submission/DigitDesign.lean` implements this monomial with four entries. The triples below list exponent, height and signed coefficient.

| Row | Options |
| --- | --- |
| 1 | `(2,0,1)` |
| 2 | `(1,38,6)` |
| 3 | `(0,0,-1)` |

The control term in row 2 sits at degree zero. It cannot contribute at the target degree, since rows 1 and 3 together reach at most `72 + 144 = 216`. `alternate_top_monomial` in `Submission/GiraudinRows.lean` proves the alternation identity.

The target position falls to `4 + 5·5 + 30·5 + 38 = 217`, giving a window of 218 positions. With `B ≍ r⁶`, `h = r B^217`, `q ≍ h⁶`, lift multiplicity `r³` and cutoff `τ ≍ B^217`, the sample size exponent is `γ + 13035`. The saving `2γ/(γ+13035)` tends to `1/6518` as γ increases to one.

At degree zero, row three contributes the single explicit trace term of `row3_zero_residue`; the first two rows still force all label coordinates to agree. This replaces the earlier unit shift of row three (Röhrig's 219-position window) and lowers the target degree by one.

## Credits

This work extends Max Petersen's (@mvp593) Lean formalization of David Niedbala Giraudin's [composite modulus and Frobenius digit construction](https://hexagonmath.org/pdf/2611.00095v1). It incorporates [pompompur-in's ray-partner counting improvement](https://github.com/bigospeedrun/verifier/issues/350), retaining the slab-cap mass and counting ray partners by residue classes. The 219-position shortening — shortest list first, row shifts `0, 38, 1` and the resulting control exclusion — is André Röhrig's ([optimization-constants-certificates](https://github.com/AndreRoehrig/optimization-constants-certificates), commit `62175c5`); the further row-three shift removal to 218 positions is Max Petersen's. It reuses parts of [OpenAI's Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Geometry/HeilbronnTriangle) and a coefficient bound from Ivan Blinov. See `NOTICE` for details. The problem statement is unchanged from the verifier.

## Rebuild

With the pinned Lean 4.34.1 toolchain and Mathlib revision, run

```sh
lake exe cache get
lake build
```

The entrypoint prints the transitive axiom audit for `Race.bound`.
