# Catalan's constant: irrationality measure at most 6567/25

`Submission.lean` proves `Race.bound` at the reduced rational `6567/25` (262.68).
In fact `Astra.Rad.measure` proves the strict endpoint: for all sufficiently
large positive integers `b` and all integers `a`,

```
b^(-6567/25) < |G - a/b|,    G = ∑_{j≥0} (-1)^j/(2j+1)^2.
```

## Proof

The design-C signed energy and arithmetic estimates use the interval
quadrature with 53N atoms and the dimension 58N determinant. The signed
gas calculation uses precision 2^1633 and truncation order 303. The new
pointwise determinant bound is proved under `Submission/Astra/`:

1. Expand by sets of atom labels using bordered determinants. Project to
   the annihilator of their weight rows and apply mixed Andréief. In a monic
   basis adapted to the physical nodes the residual determinant carries a
   common polynomial vanishing at all those nodes.
2. Reverse this polynomial inside the keyhole functional. Retain the
   different powers of the contour radius in different columns. Scaling
   the columns by factors whose product is one trades that variation for
   a uniform gain. Use AM–GM on the physical factors together with the
   radius contribution. Integer certificates check 1024 cosine cells on
   each of the radius 7/8 and 13/16 circles; bound the real segments separately.
3. Split on the empirical mean of `F(s) = s - 9s²/16`. Above 0.322 use
   the second circle, with a piecewise affine slope applied to unsquared
   norms. Below 0.322 and for small marked fractions, shift the first two
   Chebyshev coefficients of the signed tangent. The row increment is
   constant; the column increment is affine in F. A rational integration
   bound on the reference cells pays for the shift. Together with new
   bounds for the low branch this saves 0.32 in the near-sheet cost.
4. Compare the physical product at nodes `s` with its value at
   `s+s(1-s)((1-s)/(1+3s/4)+1/20)/10`. The divided difference of the
   displacement separates into one-variable terms and a rank-one kernel.
   Its log gain compensates for configurations poorly controlled by the
   radius 7/8 estimate. A separate sheet estimate saves 3.59 for atom
   fractions at least 3/10. Together the cases give the effective cost
   `rho = 58 * 3.933197 + 33.052 + 9.87 = 271.047426`.
5. Combine the determinant decay and arithmetic estimates with the
   nonvanishing theorem. The payment inequality holds at `6567/25`.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision in this package:

```sh
lake exe cache get
lake build Submission
```

The entry point includes `#print axioms` for the strict endpoint and
`Race.bound`; both use only `propext`, `Classical.choice`, `Quot.sound`.

## Attribution

Based on the design-C formalization by Max Petersen (@mvp593) and the
upstream CatalanMeasure development by S. Litsey, whose Lean development
this work builds on and extends. Released under Apache-2.0; see `LICENSE`
and `NOTICE`.
