# Catalan's constant: irrationality measure at most 6537/25

`Submission.lean` proves `Race.bound` at the reduced rational `6537/25` (261.48).
In fact `Astra.Rad.measure` proves the strict endpoint: for all sufficiently
large positive integers `b` and all integers `a`,

```
b^(-6537/25) < |G - a/b|,    G = ∑_{j≥0} (-1)^j/(2j+1)^2.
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
   the radius 7/8 circle and 2048 on radius 51/64. Bound the real segments
   separately, retaining the upper bound on the number of marked columns.
3. Split on the empirical mean of `F(s) = s - s² + 11s³/32` at 0.2525 and
   0.2585. On the second circle, use a piecewise affine slope to control
   unsquared norms. For small marked fractions shift the first three
   Chebyshev coefficients of the signed tangent at two different scales.
   The row increment is constant; the column increment is affine in F.
   Rational integration over the reference cells controls both shifts.
   This saves 0.58 or 0.11 in the applicable near-sheet cost.
4. Compare the physical product at nodes `s` with its value at
   `s+s(1-s)((1-s)/(1+3s/4)+1/20)/10`. The divided difference of the
   displacement separates into one-variable terms and a rank-one kernel.
   Its log gain compensates for configurations poorly controlled by the
   radius 7/8 estimate.
5. For larger marked fractions change the residual monic basis. Replace
   `X^i` for `i ≥ 2N` by `X^(i−2N)(X² + 11X/32 + 1)^N`. This preserves the
   determinant and contributes `|2 Re z + 11/32|^N` on the unit circle.
   A 1024-cell certificate and a product-one rescaling combine the two
   column costs. Together with a separate estimate saving 2.66 above
   marked fraction 0.22, this gives the effective cost
   `rho = 58 * 3.933197 + 33.052 + 9.61 = 270.787426`.
6. Apply a common degree-64 Chebyshev correction to the free-row field
   at both interpolation endpoints. The four `LiftSq` certificates bound
   the corrected fields by exact polynomial squares with a bounded
   remainder. Both row caps decrease by 64/10⁶. `LiftLin` accounts for
   the changed intercept by integration over the 704 reference row cells;
   `LiftData` checks the quadratic terms. The signed and unsigned estimates
   now permit increasing the target by 59/10⁶, with the same `rho`.
7. This increases the decay rate by `58² * 59/10⁶ = 0.198476` to
   `54.887006101`. Combine the decay and arithmetic estimates with the
   nonvanishing theorem. The payment inequality holds at `6537/25`.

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
