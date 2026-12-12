# Catalan's constant: irrationality measure at most 527/2

`Submission.lean` proves `Race.bound` at the reduced rational `527/2` (263.50).
In fact `Astra.Rad.measure` proves the strict endpoint: for all sufficiently
large positive integers `b` and all integers `a`,

```
b^(-527/2) < |G - a/b|,    G = ∑_{j≥0} (-1)^j/(2j+1)^2.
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
2. Reverse this polynomial inside the keyhole functional. On the radius
   7/8 circle use a quadratic norm estimate and AM–GM, with a separate
   calculation on the two real segments. Integer certificates check 1024
   cosine cells. A unit-circle estimate covers the other regimes.
3. Compare the physical product at the nodes `s` with its value at
   `s+s(1-s)^2/10`. The log gain from the Vandermonde, weights and Cauchy
   factors compensates for the configurations poorly controlled by the
   7/8 circle. A separate sheet estimate covers atom fractions at least
   3/10. Together the cases give the effective cost
   `rho = 58 * 3.933197 + 33.052 + 10.71 = 271.887426`.
4. Combine the determinant decay and arithmetic estimates with the
   nonvanishing theorem. The payment inequality holds at `527/2`.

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
