# Catalan's constant: irrationality measure at most 25884658607/100000000

`Submission.lean` proves `Race.bound` at the reduced rational `25884658607/100000000` (258.84658607).
In fact `Astra.Rad.measure` proves the strict endpoint: for all sufficiently
large positive integers `b` and all integers `a`,

```
b^(-25884658607/100000000) < |G - a/b|,    G = ∑_{j≥0} (-1)^j/(2j+1)^2.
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
   column costs. Together with a separate estimate saving 2.65 above
   marked fraction 0.22, this gives the effective cost
   `rho = 58 * (3.596893 + 0.338297753) + 33.052 + 9.583 = 270.876063674`.
6. Apply a common degree-64 Chebyshev correction to the free-row field
   at both interpolation endpoints. The four `LiftSq` certificates bound
   the corrected fields by exact polynomial squares with a bounded
   remainder. Both row caps decrease by 64/10⁶. `LiftLin` accounts for
   the changed intercept by integration over the 704 reference row cells;
   `LiftData` supplies the first corrected row estimates.
7. Localize the near logarithmic terms and the column polynomial on the
   **same** subintervals. For the regular nodes, `ColTaylor` exploits
   cancellation in `(1-x) log(1-x)` after degree six. For the inner nodes,
   `ColGrid` bounds `y log |y|` using a certified 513-point table and the
   interior maximum on the negative half. `ColBox` uses outward integer
   Horner bounds. `ColChecks` and `ChordComplete` assemble 384 central units
   and two end units. A degree-80 column change lowers the three caps by
   200, 194 and 198 millionths. A compensating row sequence leaves only a
   constant row correction of at most 15.68 millionths (`ColComp`).
8. Integrate the change over 628 column cells, bound the two quadratic
   terms and check the cubic interaction. Optimize the slope and target
   together: at a proposed exponent B, the test point `a = 53/(58 B)`
   cancels the slope in the payment inequality. Choose a supporting line
   to the unshifted quadratic near this point and round its coefficients
   outwards.
9. Recover radial interpolation slack with a degree-24 polynomial `g`.
   For each sign, `ChordShapeP` and `ChordShapeN` check convexity of
   `−(39/29) log(1+t²) − cl(2t−1) + g(±t)` on `[0,1]`, with `cl` the
   corresponding scaled Chebyshev cover. Thus the chord error need only
   pay for the radial blocks. `ChordCore` applies this to the original
   certified node values. If a whole segment fails, `walk` tests its
   midpoint with the original logarithm and block checker, then pays for
   two half spans. The block interpolation error on each is at most a
   quarter of the original one. `ChordFree` keeps the square witnesses.
   `ChordMove` realizes the nonconstant Chebyshev modes of `g` by another
   moment shift. This lowers both row caps by 57.48 millionths; `ChordLin`
   and `ChordDefs` account for the changed intercept and quadratic terms.
10. Represent the Clausen tail as a logarithmic moment of the geometric
    sine series (`Resolvent`, `LogMoment`, `KernelGain`). Use a disk bound
    near zero phase, a tangent bound for intermediate phases and the
    modulus bound for the far tail. `KernelCap` proves that for N ≥ 202
    the old kernel majorant may be multiplied by 21/25. `FastStream`
    and `FastPair` apply this to the direct potential on both signs,
    lowering each row cap by a further 3.5 millionths.
11. `ChordSlack`, `ChordOuter` and `ChordPoint` check the resulting sheets
    and the target increase `22704/100000000`, raising the decay rate by
    `0.76376256` to `55.452292661`. Combine this with the nonvanishing
    theorem and the arithmetic estimates. Payment holds at `25884658607/100000000`.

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
