# Catalan's constant: irrationality measure bound 267.47

This package proves `Race.bound` for Catalan's constant `G` (Beta(2)):
there are only finitely many rationals `a/b` with `|G - a/b| < b^(-267.47)`.
In the BigoSpeedrun form the bound literal is `26747/100`.

## Method

The proof follows the design-C route (GP §9 design): a parametric
`CapSource` (signed gas with angular/moment/radial data) is certified by
kernel-checked ball arithmetic at precision `2^1600`; the T4 cover
(pieces 1/2 plus the physical window on `[0, 51/500]` with 64 cells)
bounds the relevant quadratic forms by integer `checkZ` certificates.
The intercept cap is `2366991/10^6`, obtained from the positive/negative
gas energies in `GasEnergyHi.hi_final` (truncation order KK=285 of the
auxiliary series).  The cost constant is
`costC = 3596893/10^6 + 33710/10^5`, and with the contour weight
`psi = 47816/1000` the exponent is
`rho = 58*costC + psi`, giving the payment inequality at `B = 26747/100`.

## Attribution

Based on the design-C formalization by Max Petersen (@mvp593) and the
upstream CatalanMeasure development.  Released under Apache-2.0; see
`LICENSE` and `NOTICE`.
