# Catalan irrationality exponent 267.68

This package proves `Race.bound : BigOSpeedrun.Catalan.Bound (26768/100)`, i.e. the
irrationality measure of Catalan's constant is at most 267.68, improving the previous
published bound 267.82628085.

## Improvement over 267.82628085

The payment gate is `rho = 58*costC + psi` with `psi = log(columnCap) + 8263/250`
rounded up, and the exponent is limited by the clause
`d0 + 4*d0*delta*kappa < eta*kappa` (kappa = B/rho). The previous `columnCap`
(= 2^22*13/16) came from a 128-cell rational certificate for the shifted-column
contour bound on the circle |z| = 7/8. Refining that certificate to 512 cosine cells
(and the matching cell index) lowers the certified cap to `columnCap = 2900000`
(log = 14.8802...), hence `psi = 47934/1000` and `rho = 138099487/500000`, which
certifies B = 267.68. The segment certificate is unaffected (much smaller values).
No other proof step changes.

## Build

Pinned: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake build
```

`#print axioms Race.bound` reports only `propext`, `Classical.choice`, `Quot.sound`,
and the pre-existing `native_decide` axiom for the finite cell certificates
(`ShiftedContour.cells` / `unitIntCells`), as in the previous published proof.

## Attribution

Max Petersen (@mvp593), building on the previous published proof of 267.82628085 in
this repository. See NOTICE and the upstream PORTING notes in the repository history.
