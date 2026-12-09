# Catalan irrationality exponent 267.64

This package proves `Race.bound : BigOSpeedrun.Catalan.Bound (6691/25)`, i.e. the
irrationality measure of Catalan's constant is at most 267.64.

## Improvement over 267.82628085

`rho = 58*costC + psi`, `psi = log(columnCap) + 8263/250` rounded up, limited by the
packet clause `d0 + 4*d0*delta*kappa < eta*kappa`. Refining the shifted-column
contour certificate in `ShiftedContour.lean` from 128 to 2048 cosine cells lowers
`columnCap` to 2780000 (log 14.837961...), hence `psi = 47892/1000`, certifying
267.64 = 6691/25. Both finite certificates (circle cells and unitIntCells) are
integer-clearing forms checked by `decide +kernel`.

## Build and axioms

Pinned: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake build
```

`#print axioms Race.bound` reports only `propext`, `Classical.choice`, `Quot.sound`
(no `native_decide` axiom; both cell certificates are kernel-checked).

## Attribution

Max Petersen (@mvp593), building on previous published proofs in this repository. See NOTICE.
