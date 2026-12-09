# Catalan irrationality exponent 267.59

This package proves `Race.bound : BigOSpeedrun.Catalan.Bound (26759/100)`, i.e. the
irrationality measure of Catalan's constant is at most 267.59.

## Improvement over 267.64

`rho = 58*costC + psi`, `psi = log(columnCap) + 8263/250` rounded up, limited by the
packet clause `d0 + 4*d0*delta*kappa < eta*kappa`. Changing the keyhole radius from
7/8 to the dyadic 225/256 (near the certificate optimum where the two worst cells
cross) lowers the certified cap to `columnCap = 2650000` (log 14.790070...; exact
certificate requirement 2620748.15), hence `psi = 47844/1000`, certifying 267.59.
The integer-clearing denominator stays 2^80 (`distNum` numerator
`50625*2^64 + a^2 - 225*a*(i-1024)*2^23`); the RHS becomes
`2650000^4 * 225^192 * 2^17290`.

Both finite certificates are kernel-checked (`decide +kernel`) in separate chunked
modules (`CellIntCert.lean`: 2048 cells in 4x512 blocks; `UnitIntCert.lean`: 512
cells in 2x256 blocks; definitions in `ShiftedContourDefs.lean`), each Lean process
checking one certificate (peak RSS ~7 GiB for the largest module).

## Build and axioms

Pinned: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake build
```

`#print axioms Race.bound` reports only `propext`, `Classical.choice`, `Quot.sound`.

## Attribution

Max Petersen (@mvp593), building on previous published proofs in this repository. See NOTICE.
