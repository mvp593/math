# Catalan irrationality exponent 267.58

This package proves `Race.bound : BigOSpeedrun.Catalan.Bound (13379/50)`, i.e. the
irrationality measure of Catalan's constant is at most 267.58.

## Improvement over 267.59

Refining the shifted-column contour certificate at keyhole radius 225/256 from 2048
to 4096 cosine cells lowers the certified cap to `columnCap = 2610000`
(log 14.774861...; exact requirement 2603444.5), hence `psi = 47828/1000` and
267.58 = 13379/50. Integer clearing stays at denominator 2^80
(`distNum = 50625*2^64 + a^2 - 225*a*(i-2048)*2^22`).

Both finite certificates are kernel-checked (`decide +kernel`) in separate chunked
modules (`CellIntCert.lean` + `CellIntCert2.lean`: 4096 cells in 4x512 blocks each;
`UnitIntCert.lean`: 512 cells in 2x256 blocks; definitions in
`ShiftedContourDefs.lean`), each Lean process checking one certificate.

## Build and axioms

Pinned: Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake build
```

`#print axioms Race.bound` reports only `propext`, `Classical.choice`, `Quot.sound`.

## Attribution

Max Petersen (@mvp593), building on previous published proofs in this repository. See NOTICE.
