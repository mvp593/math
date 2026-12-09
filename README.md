# Catalan irrationality exponent 267.56

This package proves `Race.bound : BigOSpeedrun.Catalan.Bound (6689/25)`, i.e. the
irrationality measure of Catalan's constant is at most 267.56.

## Improvement over 267.58

Changing the keyhole radius from 225/256 to the literal optimum 22/25, at 4096
cosine cells, lowers the certified cap to `columnCap = 2580000`
(log 14.76205...; exact requirement 2573267.2), hence `psi = 47816/1000` and
267.56 = 6689/25. Integer clearing uses denominator 625*2^80
(`distNum = 484*2^80 + 625*a^2 - 1100*a*(i-2048)*2^29`); the integer RHS is
`2580000^4 * 22^192 * 5^552 * 2^18826`.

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
