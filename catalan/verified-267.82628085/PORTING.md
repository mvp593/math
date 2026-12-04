# Catalan exponent 267.82628085 on Lean 4.34.1

This project proves the Big O Speedrun target
`Race.bound : BigOSpeedrun.Catalan.Bound (26782628085 / 100000000)`.

## Pinned versions

- Lean: `leanprover/lean4:v4.34.1` (`lean-toolchain`)
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml` and `lake-manifest.json`)

Build from this directory with:

```sh
lake build +Submission:olean
```

The build prints the axioms of `Race.bound`. They are
`propext`, `Classical.choice`, and `Quot.sound`.

## Port adjustments

The port updates Lean/Mathlib API details for this pin, including strong-induction case labels, `padicValNat` valuation names, matrix rank simplification, polynomial coefficient lemmas, and renamed finite-sum lemmas. The endpoint proof uses a relative error of 10⁻¹³ in the eventual prime number theorem estimate. This sharpens the payment inequality and lowers the verified exponent from 269.78163755 to 269.78133427.

## Shifted determinant columns

The proof changes column k from the monomial `s^k` to
`s^k (1 - s/4)^(n-1-k)`. The basis change has determinant one, so the
same determinant polynomial retains its arithmetic and nonvanishing proofs.

In the minor estimate, substituting `y = s/(1 - s/4)` bounds the columns
together. In the keyhole estimate, summing the coefficients of each shifted
column first produces the factor `(z - 1/4)^(n-1-k)`. The new contour has
radius 7/8. Lean checks rational upper bounds on 128 cells of the circle and
on both real segments. This gives a column cost of 48.094 and an exponent
of 267.82628085.
