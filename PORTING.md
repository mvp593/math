# Catalan exponent 269.78163755: Lean 4.34.1 port

This project proves the Big O Speedrun target
`Race.bound : BigOSpeedrun.Catalan.Bound (5395632751 / 20000000)`.

## Pinned versions

- Lean: `leanprover/lean4:v4.34.1` (`lean-toolchain`)
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lakefile.toml` and `lake-manifest.json`)

Build from this directory with:

```sh
lake build +Submission:olean
```

The successful full build reports 5,095 jobs and `Race.bound` uses only
`propext`, `Classical.choice`, and `Quot.sound`.

## Port adjustments

The proof statements and certificate data are unchanged. The port updates Lean/Mathlib API details for this pin, including strong-induction case labels, `padicValNat` valuation names, matrix rank simplification, polynomial coefficient lemmas, and renamed finite-sum lemmas. The improved ledger and exponent remain the same as the Lean 4.37 source.
