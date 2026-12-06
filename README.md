# Simple Critical-Line Zeros of the Riemann Zeta Function at Proportion 19/27

Unconditional Lean 4 formalization of the cumulative lower bound at proportion **`19/27` (`0.70370…`)** for simple zeros of the Riemann zeta function on the critical line, using the exact counting definitions (`Ncount`, `N0simple`) from the [Big O Speedrun `critical-line-zeros` challenge](https://bigospeedrun.com/):

```lean
theorem simple_zeta_zeros_19_27_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((19 : ℝ) / 27 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ)
```

## Overview

The proof combines two verified components on the pinned Lean `4.33.0-rc2` / Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` environment:

1. **Conditional 19/27 bound (`BHBFull.lean`, `BHBLeaderboard.lean`)**: Formalizes the Bui–Heath-Brown (2013) conditional result (`RH → liminf N₀ˢ(T)/N(T) ≥ 19/27`) and adapts its counting functions to the exact `ChallengeDeps` definitions (`Ncount`, `N0simple`).
2. **Riemann Hypothesis (`grh/Main.lean`)**: A source backport to Lean `4.33.0-rc2` / Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` of the compact edition of Levent Alpöge's Lean formalization of GRH (`riemannHypothesis : RiemannHypothesis`).
3. **Final unconditional theorem (`Submission.lean`)**: Discharges the `RiemannHypothesis` hypothesis in `simple_zeta_zeros_19_27_cumulative_of_RH` using `riemannHypothesis` and prints the kernel axioms for both `riemannHypothesis` and `simple_zeta_zeros_19_27_cumulative`.

## Verification

Pins:
- Lean toolchain: `leanprover/lean4:v4.33.0-rc2`
- Mathlib: `51e6992efd06126df61a496bebf8f49482a4e129` (matching `profiles/zeta23-lake-manifest.json`)

```sh
lake exe cache get
lake build
```

Both `riemannHypothesis` and `simple_zeta_zeros_19_27_cumulative` depend only on the standard Lean axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Attribution

- `ChallengeDeps.lean` and the `Zeta23/` library modules are taken from the pinned `formal-math` (`zeta23`) formalization (Apache-2.0).
- `BHBFull.lean` is adapted from `josusanmartin/riemann` (Bui–Heath-Brown 19/27 conditional proof under RH).
- `grh/` is a Lean `4.33.0-rc2` compatibility port of the compact edition of Levent Alpöge's Lean proof of GRH (Apache-2.0).
- See [NOTICE.md](NOTICE.md) and [LICENSE](LICENSE) for full license and attribution notices.
