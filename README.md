# Simple Critical-Line Zeros of the Riemann Zeta Function at Proportion 19/27

Unconditional Lean 4 formalization of the cumulative lower bound at proportion **`19/27` (`0.70370…`)** for simple zeros of the Riemann zeta function on the critical line, using the exact counting definitions (`Ncount`, `N0simple`) from the [Big O Speedrun `critical-line-zeros` challenge](https://bigospeedrun.com/):

```lean
theorem simple_zeta_zeros_19_27_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((19 : ℝ) / 27 - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ)
```

## Overview

The proof combines two verified components on the pinned Lean `4.33.0-rc2` / Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` environment:

1. **Conditional 19/27 bound (`Submission/BHBFull.lean`, `Submission/BHBLeaderboard.lean`)**: Formalizes the Bui–Heath-Brown (2013) conditional result (`RH → liminf N₀ˢ(T)/N(T) ≥ 19/27`) and adapts its counting functions to the exact `ChallengeDeps` definitions (`Ncount`, `N0simple`).
2. **Riemann Hypothesis (`Submission/GRH/Main.lean`)**: A source backport to Lean `4.33.0-rc2` / Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` of the compact edition of Levent Alpöge's Lean formalization of GRH (`riemannHypothesis : RiemannHypothesis`).
3. **Final unconditional theorem (`Submission.lean`)**: Discharges the `RiemannHypothesis` hypothesis in `simple_zeta_zeros_19_27_cumulative_of_RH` using `riemannHypothesis` and prints the kernel axioms for both `riemannHypothesis` and `simple_zeta_zeros_19_27_cumulative`.

## Package layout

- `ChallengeDeps.lean` — trusted challenge definitions, kept unchanged at the package root and built as a separate library.
- `Submission.lean` — the final unconditional theorem; this is the default build target.
- `Submission/BHBFull.lean`, `Submission/BHBLeaderboard.lean` — the Bui–Heath-Brown development and its adapter to the challenge definitions.
- `Submission/Zeta23/` — the vendored `zeta23` development providing the analytic and counting infrastructure.
- `Submission/GRH/` — the compact GRH proof, built as its own library with the larger stack and heartbeat budget it requires.

## Verification

Pins:
- Lean toolchain: `leanprover/lean4:v4.33.0-rc2`
- Mathlib: `51e6992efd06126df61a496bebf8f49482a4e129` (matching `profiles/zeta23-lake-manifest.json`)

```sh
lake exe cache get
lake build Submission
```

Both `riemannHypothesis` and `simple_zeta_zeros_19_27_cumulative` depend only on the standard Lean axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Attribution

- `ChallengeDeps.lean` and the `Submission/Zeta23/` library modules are taken from the pinned `formal-math` (`zeta23`) formalization (Apache-2.0).
- `Submission/BHBFull.lean` is adapted from `josusanmartin/riemann`, the Riemann.fail Bui–Heath-Brown 19/27 conditional proof under RH (MIT).
- `Submission/GRH/` is a Lean `4.33.0-rc2` compatibility port of the compact edition of Levent Alpöge's Lean proof of GRH (Apache-2.0).
- See [NOTICE](NOTICE) for the complete per-part copyright, authorship, and license notices, and [LICENSE](LICENSE) for the Apache-2.0 text.