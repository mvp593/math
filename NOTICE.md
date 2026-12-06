# Attribution and License Notices

This package is distributed under the Apache License, Version 2.0 (see `LICENSE`).

It incorporates and adapts the following upstream Lean 4 developments:

1. **`ChallengeDeps.lean` and `Zeta23/`**:
   From the pinned `formal-math` `zeta23` development (commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`), licensed under the Apache License, Version 2.0.
2. **`BHBFull.lean`**:
   Adapted from the `josusanmartin/riemann` formalization of Bui–Heath-Brown (2013), "On simple zeros of the Riemann zeta-function", *Bull. Lond. Math. Soc.* 45 (2013), 953–961.
3. **`grh/`**:
   A Lean `4.33.0-rc2` / Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` source port of the compact edition of Levent Alpöge's Lean 4 proof of the Generalized Riemann Hypothesis, licensed under the Apache License, Version 2.0.
4. **Lean 4 and Mathlib**:
   Depends on Lean 4 (`v4.33.0-rc2`) and Mathlib (`51e6992efd06126df61a496bebf8f49482a4e129`) and its dependencies as pinned in `lake-manifest.json` (Apache-2.0; `Cli` under MIT).
