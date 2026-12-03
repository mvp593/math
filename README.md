# Lean formalization of the 32-edge unit-distance final grid

This package formalizes Rohan Arun’s 8×4 refinement of the final algebraic-grid step in the planar unit-distance argument. It uses 32 edges in the general case. The one-line case uses a separate 6×4 grid (24 edges), and the common-line case uses a separate 4×3 grid (12 edges). The score is the size of the general grid. [Race page](https://bigospeedrun.com/other/unit-distance-grid)

## Scored theorem

[TrustedStatement.lean](lean/TrustedStatement.lean) proposes `GridRefinement.Bound v`. It chooses grid dimensions `n` and `m` and requires both an edge count of at most `v` and the final algebraic obstruction on those same `Fin n × Fin m` indexed edges. The obstruction says that if the positions are generic and each transcendental label satisfies its distance equation, the labels cannot satisfy all the rectangle relations. [GridObstruction.lean](lean/GridObstruction.lean) proves `Race.bound : GridRefinement.Bound 32` with an 8×4 selection.

The proof uses the pinned Lean library for upstream genericity, private valuations, Kummer theory, and derivations. The [sequence-level transfer](lean/CurveTransfer.lean) classifies the loci and uses [joint grid extraction](lean/UltraWitness.lean) to connect the input sequences to the finite algebraic arguments. The verifier route is pending statement review. [Previous review](https://github.com/bigospeedrun/verifier/issues/243#issuecomment-7372426043)

## Controls

- [`grid_hypotheses_satisfiable`](lean/GridNonvacuity.lean) constructs a single algebraically closed field with 24 jointly independent position coordinates and 32 transcendental labels satisfying all the individual distance equations.
- [`pointwise_residual_symmetry`](lean/GridControls.lean) classifies the universal pointwise transformations at fixed positions that multiply each residual by a common nonzero scalar. They consist of a common scale, two translations, an infinitesimal rotation, and a common log shift.
- [`sharp_four_anchor_budget`](lean/GridMinimum.lean) exhibits generic anchor data that require seven additional field generators under those gauges, even allowing algebraic extensions. The same module proves that genericity can fail at equality in the counting argument and that the first three Cramer equations alone are always soluble when the matrix is invertible. `not_bound_thirty_one` refutes a 31-edge bound for these rank-two method conditions.

## Reproduce

Run the following in the project root with Lean 4.34.1 and its `lake` on `PATH`. The Lake manifest pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records its dependencies.

```sh
lake exe cache get
./check.sh
```

For an existing checkout with the pinned Mathlib cache, set `GRID_PACKAGES` to its `.lake/packages` directory and run `./check.sh`. If needed, set `GRID_LEAN_BIN` to the pinned toolchain’s `bin` directory.

The script builds the proof closure and runs [the axiom and type audit](lean/PartialAudit.lean). The scored theorem and both controls depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Credits

- Rohan Arun wrote the 8×4 refinement and the separate line cases. [Pinned paper source](https://github.com/rohanarun/unit-distance-grid-refinement/tree/4e7b3af0a46a7127a57019a0ab6d76fa2b55fe2e)
- Hrishik Sai Bojnal formalized the earlier algebraic lemmas and identified the translation correction used here. The two Lean files from that work are unchanged, with the [original notice](lean/PR27-NOTICE.md) retained. [Earlier formalization](https://github.com/bigospeedrun/verifier/pull/27)
- OpenAI provided the original planar unit-distance argument and the upstream Lean library. The files under `lean/OAI/` are the imported source closure from commit `4eaee87548250b2682affda7d05d947c05554bae`. [Pinned upstream source](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean) · [Upstream license](lean/OAI-LICENSE)
- The integrated Lean development was prepared with Codex assistance.
