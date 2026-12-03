# Lean formalization of the 32-edge unit-distance final grid

This package formalizes Rohan Arun’s 8×4 refinement of the final algebraic-grid step in the planar unit-distance argument. It uses 32 edges in the general case. The one-line case uses a separate 6×4 grid (24 edges), and the common-line case uses a separate 4×3 grid (12 edges). The score is the size of the general grid. [Race page](https://bigospeedrun.com/other/unit-distance-grid)

## Proof entry points

- [`no_rectangles_eight_four`](lean/CurveTransfer.lean#L392) proves the obstruction with the same input type as upstream `AlgebraicObstruction.no_rectangles`. It classifies the two dense loci and dispatches the plane, curve, and line cases from the input sequences.
- [`exists_labeled_joint_grid`](lean/UltraWitness.lean#L12) keeps the joint algebraic independence of the anchors and left points. The [plane–plane proof](lean/UltraWitness.lean#L173) extracts the 8×4 grid with that lemma and applies the [8×4 obstruction](lean/PlaneWitness.lean#L15). The [plane–curve](lean/CurveTransfer.lean#L144) and [curve–curve](lean/CurveTransfer.lean#L186) proofs likewise use the smaller grids in their line cases and 8×4 in the general cases.
- The development uses the upstream dense-edge, growth, number-field, and labeling inputs. The [label hypotheses](lean/OAI/Geometry/UnitDistances/Obstruction.lean#L479) cover nonzero labels, the distance identity, height growth, small rectangular height, and the circle exclusion. Generic-grid extraction, private valuations, Kummer theory and derivations are supplied by the pinned Lean library and adapted to the normalized grid in the proof.

The [top-level wrapper](lean/CurveTransfer.lean#L480) returns the contradiction together with the cardinality of `Fin 8 × Fin 4`. The explicit grid sizes can be seen in the branch proofs above. The wrapper is a local statement. Big O Speedrun currently has no trusted comparator declaration for this race. This package establishes the same 32-edge numerical bound already on the leaderboard and does not change the headline planar unit-distance exponent. [Statement review discussion](https://github.com/bigospeedrun/verifier/issues/140)

## Reproduce

Run the following in the project root with Lean 4.34.1 and its `lake` on `PATH`. The Lake manifest pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records its dependencies.

```sh
lake exe cache get
./check.sh
```

For an existing checkout with the pinned Mathlib cache, set `GRID_PACKAGES` to its `.lake/packages` directory and run `./check.sh`. If needed, set `GRID_LEAN_BIN` to the pinned toolchain’s `bin` directory.

The script builds the proof closure and runs [the axiom and type audit](lean/PartialAudit.lean). The root theorem and its wrapper depend only on `propext`, `Classical.choice`, and `Quot.sound`. The audit checks that the root proof has the upstream obstruction theorem’s type.

## Credits

- Rohan Arun wrote the 8×4 refinement and the separate line cases. [Pinned paper source](https://github.com/rohanarun/unit-distance-grid-refinement/tree/4e7b3af0a46a7127a57019a0ab6d76fa2b55fe2e)
- Hrishik Sai Bojnal formalized the earlier algebraic lemmas and identified the translation correction used here. The two Lean files from that work are unchanged, with the [original notice](lean/PR27-NOTICE.md) retained. [Earlier formalization](https://github.com/bigospeedrun/verifier/pull/27)
- OpenAI provided the original planar unit-distance argument and the upstream Lean library. The files under `lean/OAI/` are the imported source closure from commit `4eaee87548250b2682affda7d05d947c05554bae`. [Pinned upstream source](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean) · [Upstream license](lean/OAI-LICENSE)
- The integrated Lean development was prepared with Codex assistance.
