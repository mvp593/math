# Unit-distance final-grid obstruction: 30 edges

`Submission.lean` proves `Race.bound : GridRefinement.Bound 30` using a `6 × 5` grid. The verifier statement in `Submission/UnitDistanceStatement.lean` is unchanged. The proof uses only `propext`, `Classical.choice`, and `Quot.sound`.

The proof uses the spanning-tree construction in [Rohan Arun's PR #3](https://github.com/rohanarun/unit-distance-grid-refinement/pull/3). The tree complement preserves the kernel of the bar equations. Square independence of the distance radicands then separates the rigidity columns from the radical-weighted incidence columns, which contradicts the logarithmic derivatives of rectangular labels.

Build with `lake build` using the pinned Lean and Mathlib versions. The root module prints the axiom audit for `Race.bound`.
