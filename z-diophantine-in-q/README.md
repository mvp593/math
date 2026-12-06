# The explicit v45 quartic for integers in the rationals — partial formalization

This Lean 4 package formalizes José Brox’s exact v45 polynomial at `N = 9682`. It checks total degree 4, 257 variables including the input, 3679 monomials, and maximum absolute coefficient `149^19366` (`Quartic.P_exact_profile`). It checks the reduction to the exact quadratic row system and much of the completeness and soundness argument.

**This is not an unconditional proof that the quartic defines the integers.** The exported equivalence `Quartic.P_defines_integers_of_allContactInputs_and_belyi` has three explicit mathematical premises:

1. `SourceRowsCompleteBeforeContactInput`: simultaneous rational witnesses for the remaining 139 indexed rows plus the stated contact, chart, trace and pole conditions. In particular, an analytic simultaneous-prime existence result and matching elliptic data are not discharged.
2. `sourceSquarefreePoleRealizationResidual`: global rational realization for the prepared poles. The local criteria proved in this package do not supply the global elliptic points.
3. `sourceModularUnitFiberBelyiInput (210 ^ 300)`: the modular realization, covering data and geometric height input for the contact bound. The finite constant comparison and the deductions from this input are checked.

`Submission.lean` prints the exact theorem and the transitive axioms of the featured results. The expected axiom set is contained in `propext`, `Classical.choice`, and `Quot.sound`; this does not remove the theorem’s explicit premises. This package does not claim an unconditional leaderboard result.

## Reproduce

With Elan, Git and Bash installed, from the package directory run:

```sh
bash prepare-upstream.sh
lake exe cache get
lake build
lake env lean Submission.lean
```

The first command fetches a pinned source revision of the upstream elliptic-curve proof, applies the included Lean compatibility patches, and extracts only the required imports. Those upstream files are not redistributed in this package. Mathlib is pinned by the Lake manifest. The certificate checks can take several minutes on a cold build.

## Attribution

The construction is José Brox’s [v45 quartic](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/4cf8ffa2cd63bbd5e6a43ab93822bf3e1db6fb1a/papers/quartic/quartic257_20261116_v45.tex); encoded coefficient and row data come from the same pinned repository. The elliptic-curve proof dependencies come from [Elliot Glazer and contributors’ development](https://github.com/elliotglazer/diophantine-z-q/tree/ebc772961adcfd9f0df0dbc5af719f7d3fa4860a). The formalization uses Lean and Mathlib. See `NOTICE` for licensing and attribution details.
