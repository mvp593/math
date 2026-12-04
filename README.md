# Lean proof of an improved Sidorenko residual estimate

For the 35-vertex, 66-edge Sidorenko counterexample, the sequential remainder satisfies $2R\le57d$. When $D\ge29$ and $d\ge1$, the residual exponent satisfies $-Dd+R\le-D+22$. In particular, $C=29$ works in the form $-Dd+R\le-D+C$ for $D\ge C$. The first even $D$ for this estimate is 30. [Race page](https://bigospeedrun.com/other/sidorenko)

## Proof

For an ordered choice of vectors on the admissible pairs, $R$ is $-2m$ plus the sum of the sequential residual terms, where $m$ is the number of active pairs. The defect $d$ counts one unit per single defect and two units per double defect. Arun's sequential count permits a fixed order on the active pairs. The new order puts the largest endpoint degree sums first and reorders the remaining pairs to reduce the largest charges. Lean checks that this order permutes the admissible pairs derived from the original cuts. [Pair order](Sidorenko/Graph.lean)

For a pair $e$ at zero-based position $i$, the earlier-slot cap on global rank is $2i+1$. Writing $s$ for the number of nondefective slots and $v_e$ for the original edge score, the proof uses the exact adjusted score $\min\{v_e,\max(0,v_e+2i+1-s)\}$. The branch-and-bound certificate checks the resulting arithmetic for $s\ge45$, and linear bounds cover the smaller cases. [Certificate](Sidorenko/Certificate.lean)

- [`placed_arun_remainder_identity`](Sidorenko/ResidualBridge.lean) reassembles Arun's remainder from the sequential terms.
- [`placed_residual_ratio_57_2`](Sidorenko/ResidualBridge.lean) gives $2R\le57d$.
- [`placed_nondirect_exponent_transfer_22`](Sidorenko/ResidualBridge.lean) gives $-Dd+R\le-D+22$ for $D\ge29$ and $d\ge1$. The certificate also proves the inequality $R\le29d-7$ for positive defect, which gives the transfer.
- [`placed_defect_profile_identity`](Sidorenko/ResidualBridge.lean) identifies $d$ with the sum of the local ranks minus twice the global rank.

The scope is the sequential rank and remainder calculation. Its use as an orbit-counting bound inherits the source argument’s reduction to these sequences, including the nondirectness-to-positive-defect implication, the Lagrangian and center counts, and normalization over basis choices. The package includes a separate finite-field basis-counting lemma. The count of complete orbit families and the dimension sufficient for the full counterexample remain outside this formalization. Big O Speedrun’s verifier currently has no trusted declaration for this residual-constant race. [Verifier](https://github.com/bigospeedrun/verifier)

## Reproduce

Use Lean `v4.37.0-rc1` with its `lean` and `lake` on `PATH`. The Lake manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
lake exe cache get
./check.sh
```

If the pinned Mathlib dependency cache already exists, point `SIDORENKO_PACKAGES` at its `.lake/packages` directory and run `./check.sh`. `SIDORENKO_TOOLCHAIN` optionally points to the pinned toolchain root. The script builds all proof modules and runs [the axiom audit](Audit.lean). The checked declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The pinned build emits linter and deprecation warnings.

## Credits

- floration’s $C=33$ argument supplies the rank, reverse-counting, and branch-and-bound refinements. [Pinned source](https://github.com/floration/bigOspeedrunning/tree/981438ee549e4568d16d54d74dbd93ab057b8207/sidorenko)
- Rohan Arun’s $C=189$ argument supplies the type-sequence counting framework and remainder formula. [Pinned source](https://github.com/rohanarun/sidorenko-template-refinements/tree/5ca68cb81cfcd7f1b32102b93e186b2b51d5e2f8)
- OpenAI’s original preprint supplies the counterexample graph and cuts. [Pinned paper](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf)
- The Lean formalization and the new bounds were developed with AI assistance.
