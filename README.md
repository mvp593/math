# Lean proof of the Sidorenko residual estimate at 31

This package proves a sequential-rank bound of $C=31$ for the nondirect residual in the 35-vertex, 66-edge Sidorenko counterexample. It builds on floration’s $C=33$ argument and uses the same 28 admissible pairs, cuts, and placement order. [Race page](https://bigospeedrun.com/other/sidorenko)

## What Lean proves

For an ordered choice of vectors on the admissible pairs, the proof computes each term from the global and local spans of the vectors already placed. If $m$ pairs are active, the remainder $R$ is $-2m$ plus the sum of the sequential residual terms. The defect $d$ counts one unit per single defect and two per double defect.

- [`placed_arun_remainder_identity`](Sidorenko/ResidualBridge.lean) splits the remainder into the nondefective intersection-rank terms and the defective terms from Arun’s formula.
- [`placed_residual_constant_31`](Sidorenko/ResidualBridge.lean) gives $R \le 31d$. It combines the reverse-counting bounds with a cap on global rank from the number of slots before the defective vector. The cap reduces the score for early pairs. The [branch-and-bound checker](Sidorenko/Certificate.lean) certifies the cases with at least 48 nondefective slots, and linear bounds cover the other cases.
- [`placed_nondirect_exponent_transfer_31`](Sidorenko/ResidualBridge.lean) gives $-Dd+R\le -D+31$ whenever $D\ge31$ and $d\ge1$. This estimate applies to even $D$ starting at 32.
- [`placed_defect_profile_identity`](Sidorenko/ResidualBridge.lean) identifies $d$ with the sum of the local ranks minus twice the global rank.

The earlier $C=33$ declarations and the witness attaining $131/4$ in the original arithmetic relaxation are included.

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
- The Lean formalization and the improvement to 31 were developed with AI assistance.
