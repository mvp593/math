# Lean proof of the Sidorenko residual bound at 28

For the 35-vertex, 66-edge Sidorenko counterexample, the sequential remainder satisfies $R\le28d$. For positive defect, the residual exponent satisfies $-Dd+R\le-D+24$ at $D\ge28$ (the combined model, which lets the positional cap at a pair subtract the double defects already placed on earlier pairs, the refinement $R\le28d-4$; the last two pairs are ordered $(6,7)$ before $(5,7)$), $-Dd+R\le-D+17$ at $D\ge29$ (from the refinement $R\le29d-12$), and $-Dd+R\le-D+17$ at $D\ge30$ (from the offset refinement $R\le30d-13$). Thus the same-constant formulation $-Dd+R\le-D+C$ for $D\ge C$ improves from $C=29$ to $C=28$. The first even $D$ for this counting step is 28. [Race page](https://bigospeedrun.com/other/sidorenko)

## Proof

For an ordered choice of vectors on the admissible pairs, $R$ is $-2m$ plus the sum of the sequential residual terms, where $m$ is the number of active pairs. The defect $d$ counts one unit per single defect and two units per double defect. Arun's sequential count permits a fixed order on the active pairs. The order puts the highest-degree pairs first and arranges the later pairs to limit their placement charges. Lean checks that this order permutes the admissible pairs derived from the original cuts. [Pair order](Sidorenko/Graph.lean)

A pair at position $i$, starting from zero, has $2i$ slots on earlier pairs. A single defect sends outgoing weight through the endpoint where its local rank grows. The other endpoint has prior rank at most $2i+1$, which reduces the maximum single-defect charge to 18.

For a pair with exactly one double-defect slot, the budget allows one unit for the other slot on that pair. If both slots are double defects, the other slot adds no global rank and contributes no extra weight in the reverse count. With $q$ nondefective slots and original edge score $v_e$, the resulting adjusted edge score is $\min\{v_e,\max(0,v_e+2i-q)\}$. Branch-and-bound certifies the arithmetic for $q\ge43$. Linear bounds cover smaller $q$. [Certificate](Sidorenko/Certificate.lean)

- [`placed_arun_remainder_identity`](Sidorenko/ResidualBridge.lean) expresses Arun's remainder in terms of the sequential ranks.
- [`placed_residual_constant_28`](Sidorenko/ResidualBridge.lean) proves $R\le28d$.
- [`placed_nondirect_exponent_transfer_24`](Sidorenko/ResidualBridge.lean) proves $-Dd+R\le-D+24$ for $D\ge28$ and $d\ge1$, via $R\le28d-4$ (`exponent_transfer_26` also gives the weaker $-D+26$ corollary). (`combined_arithmetic` in [Certificate](Sidorenko/Certificate.lean), with its own branch-and-bound checker for the combined value $\min\{v_e,\max(0,v_e+2i-p-q)\}$ where $p$ is the number of double defects on earlier pairs).
- [`placed_nondirect_exponent_transfer_27`](Sidorenko/ResidualBridge.lean) proves $-Dd+R\le-D+27$ for $D\ge28$ and $d\ge1$.
- [`placed_nondirect_exponent_transfer_29_17`](Sidorenko/ResidualBridge.lean) proves $-Dd+R\le-D+17$ for $D\ge29$ and $d\ge1$, via $R\le29d-12$ (`combined_arithmetic` in [Certificate](Sidorenko/Certificate.lean); the weaker `-D+20` corollary `placed_nondirect_exponent_transfer_20` is retained).
- [`placed_nondirect_exponent_transfer_17`](Sidorenko/ResidualBridge.lean) proves $-Dd+R\le-D+17$ for $D\ge30$ and $d\ge1$, via $R\le30d-13$ (`positional_arithmetic30` in [Certificate](Sidorenko/Certificate.lean), with its own branch-and-bound budget).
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
- 