# Formalized Mathematical Bounds & Lean 4 Proofs

A collection of machine-checked Lean 4 proofs and quantitative refinements across Ramsey theory, number theory, algorithms, extremal combinatorics, and mathematical games. Every Lean proof is checked against standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit statements, prior-work attribution, and self-contained reproduction instructions.

## Overview

| Problem | Proved Bound | Status | Package |
| --- | --- | --- | --- |
| **Van der Waerden numbers** | $W_r(k) > k^{(1/9)\,k\lfloor \log_2 r\rfloor}$ uniformly in $r \ge 2$ | Lean 4.34.1 verified | [van-der-waerden](van-der-waerden/README.md) |
| **Primitive-root primes** | $\ge c_b\, x / \log x$ primes in $(x, 2x)$ (optimal exponent $1$) | Lean 4 verified | [primitive-roots](primitive-roots/README.md) |
| **Catalan's constant** | Irrationality exponent $\mu(G) \le 267.82628085$ | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843) | [catalan](catalan/verified-267.82628085/PORTING.md) |
| **Deterministic 3SUM** | $O(n^{1.9202794081847461})$ word-RAM time | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358) | [3sum](3sum/README.md) |
| **Snaky on $\mathbb{Z}^2$** | Maker wins in $18$ moves on the infinite square lattice | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813) | [snaky](snaky/README.md) |
| **Planar unit-distance grid** | $32$-edge ($8 \times 4$) final algebraic obstruction | Lean 4 verified | [unit-distance-grid](unit-distance-grid/README.md) |
| **One-sample matroid prophet** | $\mathbb{E}[R] \ge 5.115345475 \times 10^{-10}\,\mathbb{E}[\mathrm{OPT}]$ | Lean 4 verified | [matroid-prophet](matroid-prophet/README.md) |
| **Sidorenko counterexample** | Residual bound $R \le 28d$ ($C = 28$ on $35$ vertices) | Lean 4 verified | [sidorenko](sidorenko/README.md) |
| **Deterministic factoring** | $2^{b^{2/3+\varepsilon}}$ TM2 steps for `Nat.minFac` | Lean 4 verified | [integer-factoring](integer-factoring/README.md) |
| **Busy Beaver / ZFC** | $N_{\mathrm{ZFC}} \le 191$ (`ZF191`) | Lean 4 kernel certificates | [busy-beaver-zfc](busy-beaver-zfc/zf191/README.md) |

---

## Results by Area

### Combinatorics & Ramsey Theory

- **Uniform van der Waerden lower bound at $c = 1/9$.** Proves that there exists a single threshold $K$ such that for all $k \ge K$ and all $r \ge 2$,
  $$W_r(k) > k^{(1/9)\,k\lfloor \log_2 r\rfloor}.$$
  The formalization combines a start-free digit-rank certificate count and rank-stratified probability bound over a shared descriptor family with a sharp outer-coloring balance theorem, then transfers the cyclic witness uniformly across all color counts. [Proof package](van-der-waerden/README.md)
- **32-edge final grid for the planar unit-distance argument.** Formalizes Rohan Arun's $8 \times 4$ algebraic obstruction in the general case, alongside $6 \times 4$ ($24$-edge) and $4 \times 3$ ($12$-edge) obstructions for the one-line and common-line loci. [Proof and credits](unit-distance-grid/README.md) · [Lean proof](unit-distance-grid/lean/GridObstruction.lean)
- **Tighter residual bound in the 35-vertex Sidorenko construction.** A reordered sequential rank and remainder calculation proves $R \le 28d$, lowering the same-constant bound from $C = 29$ to $C = 28$, and yields $-Dd + R \le -D + 20$ for $D \ge 29$ and positive defect $d$. [Theorem scope and credits](sidorenko/README.md) · [Lean proof](sidorenko/Sidorenko/ResidualBridge.lean)

### Number Theory & Diophantine Approximation

- **Primitive-root primes at the optimal exponent.** For every integer base $b \ne -1$ that is not a perfect square, every sufficiently large dyadic interval $(x, 2x)$ contains at least $c_b\,x / \log x$ primes for which $b$ is a primitive root ($c_b > 0$). A companion control theorem rules out every exponent strictly below $1$ in the scored formulation. [Proof and credits](primitive-roots/README.md) · [Exact statement and proof](primitive-roots/Submission.lean)
- **Catalan's constant irrationality exponent $\le 267.82628085$.** A determinant-preserving change of basis together with a sharpened contour estimate improves the upper bound on $\mu(G)$. [Proof package](catalan/verified-267.82628085/PORTING.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843)

### Algorithms & Complexity

- **Deterministic 3SUM in $O(n^{1.9202794081847461})$ word-RAM time.** Sharpens the weighted bank and query estimates and carries the resulting margins through the full deterministic solver analysis. [Proof package](3sum/README.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358)
- **One-sample matroid prophet inequality.** For any finite matroid, guarantees an explicit exact rational fraction $\approx 5.1153454753037623621 \times 10^{-10}$ of $\mathbb{E}[\mathrm{OPT}]$ (a $0.00801\%$ improvement over the prior leaderboard ratio) using $47n + 27$ independent fair bits, even against an adaptive arrival order depending on values, samples, and random seed. [Proof and exact fraction](matroid-prophet/README.md) · [Fair-bit theorem](matroid-prophet/TightCorner/ChenFixedVector.lean)
- **Deterministic least-factor Turing machine.** Constructs a single finite-alphabet TM2 machine computing `Nat.minFac` on binary inputs in at most $2^{b^{2/3+\varepsilon}}$ steps for every $\varepsilon > 0$ and all sufficiently large bit lengths $b$. [Proof and dependencies](integer-factoring/README.md) · [Lean theorem](integer-factoring/Submission.lean)

### Games & Logic

- **Snaky in 18 Maker moves on $\mathbb{Z}^2$.** Verifies $1{,}973$ kernel-checked strategy cards (`decide +kernel`) and proves soundness against arbitrary Breaker replies anywhere on the infinite square lattice, including outside the card-generation region. [Strategy and proof](snaky/README.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)
- **Busy Beaver independence from ZFC ($N_{\mathrm{ZFC}} \le 191$).** `ZF191` removes one state from James Chang's `ZF192`; Lean checks the startup and machine simulation certificates, accompanied by the mathematical argument connecting the machine to ZFC independence under arithmetic soundness. [Machine and proof](busy-beaver-zfc/zf191/README.md) · [Startup theorem](busy-beaver-zfc/zf191/kernel/BlankFrame.lean)

---

## Reusable Lemmas & Certificates

- **Bombieri–Vinogradov source and prime-splitting estimates.** `archived_bombieri_vinogradov_source` supplies the prime-distribution estimate for the primitive-root sieve; `prop_splitting_le_x` handles prime moduli $q \le x$. [Distribution estimate](primitive-roots/xu-port/BVArchiveSource.lean) · [Splitting estimate](primitive-roots/review-sources/ArtinPrimitiveRoots/Splitting.lean)
- **Primitive-root optimality and square-base obstruction.** `not_bound_of_lt_one` rules out any smaller logarithmic exponent via Chebyshev's upper bound; `no_dyadic_bound_for_four` rules out a positive lower bound for base $4$. [Lean proofs](primitive-roots/SubmissionControls.lean)
- **Finite-field basis counting with subspace avoidance.** Over $\mathbb{F}_q$, `genericPairs_card` proves a lower bound of $(q^2 - 4q)(q^2 - q)$ for ordered bases of a $2$-dimensional space whose first vector avoids three prescribed proper subspaces. [Lean proof](sidorenko/Sidorenko/GenericBasis.lean)
- **Exact Sidorenko defect and remainder identities.** `placed_defect_profile_identity` and `placed_arun_remainder_identity` express the defect and remainder directly in terms of local and global ranks. [Lean proofs](sidorenko/Sidorenko/ResidualBridge.lean)
- **Unit-distance grid nonvacuity and one-sided limits.** `grid_hypotheses_satisfiable` builds a model satisfying the individual distance equations for every positive grid shape; `no_grid_obstruction_of_single_side` shows single rows or columns always satisfy the rectangle relations. [Lean proofs](unit-distance-grid/lean/GridNonvacuity.lean)
- **Determinant-preserving shifted columns.** `det_shiftedColumnBasis` proves that the shifted basis used in the Catalan proof preserves the determinant and bounds the resulting minors. [Lean proofs](catalan/verified-267.82628085/Submission/CatalanMeasure/GenD/Signed/ShiftedColumns.lean)
- **Exact matroid ratio improvement and upper control.** `improved_branch_cancels_rat` and `recordRatio_lt_improvedRatio` certify the strict improvement; a one-element example rules out any guarantee above $1$. [Ratio calculation](matroid-prophet/TightCorner/BranchRetune.lean) · [Control example](matroid-prophet/SubmissionControls.lean)

---

## Repository Layout

- **`main`** contains every published proof package under `<problem>/`.
- **Per-problem branches** (e.g. `unit-distance-grid`, `matroid-prophet`, `van-der-waerden`, `3sum`, `snaky`, `catalan`, `primitive-roots`, `sidorenko`) place that single package at the repository root so commit SHAs can be passed directly to Lean verifiers that expect `Submission.lean` at root.
- Each package includes its own pinned `lean-toolchain`, `lakefile.toml`/`lake-manifest.json`, upstream `LICENSE`/`NOTICE` attributions, and local build instructions.
