# Mathematical Discoveries, New Records & Lean 4 Proofs

**Author:** Max Petersen ([@mvp593](https://github.com/mvp593))

Original mathematical breakthroughs, new record bounds, and machine-checked Lean 4 proofs across Ramsey theory, number theory, algorithms, extremal combinatorics, and mathematical games. This repository publishes **new quantitative records**—each accompanied by a complete, self-contained Lean 4 proof checked against standard axioms (`propext`, `Classical.choice`, `Quot.sound`)—alongside reusable formal libraries and certificates.

## Record Bounds & Discoveries

| Problem | New Bound / Result | Record Status | Verification | Package |
| --- | --- | --- | --- | --- |
| **Van der Waerden numbers** | $W_r(k) > k^{(47/400)\,k\lfloor \log_2 r\rfloor}$ ($c = 0.1175$, uniformly in $r \ge 2$) | **New record** (beats both $1/100000$ verified and $1/9$ claimed; also proves $c = 1/9$) | Lean 4.34.1 verified | [van-der-waerden](van-der-waerden/README.md) |
| **Planar unit-distance grid** | $30$-edge ($6 \times 5$) final algebraic obstruction | **New record** (improves previous $32$-edge $8 \times 4$ bound) | [Submitted (#257)](https://github.com/bigospeedrun/verifier/issues/257) | [unit-distance-grid](unit-distance-grid/README.md) |
| **Primitive-root primes** | $\ge c_b\, x / \log x$ primes in $(x, 2x)$ (exponent $1$) | **Optimal exponent** (closes the scored exponent + impossibility proof for $< 1$) | Lean 4 verified | [primitive-roots](primitive-roots/README.md) |
| **Catalan's constant** | Irrationality exponent $\mu(G) \le 267.82628085$ | **New verified record** | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843) | [catalan](catalan/verified-267.82628085/PORTING.md) |
| **Deterministic 3SUM** | $O(n^{1.9202794081847461})$ word-RAM time | **New verified record** | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358) | [3sum](3sum/README.md) |
| **Snaky on $\mathbb{Z}^2$** | Maker wins in $18$ moves on the infinite square lattice | **New verified record** | [Verifier passed](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813) | [snaky](snaky/README.md) |
| **One-sample matroid prophet** | $\mathbb{E}[R] \ge 5.115345475 \times 10^{-10}\,\mathbb{E}[\mathrm{OPT}]$ | **New record** (strictly improves prior leaderboard ratio) | Lean 4 verified | [matroid-prophet](matroid-prophet/README.md) |
| **Sidorenko counterexample** | Residual bound $R \le 28d$ ($C = 28$ on $35$ vertices) | **New record** (improves $C = 29 \to 28$) | Lean 4 verified | [sidorenko](sidorenko/README.md) |
| **Busy Beaver / ZFC** | $N_{\mathrm{ZFC}} \le 191$ (`ZF191`) | **New record** (removes one state from `ZF192`) | Lean 4 kernel certificates | [busy-beaver-zfc](busy-beaver-zfc/zf191/README.md) |
| **Deterministic factoring** | $2^{b^{2/3+\varepsilon}}$ TM2 steps for `Nat.minFac` | Complete formal TM2 bound | Lean 4 verified | [integer-factoring](integer-factoring/README.md) |

---

## Highlights by Area

### Combinatorics & Ramsey Theory

- **Uniform van der Waerden lower bound at $c = 47/400 = 0.1175$ (and $c = 1/9$).** Proves a single threshold $K$ such that for all $k \ge K$ and all $r \ge 2$,
  $$W_r(k) > k^{(47/400)\,k\lfloor \log_2 r\rfloor}.$$
  This improves the Lean-verified baseline ($c = 1/100000$) by over $11{,}750\times$ and surpasses the previous claimed $c = 1/9$ bound by $5.75\%$. The proof introduces a start-free digit-rank certificate count, sharpened Bernoulli-tail and rank-stratum probability bounds over a shared descriptor family, and a sharp outer-coloring balance theorem transferred uniformly across all color counts. [Proof package (`47/400`)](van-der-waerden/README.md) · [`1/9` commit](https://github.com/mvp593/math/tree/df5647b37aa6d88d6a726e70e4a190aa96bd93e6)
- **30-edge ($6 \times 5$) final grid for the planar unit-distance argument.** Discovers and formalizes a $30$-edge algebraic obstruction—improving on the prior $32$-edge ($8 \times 4$) bound—using a spanning-tree complement that preserves the kernel of the bar equations together with square independence of the distance radicands. [Proof and credits](unit-distance-grid/README.md) · [Submission](unit-distance-grid/Submission.lean) · [Verifier issue #257](https://github.com/bigospeedrun/verifier/issues/257)
- **Tighter residual bound ($C = 28$) in the 35-vertex Sidorenko construction.** A reordered sequential rank and remainder analysis proves $R \le 28d$, lowering the same-constant bound from $C = 29$ to $C = 28$ and yielding $-Dd + R \le -D + 20$ for $D \ge 29$ and positive defect $d$. [Theorem scope and credits](sidorenko/README.md) · [Lean proof](sidorenko/Sidorenko/ResidualBridge.lean)

### Number Theory & Diophantine Approximation

- **Primitive-root primes at the optimal exponent $1$.** Proves that for every integer base $b \ne -1$ that is not a perfect square, every sufficiently large dyadic interval $(x, 2x)$ contains at least $c_b\,x / \log x$ primes for which $b$ is a primitive root ($c_b > 0$), and proves that no exponent strictly below $1$ is achievable in the scored formulation. [Proof and credits](primitive-roots/README.md) · [Exact statement and proof](primitive-roots/Submission.lean)
- **Catalan's constant irrationality exponent $\mu(G) \le 267.82628085$.** A determinant-preserving change of basis and tightened contour estimate establish a new Lean-verified upper bound on $\mu(G)$. [Proof package](catalan/verified-267.82628085/PORTING.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843)

### Algorithms & Complexity

- **Deterministic 3SUM in $O(n^{1.9202794081847461})$ word-RAM time.** Sharpens the weighted bank and query estimates and carries the new margins through the full deterministic solver analysis. [Proof package](3sum/README.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358)
- **One-sample matroid prophet inequality.** Retunes the maximum-branch fine grid to achieve an explicit exact rational fraction $\approx 5.1153454753037623621 \times 10^{-10}$ of $\mathbb{E}[\mathrm{OPT}]$ (a $0.00801\%$ improvement over the prior leaderboard ratio) using $47n + 27$ independent fair bits against adaptive arrival orders. [Proof and exact fraction](matroid-prophet/README.md) · [Fair-bit theorem](matroid-prophet/TightCorner/ChenFixedVector.lean)
- **Deterministic least-factor Turing machine.** Constructs a single finite-alphabet TM2 machine computing `Nat.minFac` on binary inputs in at most $2^{b^{2/3+\varepsilon}}$ steps for every $\varepsilon > 0$ and all sufficiently large bit lengths $b$. [Proof and dependencies](integer-factoring/README.md) · [Lean theorem](integer-factoring/Submission.lean)

### Games & Logic

- **Snaky in 18 Maker moves on $\mathbb{Z}^2$.** Discovers and verifies a $1{,}973$-card winning strategy (`decide +kernel`) valid against arbitrary Breaker replies anywhere on the infinite square lattice, including replies outside the card-generation region. [Strategy and proof](snaky/README.md) · [Verifier result](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)
- **Busy Beaver independence from ZFC ($N_{\mathrm{ZFC}} \le 191$).** `ZF191` removes one state from James Chang's `ZF192`; Lean checks the startup and machine simulation certificates, accompanied by the mathematical argument connecting the machine to ZFC independence under arithmetic soundness. [Machine and proof](busy-beaver-zfc/zf191/README.md) · [Startup theorem](busy-beaver-zfc/zf191/kernel/BlankFrame.lean)

---

## Reusable Lemmas & Certificates

- **Bombieri–Vinogradov source and prime-splitting estimates.** `archived_bombieri_vinogradov_source` supplies the prime-distribution estimate for the primitive-root sieve; `prop_splitting_le_x` handles prime moduli $q \le x$. [Distribution estimate](primitive-roots/xu-port/BVArchiveSource.lean) · [Splitting estimate](primitive-roots/review-sources/ArtinPrimitiveRoots/Splitting.lean)
- **Primitive-root optimality and square-base obstruction.** `not_bound_of_lt_one` rules out any smaller logarithmic exponent via Chebyshev's upper bound; `no_dyadic_bound_for_four` rules out a positive lower bound for base $4$. [Lean proofs](primitive-roots/SubmissionControls.lean)
- **Finite-field basis counting with subspace avoidance.** Over $\mathbb{F}_q$, `genericPairs_card` proves a lower bound of $(q^2 - 4q)(q^2 - q)$ for ordered bases of a $2$-dimensional space whose first vector avoids three prescribed proper subspaces. [Lean proof](sidorenko/Sidorenko/GenericBasis.lean)
- **Exact Sidorenko defect and remainder identities.** `placed_defect_profile_identity` and `placed_arun_remainder_identity` express the defect and remainder directly in terms of local and global ranks. [Lean proofs](sidorenko/Sidorenko/ResidualBridge.lean)
- **Determinant-preserving shifted columns.** `det_shiftedColumnBasis` proves that replacing monomial columns with the shifted basis used in the Catalan proof preserves the determinant and bounds the resulting minors. [Lean proofs](catalan/verified-267.82628085/Submission/CatalanMeasure/GenD/Signed/ShiftedColumns.lean)
- **Exact matroid ratio improvement and upper control.** `improved_branch_cancels_rat` and `recordRatio_lt_improvedRatio` certify the strict improvement; a one-element example rules out any guarantee above $1$. [Ratio calculation](matroid-prophet/TightCorner/BranchRetune.lean) · [Control example](matroid-prophet/SubmissionControls.lean)

---

## Repository Layout

- **`main`** contains every published package under `<problem>/`.
- **Per-problem branches** (`van-der-waerden`, `unit-distance-grid`, `matroid-prophet`, `3sum`, `snaky`, `catalan`, `primitive-roots`, `sidorenko`) place that single package at repository root so commit SHAs can be submitted directly to Lean verifiers expecting `Submission.lean` at root.

## License, Attribution & Citation

Unless otherwise noted in a subdirectory's upstream license file, original proofs, constructions, and formalizations in this repository are licensed under the **Apache License 2.0** (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

Under **Apache-2.0 Section 4(d)**, any derivative work, refinement, or submission building on code or proofs from this repository **must retain the [NOTICE](NOTICE) file and existing copyright/credit headers**. If you build upon these results in a paper, benchmark, or leaderboard submission, please credit **Max Petersen (`@mvp593`)** and cite this repository (see [CITATION.cff](CITATION.cff) or GitHub's *"Cite this repository"* button).
