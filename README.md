# Contingency tables — improved ideal-chain inverse gap (1792·d⁵ at U=2)

## Result
For equal-total margins `r : I → ℕ`, `c : J → ℕ` on finite linearly ordered
index types, with `d = 10 + (card I + 1)·(card J + 1) ≥ 11`, the inverse
spectral gap (Poincaré constant) of the **ideal auxiliary chain** at cutoff
`U = 2`, padding `L = 3d` satisfies

    variance H ≤ 1792 · d⁵ · energy H

i.e. **(A, p) = (1792, 5)** at constant cutoff `U=2`, padding `L=3d`, strictly better than the upstream baseline
(A, p) = (80000, 17).

Headline theorem: `Math115.IdealImprovement.constFeasibleChain_poincare_d5`
in `Math115/IdealImprovement.lean`. `Race.bound_const` in `Submission.lean`
restates it with the explicit reduced literal `1792/1` (`Race.bound_const`; the earlier `20400/1` at p=17 is retained as `Race.bound_improved`).

Scope is exactly the upstream *proved ideal-chain* scope: ideal completion
transitions; a step count does not give machine runtime. No claim is made
for the open sampler-runtime / Comparator scope.

## Improvement history
- Upstream EcoDataLab: 80000·d¹⁷ at `U=5d³`.
- 30000·d¹⁷, then 20400·d¹⁷ (same `U=5d³`, sharper envelopes).
- 43·d⁹ at linear cutoff `U=d` (`linearFeasibleChain_poincare_d9`).
- **1792·d⁵ at constant cutoff `U=2`** (current headline
  `constFeasibleChain_poincare_d5`): the proved hypotheses need only
  `2≤U`, `3d≤L`; at `U=2`, `transversalConstant ≤ (27/2)d` and
  `refinedConstant ≤ (7/8)d³2⁴`, giving `128·(7/8)·16·d⁵`. For all `d≥11`
  this dominates `43d⁹` and `20400d¹⁷`.

(The 20400·d¹⁷ step: sharp `(U+1)² ≤ (1002001/10⁶)U²`, inner coeff
`5011/10000`, transversal coeff `5016011/20000000`, Young factor `123/121`,
remainder `≤ d³U⁴/100000`: `refinedConstant ≤ (51/200)d³U⁴`.)

## What changed vs upstream
Same chain, same state space, same hypotheses. Only the analytic envelope
in `PhysicalRepairRefinement.refinedConstant_le_polynomial` is sharpened:
- upstream uses `(U+1) ≤ 3U/2` (U≥2) and Young parameter `t=d`, giving
  `refinedConstant ≤ d³U⁴` and hence `128·d⁵U⁴`;
- here, at the ideal scales `U ≥ d³ ≥ 1331`, `(U+1) ≤ (1001/1000)U`, and the
  Young parameter `t=d²` gives `refinedConstant ≤ (3/8)·d³U⁴`, hence
  `(816/25)·d⁵U⁴` (via `refinedConstant ≤ (51/200)d³U⁴`); with `U=5d³` this is `(816/25)·5⁴·d¹⁷ = 20400·d¹⁷`.

## Attribution
Fork of EcoDataLab/contingency-tables (Apache-2.0), building on the OpenAI
mathematics repository result #115 (pinned `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`),
as recorded in `LICENSE`/`NOTICE` (Apache-2.0 §4(c) acknowledgment preserved).
Upstream headline: `Math115.IdealRepairRefinement.feasibleChain_poincare_d17_refined`
(80000·d¹⁷). Original OpenAI sampling manuscripts are in the upstream repo.

## Reproduce
```
lake exe cache get   # or /work/cache/use-cache . in problem root
lake build Math115.IdealImprovement Submission
```
Toolchain Lean v4.34.1, Mathlib rev `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Axioms (see `#print axioms` in Submission.lean): only
`propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
