# Contingency tables — improved ideal-chain inverse gap (152·d⁵ at U=2, L=100d², saturated proposal)

## Result
For equal-total margins `r : I → ℕ`, `c : J → ℕ` on finite linearly ordered
index types, with `d = 10 + (card I + 1)·(card J + 1) ≥ 11`, the inverse
spectral gap (Poincaré constant) of the **ideal auxiliary chain** at cutoff
`U = 2`, padding `L = 3d` satisfies

    variance H ≤ 152 · d⁵ · energy H

i.e. **(A, p) = (152, 5)** at constant cutoff `U=2`, padding `L=100d²`, proposal `β'=1/(2(5d²+1))`, strictly better than the upstream baseline
(A, p) = (80000, 17).

Headline theorem: `Math115.IdealImprovement.fastFeasibleChain_poincare_d5`
in `Math115/IdealImprovement.lean`. `Race.bound_fast` in `Submission.lean`
restates it with the explicit reduced literal `152/1` (`Race.bound_fast`; earlier `1792/1` at p=5 and `20400/1` at p=17 retained).

Scope is exactly the upstream *proved ideal-chain* scope: ideal completion
transitions; a step count does not give machine runtime. No claim is made
for the open sampler-runtime / Comparator scope.

## Improvement history
- Upstream EcoDataLab: 80000·d¹⁷ at `U=5d³`.
- 30000·d¹⁷, then 20400·d¹⁷ (same `U=5d³`, sharper envelopes).
- 43·d⁹ at linear cutoff `U=d` (`linearFeasibleChain_poincare_d9`).
- 1792·d⁵ at constant cutoff `U=2` (published; staged optimum 1728·d⁵).
- **152·d⁵ at `U=2`, `L=100d²`, saturated proposal `β'=1/(2(5d²+1))`**
  (current headline `fastFeasibleChain_poincare_d5`): upstream sets the
  dyadic `β=smallProposal` (`1/β≈64d²`) although the degree bound
  `D≤5d²+1` allows `β'=1/(2D)` (`1/β'≤11d²`), and uses acceptance `≥½`
  although `rejected/total ≤ 2e/(L+e)` gives acceptance factor
  `(L-e')/(L+e') ≥ 99/101` at `L=100d²`, `e'≤d`. With
  `refinedConstant ≤ (27/32)d³2⁴`: coeff `K/(β'f) ≤ 152d⁵`.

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
