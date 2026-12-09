# Contingency tables — improved ideal-chain inverse gap (30000·d¹⁷)

## Result
For equal-total margins `r : I → ℕ`, `c : J → ℕ` on finite linearly ordered
index types, with `d = 10 + (card I + 1)·(card J + 1) ≥ 11`, the inverse
spectral gap (Poincaré constant) of the **ideal auxiliary chain** at cutoff
`U = 5d³`, padding `L = 3d` satisfies

    variance H ≤ 30000 · d¹⁷ · energy H

i.e. **(A, p) = (30000, 17)**, strictly better than the upstream baseline
(A, p) = (80000, 17).

Headline theorem: `Math115.IdealImprovement.feasibleChain_poincare_d17_improved`
in `Math115/IdealImprovement.lean`. `Race.bound_improved` in `Submission.lean`
restates it with the explicit reduced literal `30000/1`.

Scope is exactly the upstream *proved ideal-chain* scope: ideal completion
transitions; a step count does not give machine runtime. No claim is made
for the open sampler-runtime / Comparator scope.

## What changed vs upstream
Same chain, same state space, same hypotheses. Only the analytic envelope
in `PhysicalRepairRefinement.refinedConstant_le_polynomial` is sharpened:
- upstream uses `(U+1) ≤ 3U/2` (U≥2) and Young parameter `t=d`, giving
  `refinedConstant ≤ d³U⁴` and hence `128·d⁵U⁴`;
- here, at the ideal scales `U ≥ d³ ≥ 1331`, `(U+1) ≤ (1001/1000)U`, and the
  Young parameter `t=d²` gives `refinedConstant ≤ (3/8)·d³U⁴`, hence
  `48·d⁵U⁴`; with `U=5d³` this is `48·5⁴·d¹⁷ = 30000·d¹⁷`.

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
