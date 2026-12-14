# Contingency tables — improved ideal-chain inverse gap (20400·d¹⁷)

## Result
For equal-total margins `r : I → ℕ`, `c : J → ℕ` on finite linearly ordered
index types, with `d = 10 + (card I + 1)·(card J + 1) ≥ 11`, the inverse
spectral gap (Poincaré constant) of the **ideal auxiliary chain** at cutoff
`U = 5d³`, padding `L = 3d` satisfies

    variance H ≤ 20400 · d¹⁷ · energy H

i.e. **(A, p) = (20400, 17)**, strictly better than the upstream baseline
(A, p) = (80000, 17).

Headline theorem: `Math115.IdealImprovement.feasibleChain_poincare_d17_improved`
in `Submission/Math115/IdealImprovement.lean`. Root `Submission.lean` proves
`Race.bound : BigOSpeedrun.ContingencyTables.Bound ((20400 : ℚ) / 1)`
(explicit reduced literal `20400/1`) against the trusted verifier statement
`Submission/ContingencyTablesStatement.lean` (verifier#321; imported also by
the copied declaration files, whose duplicated declarations are removed so
each name has one definition).

Scope is exactly the upstream *proved ideal-chain* scope: ideal completion
transitions; a step count does not give machine runtime. No claim is made
for the open sampler-runtime / Comparator scope.

## Improvement history
- 30000·d¹⁷ (first improvement, `(3/8)d³U⁴` envelope), then
- **20400·d¹⁷** (current): sharp `(U+1)² ≤ (1002001/10⁶)U²`, inner coeff
  `5011/10000`, transversal coeff `5016011/20000000`, Young factor `123/121`
  (from `d²≥121`), remainder `≤ d³U⁴/100000`: `refinedConstant ≤ (51/200)d³U⁴`.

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
lake exe cache get
lake build Submission
```
Toolchain Lean v4.34.1, Mathlib rev `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Axioms for `Race.bound`: only `propext`, `Classical.choice`, `Quot.sound`
(checked by `#print axioms Race.bound` in a scratch audit file).
No `sorry`, no `native_decide`.

This package repacks the earlier Max Petersen `20400·d¹⁷` proof
(package @ `6f0043b65456eb22b494ddbc398a66d3308d213c`, branch
`contingency-tables` history) into the verifier Submission layout for
route #321; no proof line is changed except imports, the removed
duplicated (now imported) statement declarations, and file headers.
