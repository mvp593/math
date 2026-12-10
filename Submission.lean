/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593) and EcoDataLab contributors.
Apache-2.0; see LICENSE and NOTICE.
Improved ideal auxiliary-chain inverse gap: 20400 * d^17 (upstream EcoDataLab: 80000 * d^17),
d = 10 + (card I + 1) * (card J + 1) ≥ 11, for equal-total margins r c.
Headline: Math115.IdealImprovement.feasibleChain_poincare_d17_improved
  (feasibleChain r c htotal).variance H ≤ (20400 * d^17) * (feasibleChain r c htotal).energy H
Race.bound below is stated with the explicit reduced literal 20400/1.
-/
import Math115.IdealImprovement

open OAI.ContingencyTables OAI.CommonBasesFPRAS CompletionCounts
open scoped BigOperators Classical

/-- The improved bound package: for all finite linearly ordered index types
`I J`, all equal-total margins `r : I → ℕ`, `c : J → ℕ`, and observables `H`
on the ideal states at cutoff `U = 5*d^3`, padding `L = 3*d`,
`variance ≤ 20400 * d^17 * energy` with `d = 10 + (card I + 1)(card J + 1)`. -/
theorem Race.bound_improved :
    ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
      (r : I → ℕ) (c : J → ℕ) (htotal : (∑ i, r i) = ∑ j, c j),
      ∀ H : Math115.IdealOracleScales.IdealStates r c → ℝ,
        (Math115.IdealOracleScales.feasibleChain r c htotal).variance H ≤
          ((20400 : ℝ) / 1) * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
            (Math115.IdealOracleScales.feasibleChain r c htotal).energy H := by
  intro I J _ _ _ _ r c htotal H
  have h := Math115.IdealImprovement.feasibleChain_poincare_d17_improved r c htotal H
  have h20400 : ((20400 : ℝ) / 1) = 20400 := by norm_num
  rw [h20400]
  exact h

#print axioms Math115.IdealImprovement.feasibleChain_poincare_d17_improved
#print axioms Race.bound_improved
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
