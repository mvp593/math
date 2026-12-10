/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593) and EcoDataLab contributors.
Apache-2.0; see LICENSE and NOTICE.
Improved ideal auxiliary-chain inverse gap: 1792 * d^5 at constant cutoff U=2
(upstream EcoDataLab: 80000 * d^17 at U=5*d^3; intermediate: 20400*d^17,
43*d^9 at U=d), d = 10 + (card I + 1) * (card J + 1) ≥ 11, equal-total margins.
Headline: Math115.IdealImprovement.constFeasibleChain_poincare_d5
  (constFeasibleChain r c htotal).variance H ≤ (1792 * d^5) * energy H
Race.bound_const below is stated with the explicit reduced literal 1792/1.
The earlier Race.bound_improved (20400/1 at p=17, U=5d^3) is retained.
-/
import Math115.IdealImprovement

open OAI.ContingencyTables OAI.CommonBasesFPRAS CompletionCounts
open scoped BigOperators Classical

/-- Best bound: constant cutoff `U = 2`, padding `L = 3*d`,
`variance ≤ 1792 * d^5 * energy`, `d = 10 + (card I + 1)(card J + 1)`. -/
theorem Race.bound_const :
    ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
      (r : I → ℕ) (c : J → ℕ) (htotal : (∑ i, r i) = ∑ j, c j),
      ∀ H : Math115.IdealImprovement.ConstStates r c → ℝ,
        (Math115.IdealImprovement.constFeasibleChain r c htotal).variance H ≤
          ((1792 : ℝ) / 1) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 *
            (Math115.IdealImprovement.constFeasibleChain r c htotal).energy H := by
  intro I J _ _ _ _ r c htotal H
  have h := Math115.IdealImprovement.constFeasibleChain_poincare_d5 r c htotal H
  have h1792 : ((1792 : ℝ) / 1) = 1792 := by norm_num
  rw [h1792]
  exact h

/-- Earlier improvement (retained): cutoff `U = 5*d^3`,
`variance ≤ 20400 * d^17 * energy`. -/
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

#print axioms Math115.IdealImprovement.constFeasibleChain_poincare_d5
#print axioms Race.bound_const
#print axioms Race.bound_improved
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
