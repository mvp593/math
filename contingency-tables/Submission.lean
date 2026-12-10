/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593) and EcoDataLab contributors.
Apache-2.0; see LICENSE and NOTICE.
Improved ideal auxiliary-chain inverse gap: 152 * d^5 at constant cutoff U=2,
padding L=100*d^2, saturated proposal beta'=1/(2*(5d^2+1))
(upstream EcoDataLab: 80000 * d^17 at U=5*d^3, dyadic proposal;
intermediates: 20400*d^17, 1792*d^5 published, 1728*d^5 staged),
d = 10 + (card I + 1) * (card J + 1) ≥ 11, equal-total margins.
Headline: Math115.IdealImprovement.fastFeasibleChain_poincare_d5
  (fastFeasibleChain r c htotal).variance H ≤ (152 * d^5) * energy H
Race.bound_fast below is stated with the explicit reduced literal 152/1.
Earlier statements (1792/1 at p=5, 20400/1 at p=17) are retained.
-/
import Math115.IdealImprovement

open OAI.ContingencyTables OAI.CommonBasesFPRAS CompletionCounts
open scoped BigOperators Classical

/-- Best bound: `variance ≤ 152 * d^5 * energy` at `U=2`, `L=100d²`,
`β'=1/(2(5d²+1))`, `d = 10 + (card I + 1)(card J + 1)`. -/
theorem Race.bound_fast :
    ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
      (r : I → ℕ) (c : J → ℕ) (htotal : (∑ i, r i) = ∑ j, c j),
      ∀ H : Math115.IdealImprovement.FastStates r c → ℝ,
        (Math115.IdealImprovement.fastFeasibleChain r c htotal).variance H ≤
          ((152 : ℝ) / 1) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 *
            (Math115.IdealImprovement.fastFeasibleChain r c htotal).energy H := by
  intro I J _ _ _ _ r c htotal H
  have h := Math115.IdealImprovement.fastFeasibleChain_poincare_d5 r c htotal H
  have h152 : ((152 : ℝ) / 1) = 152 := by norm_num
  rw [h152]
  exact h

/-- Earlier published bound (retained): `U=2`, `L=3d`, dyadic proposal,
`variance ≤ 1792 * d^5 * energy`. -/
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

#print axioms Math115.IdealImprovement.fastFeasibleChain_poincare_d5
#print axioms Race.bound_fast
#print axioms Race.bound_const
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
