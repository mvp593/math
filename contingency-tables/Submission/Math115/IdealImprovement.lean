/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
SPDX-License-Identifier: Apache-2.0
BigoSpeedrun improvement of EcoDataLab/contingency-tables (Apache-2.0):
sharper envelope for the *same* ideal auxiliary chain, obtaining
20400*d^17 in place of 80000*d^17 (p=17, A=20400); improves the previous 30000.

Upstream (Math115.PhysicalRepairRefinement) bounds
  refinedConstant p U ≤ d^3 * U^4   (p ≤ d, U ≥ 2, d ≥ 11)
using (U+1) ≤ 3/2 U and Young parameter t = d.
At the ideal scales U = 5*d^3 the (U+1)^4/U^4 factor is ≈ 1 and the
optimal Young parameter t = d^2 makes (1+1/t)p^2 ≈ d^2, so the true
same bound is refinedConstant ≤ (51/200) * d^3 * U^4 uniformly (exact ratio
tends to 1/4; (51/200) is what the Young t=d^2 route gives with the sharp
(123/121) factor from d^2 ≥ 121).  Hence chain_poincare ≤ 128 * (51/200) * d^5 U^4
= (816/25) * d^5 U^4, and with U = 5d^3, ≤ (816/25)*5^4 d^17 = 20400 d^17.
No chain, state space, or hypothesis is changed.
-/
import Submission.Math115.IdealRepairRefinement

namespace Math115.IdealImprovement

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open CompletionCounts SmallGraphProfiles Math115.IdealOracleScales
open Math115.PhysicalFullVariance Math115.PhysicalRepairRefinement
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open FirstPaperPhysicalMarginal PaddedCompletions
open SmallContextEnumeration RowMajorEnumeration FiniteExposureVariance IntegerWeightedTransport
open SmallGraphProfiles Math115.ReducedSmallChain Math115.ReducedAllSmallChain
open scoped BigOperators Classical

/-- Sharper transversal envelope at large U. -/
theorem transversal_le_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    transversalConstant p U ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ) ^ 4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ^ 3 ≤ U := by exact_mod_cast hU
  have h1331 : (1331 : ℝ) ≤ U := by
    have h1 : (11 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by gcongr
    nlinarith only [h1, hUR]
  have hUpos : (0 : ℝ) < U := by linarith
  have hpR : (p : ℝ) ≤ d := by exact_mod_cast hp
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  have hU1 : (U : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * U := by linarith
  have hT : (U : ℝ) * ((U : ℝ) + 1) / 2 ≤ (1001 / 2000 : ℝ) * (U : ℝ)^2 := by
    nlinarith only [hU1, hUpos, mul_le_mul_of_nonneg_left hU1 hUpos.le]
  have hq : ((U : ℝ) + 1) ^ 2 ≤ (1002001 / 1000000 : ℝ) * (U : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (U : ℝ) + 1 := by linarith
    have h1 := mul_le_mul hU1 hU1 hnonneg (by positivity : (0:ℝ) ≤ (1001/1000) * (U:ℝ))
    nlinarith only [h1, sq_nonneg (U : ℝ)]
  have hU2 : (1 : ℝ) ≤ (U : ℝ)^2 := by nlinarith only [h1331]
  have hdU2 : (11 : ℝ) * (U : ℝ)^2 ≤ (d : ℝ) * (U : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hdR (sq_nonneg _)
  have hinner : 2 + ((p - 1 : ℕ) : ℝ) * ((U : ℝ) + 1) ^ 2 / 2 ≤
      (5011 / 10000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
    have hpc := mul_le_mul_of_nonneg_right hpminus (sq_nonneg ((U : ℝ) + 1))
    have hdq := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)
    have hU2ge : (1331 : ℝ)^2 ≤ (U : ℝ)^2 := by gcongr
    have hterm : (2 : ℝ) ≤ (1 / 100000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
      nlinarith only [hU2ge, hdR]
    nlinarith only [hpc, hdq, hterm, hdU2, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
  unfold transversalConstant
  calc
    _ ≤ ((1001 / 2000 : ℝ) * (U : ℝ)^2) * ((5011 / 10000 : ℝ) * (d : ℝ) * (U : ℝ)^2) :=
      mul_le_mul hT hinner (by positivity) (by positivity)
    _ = (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by ring
    _ ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by
      have hnn : (0 : ℝ) ≤ (d : ℝ) * (U : ℝ)^4 := by positivity
      nlinarith only [hnn]

theorem refinedConstant_le_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    refinedConstant p U ≤ (51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ^ 3 ≤ U := by exact_mod_cast hU
  have hp2 : (p : ℝ)^2 ≤ (d : ℝ)^2 := by
    have := mul_le_mul (show (p:ℝ) ≤ d by exact_mod_cast hp) (show (p:ℝ) ≤ d by exact_mod_cast hp)
      (Nat.cast_nonneg p) hd0.le
    nlinarith only [this]
  have h121 : (121 : ℝ) ≤ (d : ℝ)^2 := by
    have h1 : (11 : ℝ)^2 ≤ (d : ℝ)^2 := by gcongr
    nlinarith only [h1]
  have hm : 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 ≤ (123 / 121 : ℝ) * (d : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show (0 : ℝ) ≤ 1 + 1 / (d : ℝ)^2 by positivity)
    have he : (1 + 1 / (d : ℝ)^2) * (d : ℝ)^2 = (d : ℝ)^2 + 1 := by
      field_simp [ne_of_gt (pow_pos hd0 2)]
    rw [he] at hmul
    nlinarith only [hmul, h121]
  have htrans : transversalConstant p U ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 :=
    transversal_le_ideal p d U hd hU hp
  have hrest : 1 + (d : ℝ)^2 ≤ (d : ℝ)^3 * (U : ℝ)^4 / 100000 := by
    have hU4 : (1331 : ℝ)^4 ≤ (U : ℝ)^4 := by
      have h1331 : (1331 : ℝ) ≤ U := by
        have h1 : (11 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by gcongr
        nlinarith only [h1, hUR]
      gcongr
    have hd3ge : (11 : ℝ) * (d : ℝ)^2 ≤ (d : ℝ)^3 := by
      have h := mul_le_mul_of_nonneg_right hdR (sq_nonneg (d : ℝ))
      nlinarith only [h]
    have hprod : (d : ℝ)^3 * (1331 : ℝ)^4 ≤ (d : ℝ)^3 * (U : ℝ)^4 :=
      mul_le_mul_of_nonneg_left hU4 (by positivity)
    nlinarith only [hprod, hd3ge, h121]
  calc
    refinedConstant p U ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p U + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p U)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4) + (d : ℝ)^3 * (U : ℝ)^4 / 100000 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p U) (by positivity)
      linarith only [h, hrest]
    _ ≤ (51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (U : ℝ)^4 := by positivity
      nlinarith only [hpos]

/-- Improved reference-chain budget: (816/25)*d^5*U^4 (upstream: 128*d^5*U^4). -/
theorem referenceProposal_budget_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    2 * refinedConstant p U / smallProposal d ≤ (816 / 25 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p U) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p U) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p U))
    _ ≤ (2 * ((51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_ideal p d U hd hU hp) (by norm_num)
    _ = (816 / 25 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by ring

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem selectedChain_poincare_exact_ideal (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (ReducedSmallChain.States r c U L)] (hU : 2 ≤ U)
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (hUbig : (dimensionAllowance (I := I) (J := J)) ^ 3 ≤ U) (H : ReducedSmallChain.States r c U L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      ((816 / 25 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 * (U : ℝ)^4) *
        (ReducedAllSmallChain.selectedChain r c U L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c U)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c U L hU hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_ideal _ _ U hd11 hUbig hp)
      ((ReducedAllSmallChain.selectedChain r c U L).energy_nonneg H))

/-- **Improved headline**: inverse gap of the ideal auxiliary (feasible)
chain ≤ 20400 * d^17, d = 10+(m+1)(n+1). Upstream: 80000*d^17. -/
theorem feasibleChain_poincare_d17_improved (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ) :
    (Math115.IdealOracleScales.feasibleChain r c htotal).variance H ≤
      ((20400 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (Math115.IdealOracleScales.feasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 1 ≤ d := by dsimp [d, dimensionAllowance]; omega
  letI := PhysicalStateNonempty.states_nonempty r c (cutoff (I := I) (J := J))
    (padding (I := I) (J := J)) htotal
  have hUbig : d ^ 3 ≤ idealU d := by unfold idealU; omega
  have hU2 : 2 ≤ idealU d := threshold_at_least_two d hd
  have hL : 3 * d ≤ idealL d := padding_at_least_three_dimension d
  have h := selectedChain_poincare_exact_ideal r c (idealU d) (idealL d) hU2 hL hUbig H
  change (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).variance H ≤
    ((816 / 25 : ℝ) * (d : ℝ)^5 * ((idealU d : ℕ) : ℝ)^4) *
      (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).energy H at h
  have henergy : (0 : ℝ) ≤ (Math115.IdealOracleScales.selectedChain r c).energy H :=
    (Math115.IdealOracleScales.selectedChain r c).energy_nonneg H
  have hcoef : (816 / 25 : ℝ) * (d : ℝ)^5 * ((idealU d : ℕ) : ℝ)^4 ≤ 20400 * (d : ℝ)^17 := by
    have hdR : (0 : ℝ) ≤ d := by positivity
    have hUeq : ((idealU d : ℕ) : ℝ) = 5 * (d : ℝ)^3 := by unfold idealU; push_cast; ring
    rw [hUeq]
    have hnn : (0 : ℝ) ≤ (d : ℝ)^5 * ((5 * (d : ℝ)^3)^4) := by positivity
    nlinarith only [hnn]
  exact h.trans (mul_le_mul_of_nonneg_right hcoef henergy)

end Math115.IdealImprovement
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
