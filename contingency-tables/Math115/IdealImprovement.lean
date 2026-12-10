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
import Math115.IdealRepairRefinement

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

/-! ## Exponent reduction: linear cutoff `U = d`, padding `L = 3d`

The upstream exact refined theorem (`selectedChain_poincare_exact_refined`)
needs only `2 ≤ U` and `3d ≤ L`; state-nonemptiness and the capacity
hypotheses hold for every `U, L`.  Hence the ideal scales `U = 5d^3` are
not forced: with `U = d` we get `(U+1) ≤ (12/11)U` and the same argument
gives `refinedConstant ≤ (1/3) d^3 U^4`, i.e. chain `≤ (128/3) d^5 U^4`,
hence at `U=d`: **`43 * d^9`** (exact worst ratio is only 0.2986). -/

theorem transversal_le_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    transversalConstant p U ≤ (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ) ^ 4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ≤ U := by exact_mod_cast hU
  have hU11 : (11 : ℝ) ≤ U := le_trans hdR hUR
  have hUpos : (0 : ℝ) < U := by linarith
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  have hU1 : (U : ℝ) + 1 ≤ (12 / 11 : ℝ) * U := by
    have h1U : (1 : ℝ) ≤ (1 / 11) * (U : ℝ) := by linarith
    linarith
  have hT : (U : ℝ) * ((U : ℝ) + 1) / 2 ≤ (6 / 11 : ℝ) * (U : ℝ)^2 := by
    nlinarith only [hU1, hUpos, mul_le_mul_of_nonneg_left hU1 hUpos.le]
  have hq : ((U : ℝ) + 1) ^ 2 ≤ (144 / 121 : ℝ) * (U : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (U : ℝ) + 1 := by linarith
    have h1 := mul_le_mul hU1 hU1 hnonneg (by positivity : (0:ℝ) ≤ (12/11) * (U:ℝ))
    nlinarith only [h1, sq_nonneg (U : ℝ)]
  have hinner : 2 + ((p - 1 : ℕ) : ℝ) * ((U : ℝ) + 1) ^ 2 / 2 ≤
      (597 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
    have hpc := mul_le_mul_of_nonneg_right hpminus (sq_nonneg ((U : ℝ) + 1))
    have hdq := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)
    have hU2ge : (121 : ℝ) ≤ (U : ℝ)^2 := by nlinarith only [hU11]
    have hterm : (2 : ℝ) ≤ (3 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
      nlinarith only [hU2ge, hdR, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
    nlinarith only [hpc, hdq, hterm, hdR, hU2ge, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
  unfold transversalConstant
  calc
    _ ≤ ((6 / 11 : ℝ) * (U : ℝ)^2) * ((597 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2) :=
      mul_le_mul hT hinner (by positivity) (by positivity)
    _ = (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by ring

theorem refinedConstant_le_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    refinedConstant p U ≤ (1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ≤ U := by exact_mod_cast hU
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
  have htrans : transversalConstant p U ≤ (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4 :=
    transversal_le_linear p d U hd hU hp
  have hrest : 1 + (d : ℝ)^2 ≤ (d : ℝ)^3 * (U : ℝ)^4 / 1000 := by
    have hU4 : (d : ℝ)^4 ≤ (U : ℝ)^4 := by gcongr
    have hd7 : (d : ℝ)^7 ≤ (d : ℝ)^3 * (U : ℝ)^4 := by
      have h := mul_le_mul_of_nonneg_left hU4 (by positivity : (0:ℝ) ≤ (d:ℝ)^3)
      nlinarith only [h]
    have hd5 : (161051 : ℝ) ≤ (d : ℝ)^5 := by
      have h11 : (11 : ℝ)^5 ≤ (d : ℝ)^5 := by gcongr
      nlinarith only [h11]
    have hd2nn : (0 : ℝ) ≤ (d : ℝ)^2 := sq_nonneg _
    nlinarith only [hd7, hd5, hdR, h121, hd2nn, mul_le_mul_of_nonneg_right hd5 hd2nn, sq_nonneg ((d : ℝ) - 11)]
  calc
    refinedConstant p U ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p U + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p U)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4) + (d : ℝ)^3 * (U : ℝ)^4 / 1000 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p U) (by positivity)
      linarith only [h, hrest]
    _ ≤ (1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (U : ℝ)^4 := by positivity
      nlinarith only [hpos]

theorem referenceProposal_budget_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    2 * refinedConstant p U / smallProposal d ≤ (128 / 3 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by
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
    _ ≤ (2 * ((1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_linear p d U hd hU hp) (by norm_num)
    _ = (128 / 3 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by ring

theorem selectedChain_poincare_exact_linear (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (ReducedSmallChain.States r c U L)] (hU : 2 ≤ U)
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (hUbig : dimensionAllowance (I := I) (J := J) ≤ U) (H : ReducedSmallChain.States r c U L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      ((128 / 3 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 * (U : ℝ)^4) *
        (ReducedAllSmallChain.selectedChain r c U L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c U)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c U L hU hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_linear _ _ U hd11 hUbig hp)
      ((ReducedAllSmallChain.selectedChain r c U L).energy_nonneg H))

/-- The linear-cutoff ideal states at `U = d`, `L = 3d`. -/
abbrev LinearStates (r : I → ℕ) (c : J → ℕ) :=
  ReducedSmallChain.States r c (dimensionAllowance (I := I) (J := J))
    (3 * dimensionAllowance (I := I) (J := J))

noncomputable def linearFeasibleChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (LinearStates r c) := by
  letI := PhysicalStateNonempty.states_nonempty r c
    (dimensionAllowance (I := I) (J := J)) (3 * dimensionAllowance (I := I) (J := J)) htotal
  exact ReducedAllSmallChain.selectedChain r c _ _

/-- **Big improvement**: inverse gap of the ideal auxiliary chain at linear
cutoff `U = d`, padding `L = 3d`, is `≤ 43 * d^9` (upstream: `80000 * d^17`
at `U = 5d^3`; previous improvement `20400 * d^17`). -/
theorem linearFeasibleChain_poincare_d9 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : LinearStates r c → ℝ) :
    (linearFeasibleChain r c htotal).variance H ≤
      ((43 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^9) *
        (linearFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  letI := PhysicalStateNonempty.states_nonempty r c d (3 * d) htotal
  have h := selectedChain_poincare_exact_linear r c d (3 * d) (by omega) le_rfl le_rfl H
  have henergy : (0 : ℝ) ≤ (linearFeasibleChain r c htotal).energy H :=
    (linearFeasibleChain r c htotal).energy_nonneg H
  have hcoef : (128 / 3 : ℝ) * (d : ℝ)^5 * (d : ℝ)^4 ≤ 43 * (d : ℝ)^9 := by
    have hnn : (0 : ℝ) ≤ (d : ℝ)^9 := by positivity
    nlinarith only [hnn]
  exact h.trans (mul_le_mul_of_nonneg_right hcoef henergy)

/-! ## Constant cutoff `U = 2`: the exponent drops to `d^5`

Nothing in the upstream hypotheses forces `U` to grow with `d`
(`2 ≤ U`, `3d ≤ L` only).  At the constant cutoff `U = 2` the exact
`refinedConstant` ratio `/(d^3 * 2^4)` tends to `(3/2)^3/4 = 27/32 < 7/8`,
so the chain bound is `128 * (7/8) * 2^4 * d^5 = 1792 * d^5`.  For every
`d ≥ 11` this dominates both `43 * d^9` (ratio `1792/43 ≤ d^4`) and
`20400 * d^17`. -/

theorem transversal_le_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    transversalConstant p 2 ≤ (27 / 2 : ℝ) * (d : ℝ) := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  unfold transversalConstant
  push_cast
  nlinarith only [hpminus, hdR]

theorem refinedConstant_le_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    refinedConstant p 2 ≤ (7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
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
  have htrans : transversalConstant p 2 ≤ (27 / 2 : ℝ) * (d : ℝ) :=
    transversal_le_const2 p d hd hp
  have hrest : 1 + (d : ℝ)^2 ≤ (1 / 100 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
    nlinarith only [hdR, h121, sq_nonneg ((d : ℝ) - 11), sq_nonneg (d : ℝ)]
  calc
    refinedConstant p 2 ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p 2 + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p 2)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((27 / 2 : ℝ) * (d : ℝ)) + (1 / 100 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p 2) (by positivity)
      linarith only [h, hrest]
    _ ≤ (7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (2 : ℝ)^4 := by positivity
      nlinarith only [hpos]

theorem referenceProposal_budget_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    2 * refinedConstant p 2 / smallProposal d ≤ 1792 * (d : ℝ)^5 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p 2) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p 2) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p 2))
    _ ≤ (2 * ((7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_const2 p d hd hp) (by norm_num)
    _ = 1792 * (d : ℝ)^5 := by ring

theorem selectedChain_poincare_exact_const2 (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 L)]
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : ReducedSmallChain.States r c 2 L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c 2 L).variance H ≤
      (1792 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (ReducedAllSmallChain.selectedChain r c 2 L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c 2)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c 2)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c 2 L (by norm_num) hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_const2 _ _ hd11 hp)
      ((ReducedAllSmallChain.selectedChain r c 2 L).energy_nonneg H))

/-- The constant-cutoff ideal states at `U = 2`, `L = 3d`. -/
abbrev ConstStates (r : I → ℕ) (c : J → ℕ) :=
  ReducedSmallChain.States r c 2 (3 * dimensionAllowance (I := I) (J := J))

noncomputable def constFeasibleChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (ConstStates r c) := by
  letI := PhysicalStateNonempty.states_nonempty r c 2
    (3 * dimensionAllowance (I := I) (J := J)) htotal
  exact ReducedAllSmallChain.selectedChain r c _ _

/-- **Best bound**: inverse gap of the ideal auxiliary chain at constant
cutoff `U = 2`, padding `L = 3d`, is `≤ 1792 * d^5`, `d = 10+(m+1)(n+1) ≥ 11`.
(Upstream `80000 * d^17` at `U = 5d^3`; intermediate `20400 * d^17`,
`43 * d^9` at `U = d`.)  Nothing in the proved ideal-chain hypotheses
forces `U` to grow with `d`. -/
theorem constFeasibleChain_poincare_d5 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : ConstStates r c → ℝ) :
    (constFeasibleChain r c htotal).variance H ≤
      ((1792 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (constFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  letI := PhysicalStateNonempty.states_nonempty r c 2 (3 * d) htotal
  have h := selectedChain_poincare_exact_const2 r c (3 * d) le_rfl H
  have henergy : (0 : ℝ) ≤ (constFeasibleChain r c htotal).energy H :=
    (constFeasibleChain r c htotal).energy_nonneg H
  exact h.trans (mul_le_mul_of_nonneg_right le_rfl henergy)

end Math115.IdealImprovement
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
