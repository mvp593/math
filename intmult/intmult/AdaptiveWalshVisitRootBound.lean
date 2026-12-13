/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootGrowth
import AdaptiveWalshVisitLinkScalar
import AdaptiveWalshVisitLinkPrice
import AdaptiveWalshVisitLinkPower
import AdaptiveWalshVisitRateLevel
import AdaptiveWalshVisitRateW
import AdaptiveWalshVisitRateSlack

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter PhysicalWalsh.GatherProgram
noncomputable section
set_option maxHeartbeats 1200000

theorem guarded_rate (K : ℕ)
    (power : ∃ t : ℝ, 0 < t ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, (A k)^j ≤ k+1 →
      Parent.rate k ^ j ≤ Real.exp (t * adaptiveSharpTargetPenalty (Real.log (2+(k:ℝ))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ σ j : ℕ, (guardedClock K k σ j : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2+(k:ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2+(k:ℝ)))) := by
  obtain ⟨t,ht,hp⟩ := power
  obtain ⟨u,hu,hw⟩ := walshBatchWidth_pow_eventually_exp_adaptiveSharpTargetPenalty widthExpD
  let C := max (growthC K : ℝ) (1+t+u)
  have hc : 0 < C := lt_of_lt_of_le (by positivity : (0:ℝ) < 1+t+u) (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  filter_upwards [hp,hw,clock_le_eventually K,level_le_exp_adaptiveSharpTargetPenalty_eventually]
    with k hpow hwid hg hl σ j
  unfold guardedClock
  split
  · next h =>
      have he := pow_A_le_of_le_depth h.1 h.2
      have hh := hg σ h.1 j h.2
      rw [mul_assoc (growthC K : ℝ) _ ((2:ℝ)^k),mul_assoc (growthC K : ℝ) _ (Real.sqrt _)] at hh
      rw [mul_assoc C (nativeVolume k : ℝ) (Real.sqrt _)]
      exact visit_link_price (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
        (pow_nonneg (rate_nonneg k) j) (by positivity) (by positivity) ht.le hu.le hc.le
        (adaptiveSharpTargetPenalty_nonneg_at k) hh (scalar_le_nativeVolume_sqrt k)
        (hl j he) (hpow j he) hwid (le_max_left _ _) (le_max_right _ _)
  · rw [Nat.cast_zero]; positivity

#print axioms guarded_rate
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
