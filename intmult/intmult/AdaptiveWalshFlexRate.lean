/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTie
import AdaptiveWalshVisitRootBound
import AdaptiveWalshVisitMakePower

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh Space GatherProgram
open WalshGeneratedPhysical MultiplierWorkDraft DigitPacking Filter
noncomputable section
set_option maxHeartbeats 420000

def Fast (d : Budget) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
  (d.time k : ℝ) ≤ Real.exp (c * adaptiveSharpTargetPenalty (Real.log (2+(k:ℝ))))

theorem speed {d : Budget} (h : d.Fast) (p : InterchangeProgram) :
    ∃ q : InterchangeProgram, ∀ᶠ k : ℕ in atTop, ∀ σ j,
      d.time k * guardedClock d.K k σ j ≤ q.time k := by
  obtain ⟨c,hc,t⟩ := h
  obtain ⟨a,ha,u⟩ := guarded_rate d.K
    NativeLiveFrame.Radices.walshVisit_rate_pow_eventually_le_exp_sharpPenalty
  let P (k : ℕ) := adaptiveSharpTargetPenalty (Real.log (2+(k:ℝ)))
  let B (k : ℕ) := (a+c) * (nativeVolume k : ℝ) * Real.sqrt (2+(k:ℝ)) * Real.exp ((a+c)*P k)
  have hb (k : ℕ) : 0 ≤ B k := by unfold B; positivity
  obtain ⟨q,hq,_⟩ := slack_le_groupedTick p (fun k => ⌊B k⌋₊) (a+c) (by positivity)
    (Eventually.of_forall (fun k => Nat.floor_le (hb k)))
  refine ⟨q,?_⟩
  filter_upwards [t,u] with k ht hu σ j
  rw [hq]
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine (mul_le_mul ht (hu σ j) (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
  unfold B P
  rw [add_mul a c (adaptiveSharpTargetPenalty _),Real.exp_add,
    mul_comm (Real.exp (c * _)),← mul_assoc _ (Real.exp (a * _)) (Real.exp (c * _))]
  gcongr
  exact le_add_of_nonneg_right hc.le

#print axioms speed
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
