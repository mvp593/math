/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankRow
import AdaptiveWalshStrokeRepairCaps

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Lift
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {ε M N : ℝ} {u v px x : p.Bank}

def residualAt (p : Parent) (M N : ℝ) := residual p.k (sampleAt p M) (sampleAt p N)

def inputAt (p : Parent) (ε M N : ℝ) := 1 + 2 * solverNoise p ε + 2 * residualAt p M N

theorem input_relative (f : RepairCaps p ε) (hp : Small px) (hx : Small x)
    (hu : within u (checks px) (sampleCost p ε)) (hv : within v (checks x) (sampleCost p ε))
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hpx : ∀ i, ‖value p.k (px i)‖ ≤ M)
    (hxx : ∀ i, ‖value p.k (x i)‖ ≤ N) (r : Bool) (i : Fin (extent p)) :
    ‖value p.k (input u v r i)‖ ≤ inputAt p ε M N := by
  have hk : 2 ≤ p.k := by have := criterion_of_log_two p.k f.log; omega
  have fit : solverFits (checks px) (checks x) r (sampleCost p ε) (sampleCost p ε) := by
    intro a l part
    exact (add_le_add le_rfl (aim_bound (sample_bound f.log px hp) (sample_bound f.log x hx) a r l part)).trans f.solver
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  by_cases h : b.val < walshRepairChecks p.k
  · let l : Check p.k := ⟨b.val,h⟩
    rw [physical_slot]
    change ‖value p.k (input u v r (checkSlot a l))‖ ≤ _
    have e := solved_gap hk f.width u v a r l _ _ (hu a) (hv a) (fit a l)
    refine (norm_le_norm_sub_add _ _).trans (add_le_add (e.trans (add_le_add (spike_le _) le_rfl)) ?_)
    rw [two_mul]
    have bound := aim_bound (sample_relative hm hpx) (sample_relative hn hxx) a r l
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (bound true) (bound false))
  · rw [input,raised,Function.comp_apply,inverseInput,store_physical,dite_eq_right h]
    have e := boost_error (k := p.k) 0 (by simp [full,value_zero])
    rw [full,value_zero,mul_zero,sub_zero] at e
    have he := f.nonneg
    refine (e.trans (spike_le _)).trans ?_
    unfold inputAt solverNoise residualAt residual sampleCost sampleAt widthGain laneCost
      StrokeKernel.responseGain foldCharge
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

#print axioms input_relative
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
