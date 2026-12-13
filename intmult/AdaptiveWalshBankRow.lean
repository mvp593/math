/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRepairBound

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {M : ℝ} {x : p.Bank}

theorem row_relative (hm : 0 ≤ M) (hx : ∀ i, ‖value p.k (x i)‖ ≤ M)
    (l : Check p.k) (j : Fin (sites p)) : ‖exactRow x l j‖ ≤ M := by
  have hcol := two_mul_momentLaneColumn_le_two_pow (k := p.k) (l := l.val)
    (d := walshScaledScale p.k l.val) le_rfl
  have col : momentLaneColumn p.k l.val ≤ (2:ℝ)^walshScaledScale p.k l.val := by
    linarith only [hcol,show (0:ℝ) ≤ 2^walshScaledScale p.k l.val by positivity]
  unfold exactRow
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right col hm))
  unfold momentLaneColumn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hx _) (by positivity)

theorem formed_relative (lg : 4076863488 ≤ Nat.clog 2 (2+p.k)) (hm : 0 ≤ M)
    (hx : ∀ i, ‖value p.k (x i)‖ ≤ M) (hs : Small x) (i : Fin (extent p)) :
    ‖value p.k (formed x i)‖ ≤ 1 + M := by
  have e := (formed_point lg x hs i).2.trans (foldCharge_le_one lg)
  refine (norm_le_norm_sub_add _ (idealFormed x i)).trans (add_le_add e ?_)
  change ‖store p (exactRow x) i‖ ≤ M
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  rw [store_physical]
  split
  · exact row_relative hm hx _ _
  · rwa [norm_zero]

def sampleAt (p : Parent) (M : ℝ) := (2:ℝ)^walshScaledScale p.k (walshRepairChecks p.k) *
  (widthGain p * M)

theorem sample_relative (hm : 0 ≤ M) (hx : ∀ i, ‖value p.k (x i)‖ ≤ M) :
    checkCap (checks x) (sampleAt p M) := by
  intro a part l
  have hv (i : Address p) : ‖idealLine x a l i‖ ≤ M := by
    change ‖store p (exactRow x) (checkSlot (a.1,i,a.2.2) l)‖ ≤ _
    rw [store_at]
    exact row_relative hm hx _ _
  have h := spectrum_bound (idealLine x a l) a.2.1 hv
  unfold checks sampleAt
  rw [← ideal_sample,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^walshScaledScale p.k l.val)]
  refine mul_le_mul ?_ (le_trans ?_ h) (abs_nonneg _) (by positivity)
  · apply pow_le_pow_right₀ (by norm_num)
    unfold walshScaledScale
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ l.isLt.le)) _
  · cases part
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _

#print axioms formed_relative
#print axioms sample_relative
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
