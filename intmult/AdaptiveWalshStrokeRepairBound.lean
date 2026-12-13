/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCorrection

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {p : Parent}

def widthGain (p : Parent) := Real.sqrt (Fintype.card (Address p))

theorem spectrum_bound (u : Address p → ℂ) (z : Address p) {C : ℝ} (h : ∀ i, ‖u i‖ ≤ C) :
    ‖(spectrum p *ᵥ u) z‖ ≤ widthGain p * C := by
  have hm : spectrum p = (Plan.walshMatrix (A p.k) (H p.k p.s)).map (algebraMap ℚ ℂ) := by
    ext i j; exact spectrum_coeff _ _
  have hn := (norm_nonneg _).trans (h z)
  let x : Row p := WithLp.toLp 2 u
  have hx : ‖x‖ ≤ widthGain p * C := by
    unfold widthGain
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    exact sum_norm_sq_le_of_bound u C hn h
  have iso := norm_matrix_unitary _ (walshComplex_unitary (A p.k) (H p.k p.s)) x
  rw [hm]
  exact (PiLp.norm_apply_le _ z).trans (iso.le.trans hx)

def samplePeak (p : Parent) := (2:ℝ)^walshScaledScale p.k (walshRepairChecks p.k) *
  (widthGain p * (2:ℝ)^(16*p.k))

theorem sample_bound (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (x : p.Bank) (hx : Small x)
    (a : Place p) (part : Bool) (l : Check p.k) : ‖(checks x a part l : ℝ)‖ ≤ samplePeak p := by
  have hv (i : Address p) : ‖idealLine x a l i‖ ≤ (2:ℝ)^(16*p.k) := by
    change ‖store p (exactRow x) (checkSlot (a.1,i,a.2.2) l)‖ ≤ _
    rw [store_at]
    exact (le_add_of_nonneg_right (by unfold foldCharge; positivity : 0 ≤ foldCharge p.k)).trans
      (row_budget hlog x hx l _).2
  have h := spectrum_bound (idealLine x a l) a.2.1 hv
  unfold checks samplePeak
  rw [← ideal_sample,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^walshScaledScale p.k l.val)]
  refine mul_le_mul ?_ (le_trans ?_ h) (abs_nonneg _) (by positivity)
  · apply pow_le_pow_right₀ (by norm_num)
    unfold walshScaledScale
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ l.isLt.le)) _
  · cases part
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _

def checkCap (x : Checks p) (S : ℝ) := ∀ a part l, ‖(x a part l : ℝ)‖ ≤ S

theorem aim_bound {x y : Checks p} {S T : ℝ} (hx : checkCap x S) (hy : checkCap y T)
    (a : Place p) (r : Bool) (l : Check p.k) (part : Bool) :
    |(aim a r l (x a) (y a) part : ℝ)| ≤ residual p.k S T := by
  have h := StrokeKernel.read_gap (nodeSigns p a) r l (x a part) (y a part) 0 0 (d := S) (e := T)
    (by simpa using hx a part) (by simpa using hy a part)
  have zero : StrokeKernel.read (nodeSigns p a) r l 0 0 = 0 := by rw [StrokeKernel.row]; simp
  simpa only [aim,residual,zero,Rat.cast_zero,sub_zero,Real.norm_eq_abs] using h

theorem inverse_bound {x y : Checks p} {S T : ℝ} (hx : checkCap x S) (hy : checkCap y T)
    (r : Bool) (a : Place p) (l : Check p.k) :
    ‖inverseCell x y r a l‖ ≤ widthGain p * (2 * residual p.k S T) := by
  unfold inverseCell
  apply spectrum_bound
  intro i
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (aim_bound hx hy (a.1,i,a.2.2) r l true) (aim_bound hx hy (a.1,i,a.2.2) r l false))

#print axioms sample_bound
#print axioms inverse_bound
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
