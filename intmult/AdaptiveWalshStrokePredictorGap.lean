/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeImageGap

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private predictor from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 420000
variable {p : Parent} {δ : ℝ}

def predGain (p : Parent) := (2:ℝ)^walshPredictorBits p.k * widthGain p

def castRow (x : Image p) (b : Shift p.k) : Row p := WithLp.toLp 2 (fun z => (x b z : ℂ))

theorem cast_gap (s t : ℚ) : ‖(s:ℂ) - t‖ = ‖(s:ℝ) - t‖ := by
  rw [← Rat.cast_sub,← Rat.cast_sub,← Complex.ofReal_ratCast,Complex.norm_real]

theorem row_iso (x y : Image p) (b : Shift p.k) :
    ‖castRow (p := p) (walshCheckSample x) b - castRow (walshCheckSample y) b‖ =
      ‖castRow x b - castRow y b‖ := by
  let M := (Plan.walshMatrix (A p.k) (H p.k p.s)).map (algebraMap ℚ ℂ)
  have eq (u : Image p) : castRow (p := p) (walshCheckSample u) b =
      Matrix.toEuclideanLin (𝕜 := ℂ) M (castRow u b) := by
    ext1 z
    change ((walshCheckSample u b z : ℚ) : ℂ) = (M *ᵥ fun z => (u b z : ℂ)) z
    simp [walshCheckSample_eq_sum,M,mulVec,dotProduct]
  rw [eq,eq,← map_sub]
  exact norm_matrix_unitary _ (walshComplex_unitary _ _) _

theorem pred_bound (z : Address p) (b : Shift p.k) : ‖(predictor z b : ℂ)‖ ≤ (2:ℝ)^walshPredictorBits p.k := by
  rw [Complex.norm_ratCast]
  suffices |predictor z b| ≤ (2:ℚ)^walshPredictorBits p.k by exact_mod_cast this
  unfold predictor generatedWalshRepairPredictorValue walshPredictorBits
  dsimp only
  norm_cast
  exact walshCompactPredictor_abs_le p.k _ _ _ _

theorem Near.predictor {x y : Image p} (h : Near p x y δ) :
    Near p (walshGeneratedPredictor x) (walshGeneratedPredictor y) (predGain p * δ) := by
  intro b z
  have hd := (norm_nonneg _).trans (h b z)
  have hv : ‖castRow x b - castRow y b‖ ≤ widthGain p * δ := by
    unfold widthGain
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    apply sum_norm_sq_le_of_bound _ _ hd
    intro i
    exact (cast_gap (x b i) (y b i)).le.trans (h b i)
  rw [← cast_gap,predGain,mul_assoc]
  refine (PiLp.norm_apply_le (castRow (p := p) (walshGeneratedPredictor x) b -
    castRow (walshGeneratedPredictor y) b) z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2^walshPredictorBits p.k))
  rw [← row_iso,← row_iso x y]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [PiLp.sub_apply,castRow,WithLp.ofLp_toLp,walshGeneratedPredictor_frequency,
    Rat.cast_mul,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (pred_bound (p := p) i b) (norm_nonneg _)

#print axioms Near.predictor
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
