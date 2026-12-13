/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeIdeal
import AdaptiveWalshHornerFilm

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private beta from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024
variable {k h : ℕ} (x y : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))

def vec (x : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    EuclideanSpace ℂ (Addr (A k) h) := WithLp.toLp 2 (up (x w b))

def spectral (x : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    EuclideanSpace ℂ (Addr (A k) h) := WithLp.toLp 2 (up (walshCheckSample (x w) b))

theorem spectral_eq : spectral x w b = Matrix.toEuclideanLin (𝕜 := ℂ)
    ((Plan.walshMatrix (A k) h).map (algebraMap ℚ ℂ)) (vec x w b) := by
  ext1 i
  change ((walshCheckSample (x w) b i : ℚ) : ℂ) =
    (((Plan.walshMatrix (A k) h).map (algebraMap ℚ ℂ)) *ᵥ up (x w b)) i
  simp [walshCheckSample_eq_sum,mulVec,dotProduct,up]

theorem spectral_sub : ‖spectral x w b - spectral y w b‖ = ‖vec x w b - vec y w b‖ := by
  rw [spectral_eq,spectral_eq,← map_sub]
  exact norm_matrix_unitary _ (walshComplex_unitary _ _) _

/-- A full pencil pass costs only the query count in error gain. In
particular the Horner depth does not exponentiate the rectangle count. -/
theorem pencil_gain : ‖vec (pencilQ x) w b - vec (pencilQ y) w b‖ ≤
    (walshQueryCount k : ℝ) * ‖vec x w b - vec y w b‖ := by
  rw [← spectral_sub,← spectral_sub,pencil_exact,pencil_exact]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [spectral,PiLp.sub_apply,WithLp.ofLp_toLp,up,walshSharedShiftedCount_frequency,
    Rat.cast_mul,← mul_sub,norm_mul,Rat.cast_natCast,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast shiftedCount_le_queryCount k (walshGeneratedNodeSign i) (beta k b)

#print axioms pencil_gain
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
