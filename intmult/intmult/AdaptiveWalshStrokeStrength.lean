/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePeaks

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 1024

theorem pencil_norm {k h : ℕ} (x : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) :
    ‖vec (pencilQ x) w b‖ ≤ (walshQueryCount k : ℝ) * ‖vec x w b‖ := by
  have zero : vec (0 : RationalRows k h) w b = 0 := by ext1; simp [vec,up]
  have out : vec (pencilQ (0 : RationalRows k h)) w b = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_matrix_unitary _ (walshComplex_unitary _ _),← spectral_eq,pencil_exact]
    apply norm_eq_zero.mpr
    ext1 i
    simp only [spectral,up,walshSharedShiftedCount_frequency]
    simp [walshCheckSample_eq_sum]
  simpa only [zero,out,sub_zero] using pencil_gain x 0 w b

variable {P : Parent} (v : View P) (s x : Panel P)

def Strong (s : Panel P) (S : ℝ) := ∀ v : View P, ‖vec (extract v s) v.w v.b‖ ≤ S

theorem Strong.small {S : ℝ} (hs : Strong s S) : Small v s (2*S) := by
  intro w b z
  apply joint_norm
  intro i
  exact (PiLp.norm_apply_le _ z).trans (hs ⟨v.g,v.t,i,w,b⟩)

def CoeffCap (k : ℕ) (C : ℝ) := ∀ n, ‖(numeratorCoeff k n : ℂ)‖ ≤ C

variable {S C X : ℝ}

theorem seed_strength (hs : Strong s S) (hc : CoeffCap P.k C)
    (safe : C * (2*S) ≤ limit P.k) :
    (∀ u, Fits u s (walshWindowDegree P.k) 0) ∧ Strong (seedR s) (C*S + unitError P) := by
  have fit (u : View P) : Fits u s (walshWindowDegree P.k) 0 := by
    intro z
    have hz : atView u (0 : Panel P) z = 0 := rfl
    rw [hz,value_zero,add_zero,norm_mul]
    exact (mul_le_mul (hc _) (Strong.small u s hs u.w u.b z) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))).trans safe
  refine ⟨fit,?_⟩
  intro u
  have e : vec (seedQ u s) u.w u.b = (numeratorCoeff P.k (walshWindowDegree P.k) : ℂ) • vec (extract u s) u.w u.b := by
    ext1 i; simp [vec,seedQ,up]
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (seed_gap u s (fit u)) ?_)
  rw [e,norm_smul]
  exact mul_le_mul (hc _) (hs u) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))

theorem affine_strength (hs : Strong s S) (hx : Strong x X) (hc : CoeffCap P.k C) (n : ℕ) :
    ‖vec (stepQ (extract v s) (extract v x) n) v.w v.b‖ ≤ (walshQueryCount P.k : ℝ) * X + C*S := by
  have e : vec (stepQ (extract v s) (extract v x) n) v.w v.b =
      vec (pencilQ (extract v x)) v.w v.b + (numeratorCoeff P.k n : ℂ) • vec (extract v s) v.w v.b := by
    ext1 i; simp [vec,stepQ,up]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((pencil_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left (hx v) (Nat.cast_nonneg _))) ?_)
  rw [norm_smul]
  exact mul_le_mul (hc _) (hs v) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))

#print axioms seed_strength
#print axioms affine_strength
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
