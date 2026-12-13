/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeExactSolve
import AdaptiveWalshStrokeRepairBound

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private rho from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {n : ℕ} {δ : ℝ}

abbrev Series (p : Parent) (n : ℕ) := Fin n → Address p → ℚ

def Near (p : Parent) {n : ℕ} (x y : Series p n) (δ : ℝ) := ∀ b z, ‖(x b z : ℝ) - y b z‖ ≤ δ

theorem Near.transform {x y : Series p n} (h : Near p x y δ) :
    Near p (walshCheckSample x) (walshCheckSample y) (widthGain p * δ) := by
  intro b z
  let u : Address p → ℂ := fun i => ((x b i - y b i : ℚ) : ℂ)
  have hu (i : Address p) : ‖u i‖ ≤ δ := by
    rw [show u i = (((x b i - y b i : ℚ) : ℝ) : ℂ) by simp [u],Complex.norm_real,Rat.cast_sub]
    exact h b i
  have eq : (spectrum p *ᵥ u) z = ((walshCheckSample x b z : ℝ) - walshCheckSample y b z : ℝ) := by
    rw [walshCheckSample_eq_sum,walshCheckSample_eq_sum,Matrix.mulVec,dotProduct]
    rw [Complex.ofReal_sub,Complex.ofReal_ratCast,Complex.ofReal_ratCast,Rat.cast_sum,Rat.cast_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [spectrum_coeff,u,Rat.cast_sub,Rat.cast_mul,mul_sub]
  have m := spectrum_bound u z hu
  rw [eq,Complex.norm_real] at m
  exact m

def momentGain (k : ℕ) := (walshShiftCount k : ℝ) * ((walshShiftCount k : ℝ)+1)^walshRepairChecks k

theorem weighted_gap {m : ℕ} (c x y : Fin n → ℚ) (B : ℝ) (hd : 0 ≤ δ)
    (hc : ∀ j, ‖(c j : ℝ)‖ ≤ B) (h : ∀ j, ‖(x j : ℝ) - y j‖ ≤ δ) (hn : n ≤ m) (hb : 0 ≤ B) :
    ‖((∑ j, c j * x j : ℚ) : ℝ) - ((∑ j, c j * y j : ℚ) : ℝ)‖ ≤ (m:ℝ)*B*δ := by
  rw [Rat.cast_sum,Rat.cast_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, B*δ := by
      apply Finset.sum_le_sum; intro j _
      rw [Rat.cast_mul,Rat.cast_mul,← mul_sub,norm_mul]
      exact mul_le_mul (hc j) (h j) (norm_nonneg _) hb
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (mul_nonneg hb hd)

theorem power_cap {k : ℕ} (b : Shift k) (l : Check k) :
    ‖(((b.val:ℚ)^l.val : ℚ) : ℝ)‖ ≤ ((walshShiftCount k : ℝ)+1)^walshRepairChecks k := by
  rw [Rat.cast_pow,Rat.cast_natCast,norm_pow,Real.norm_natCast]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr b.isLt.le).trans
    (le_add_of_nonneg_right zero_le_one)) _).trans (pow_le_pow_right₀ (by simp) l.isLt.le)

theorem moment_gap {x y : Series p (walshShiftCount p.k)} (hd : 0 ≤ δ) (h : Near p x y δ)
    (z : Address p) (l : Check p.k) :
    ‖(moments x z l : ℝ) - moments y z l‖ ≤ widthGain p * (momentGain p.k * δ) := by
  rw [moments,moments,walshConversionPlan_applyAt,walshConversionPlan_applyAt]
  refine Near.transform (p := p) (δ := momentGain p.k * δ) ?_ l z
  intro i a
  exact weighted_gap (fun b : Shift p.k => (b.val:ℚ)^i.val) (fun b => x b a) (fun b => y b a)
    _ hd (fun b => power_cap b i) (fun b => h b a) le_rfl (by positivity)

#print axioms moment_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
