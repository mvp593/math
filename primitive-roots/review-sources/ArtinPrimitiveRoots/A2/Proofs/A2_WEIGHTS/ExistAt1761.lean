import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1578

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pComplexMellin_radialIter (n : ℕ) (g : SchwartzMap ℂ ℂ)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ z : ℂ, pRadialIter n g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC) =
      (-s) ^ n * ∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC := by
  induction n with
  | zero => simp [pRadialIter]
  | succ n ih =>
      simp only [pRadialIter]
      rw [pComplexMellin_euler (pRadialIter n g) s hs, ih]
      ring

theorem pComplexWeighted_integral_strip_le (g : SchwartzMap ℂ ℂ)
    (l r σ : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hσl : l ≤ σ) (hσr : σ ≤ r) :
    (∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ σ ∂A1.Theta.mulHaarC) ≤
      (∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ l ∂A1.Theta.mulHaarC) +
        ∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ r ∂A1.Theta.mulHaarC := by
  have hσ : 0 < σ := lt_of_lt_of_le hl hσl
  have hL := ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable g l hl
  have hR := ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable g r
    (lt_of_lt_of_le hl hlr)
  have hS := ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable g σ hσ
  have hsum : Integrable (fun z : ℂ =>
      ‖g z‖ * Complex.normSq z ^ l + ‖g z‖ * Complex.normSq z ^ r)
      A1.Theta.mulHaarC := hL.add hR
  have hpoint (z : ℂ) :
      ‖g z‖ * Complex.normSq z ^ σ ≤
        ‖g z‖ * Complex.normSq z ^ l + ‖g z‖ * Complex.normSq z ^ r := by
    have hq : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    by_cases hq0 : Complex.normSq z = 0
    · simp [hq0, hσ.ne', hl.ne', (lt_of_lt_of_le hl hlr).ne']
    · have hqpos : 0 < Complex.normSq z := lt_of_le_of_ne hq (Ne.symm hq0)
      by_cases hq1 : Complex.normSq z ≤ 1
      · have hp := Real.rpow_le_rpow_of_exponent_ge hqpos hq1 hσl
        calc
          ‖g z‖ * Complex.normSq z ^ σ ≤ ‖g z‖ * Complex.normSq z ^ l :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_right
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq r))
      · have hqge : 1 ≤ Complex.normSq z := le_of_not_ge hq1
        have hp := Real.rpow_le_rpow_of_exponent_le hqge hσr
        calc
          ‖g z‖ * Complex.normSq z ^ σ ≤ ‖g z‖ * Complex.normSq z ^ r :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_of_le
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq l)) le_rfl
  exact (integral_mono_ae hS hsum (Filter.Eventually.of_forall hpoint)).trans_eq
    (integral_add hL hR)

theorem pComplexMellin_norm_bound (g : SchwartzMap ℂ ℂ) (s : ℂ)
    (hs : 0 < s.re) :
    ‖∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC‖ ≤
      ∫ z : ℂ, ‖g z‖ * Complex.normSq z ^ s.re ∂A1.Theta.mulHaarC := by
  have hInt := pComplexCpow_integrable g s hs
  calc
    _ ≤ ∫ z : ℂ, ‖g z * (Complex.normSq z : ℂ) ^ s‖ ∂A1.Theta.mulHaarC :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [norm_mul, pComplexCpow_norm s hs z]


end ArtinPrimitiveRoots.Proofs.a2_weights_p
