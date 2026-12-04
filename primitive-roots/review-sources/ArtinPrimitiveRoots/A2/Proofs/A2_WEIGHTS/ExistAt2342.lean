import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1191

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

theorem pFiniteWeighted_integral_strip_le {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (μ : Theta.LocHaar v) (f : v.adicCompletion F → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (l r σ : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hσl : l ≤ σ) (hσr : σ ≤ r) :
    (∫ y, ‖f y‖ * absFin v y ^ σ ∂Theta.mulHaarFin μ) ≤
      (∫ y, ‖f y‖ * absFin v y ^ l ∂Theta.mulHaarFin μ) +
        ∫ y, ‖f y‖ * absFin v y ^ r ∂Theta.mulHaarFin μ := by
  have hσ : 0 < σ := lt_of_lt_of_le hl hσl
  have hL := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc l hl
  have hR := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc r (lt_of_lt_of_le hl hlr)
  have hS := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc σ hσ
  have hsum : Integrable (fun y => ‖f y‖ * absFin v y ^ l + ‖f y‖ * absFin v y ^ r)
      (Theta.mulHaarFin μ) := hL.add hR
  have hpoint (y : v.adicCompletion F) :
      ‖f y‖ * absFin v y ^ σ ≤
        ‖f y‖ * absFin v y ^ l + ‖f y‖ * absFin v y ^ r := by
    have hq : 0 ≤ absFin v y := by rw [Theta.absFin_eq_norm]; positivity
    by_cases hq0 : absFin v y = 0
    · simp [hq0, hσ.ne', hl.ne', (lt_of_lt_of_le hl hlr).ne']
    · have hqpos : 0 < absFin v y := lt_of_le_of_ne hq (Ne.symm hq0)
      by_cases hq1 : absFin v y ≤ 1
      · have hp := Real.rpow_le_rpow_of_exponent_ge hqpos hq1 hσl
        calc
          ‖f y‖ * absFin v y ^ σ ≤ ‖f y‖ * absFin v y ^ l :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_right
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq r))
      · have hqge : 1 ≤ absFin v y := le_of_not_ge hq1
        have hp := Real.rpow_le_rpow_of_exponent_le hqge hσr
        calc
          ‖f y‖ * absFin v y ^ σ ≤ ‖f y‖ * absFin v y ^ r :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_of_le
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq l)) le_rfl
  exact (integral_mono_ae hS hsum (Filter.Eventually.of_forall hpoint)).trans_eq
    (integral_add hL hR)

theorem pFiniteMellin_norm_bound {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (μ : Theta.LocHaar v) (f : v.adicCompletion F → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (s : ℂ) (hs : 0 < s.re) :
    ‖∫ y, f y * (absFin v y : ℂ) ^ s ∂Theta.mulHaarFin μ‖ ≤
      ∫ y, ‖f y‖ * absFin v y ^ s.re ∂Theta.mulHaarFin μ := by
  have hInt := pFiniteCpow_integrable v μ f hf hfc s hs
  calc
    _ ≤ ∫ y, ‖f y * (absFin v y : ℂ) ^ s‖ ∂Theta.mulHaarFin μ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [norm_mul, pFiniteCpow_norm v s hs y]

theorem pFiniteWeighted_integral_strip_le_aux {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (μ : Theta.LocHaar v) (f : v.adicCompletion F → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (l r σ : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hσl : l ≤ σ) (hσr : σ ≤ r) :
    (∫ y, ‖f y‖ * absFin v y ^ σ ∂Theta.mulHaarFin μ) ≤
      (∫ y, ‖f y‖ * absFin v y ^ l ∂Theta.mulHaarFin μ) +
        ∫ y, ‖f y‖ * absFin v y ^ r ∂Theta.mulHaarFin μ := by
  have hσ : 0 < σ := lt_of_lt_of_le hl hσl
  have hL := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc l hl
  have hR := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc r (lt_of_lt_of_le hl hlr)
  have hS := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc σ hσ
  have hsum : Integrable (fun y => ‖f y‖ * absFin v y ^ l + ‖f y‖ * absFin v y ^ r)
      (Theta.mulHaarFin μ) := hL.add hR
  have hpoint (y : v.adicCompletion F) :
      ‖f y‖ * absFin v y ^ σ ≤
        ‖f y‖ * absFin v y ^ l + ‖f y‖ * absFin v y ^ r := by
    have hq : 0 ≤ absFin v y := by rw [Theta.absFin_eq_norm]; positivity
    by_cases hq0 : absFin v y = 0
    · simp [hq0, hσ.ne', hl.ne', (lt_of_lt_of_le hl hlr).ne']
    · have hqpos : 0 < absFin v y := lt_of_le_of_ne hq (Ne.symm hq0)
      by_cases hq1 : absFin v y ≤ 1
      · have hp := Real.rpow_le_rpow_of_exponent_ge hqpos hq1 hσl
        calc
          ‖f y‖ * absFin v y ^ σ ≤ ‖f y‖ * absFin v y ^ l :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_right
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq r))
      · have hqge : 1 ≤ absFin v y := le_of_not_ge hq1
        have hp := Real.rpow_le_rpow_of_exponent_le hqge hσr
        calc
          ‖f y‖ * absFin v y ^ σ ≤ ‖f y‖ * absFin v y ^ r :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          _ ≤ _ := le_add_of_nonneg_of_le
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq l)) le_rfl
  exact (integral_mono_ae hS hsum (Filter.Eventually.of_forall hpoint)).trans_eq
    (integral_add hL hR)


end ArtinPrimitiveRoots.Proofs.a2_weights_p
