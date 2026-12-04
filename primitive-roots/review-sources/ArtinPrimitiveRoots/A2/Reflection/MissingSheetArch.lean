import ArtinPrimitiveRoots.A2.Reflection.MissingSheetComplex

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
def reflectionAux_rf_t5_arch_factor (c : ℝ) (z : ℂ) : ℂ :=
  (Complex.normSq z : ℂ) * ArtinPrimitiveRoots.A1.omegaAng 1 z *
    (ArtinPrimitiveRoots.A1.besselK (1 / 3) (c * ‖z‖) : ℂ)

theorem reflectionAux_rf_t5_arch_factor_sheetHyp (c : ℝ) (hc : 0 < c) :
    SheetHypC (1 / 3) (reflectionAux_rf_t5_arch_factor c) := by
  let a : ℝ := c / (4 * Real.pi)
  have ha : 0 < a := div_pos hc (by positivity)
  let base : ℂ → ℂ := fun z => (Complex.normSq z : ℂ) *
    ArtinPrimitiveRoots.A1.omegaAng 1 z *
      (ArtinPrimitiveRoots.A1.besselK (1 / 3) (4 * Real.pi * ‖z‖) : ℂ)
  have hbase : SheetHypC (1 / 3) base := by
    simpa [base, mul_assoc] using
      (ArtinPrimitiveRoots.A1.Theta.sheetHypC_bessel 1 (by norm_num) (1 : ℂ))
  have hdil := reflectionAux_rf_sheetHypC_dilate a ha base hbase
  have hscaled := reflectionAux_rf_sheetHypC_const_mul (((a⁻¹) ^ 2 : ℝ) : ℂ)
    (fun z => base ((a : ℂ) * z)) hdil
  have hEq : (fun z => (((a⁻¹) ^ 2 : ℝ) : ℂ) * base ((a : ℂ) * z)) =
      reflectionAux_rf_t5_arch_factor c := by
    funext z
    by_cases hz : z = 0
    · subst z
      simp [reflectionAux_rf_t5_arch_factor, base]
    · have hnorm : ‖(a : ℂ) * z‖ = a * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hnormSq : Complex.normSq ((a : ℂ) * z) = a ^ 2 * Complex.normSq z := by
        calc
          Complex.normSq ((a : ℂ) * z) = Complex.normSq (a : ℂ) * Complex.normSq z :=
            Complex.normSq_mul _ _
          _ = a ^ 2 * Complex.normSq z := by rw [Complex.normSq_ofReal]; ring
      have hangle : ArtinPrimitiveRoots.A1.omegaAng 1 ((a : ℂ) * z) =
          ArtinPrimitiveRoots.A1.omegaAng 1 z := by
        unfold ArtinPrimitiveRoots.A1.omegaAng
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        have hzN : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        rw [hnorm, Complex.ofReal_mul]
        simp only [zpow_one]
        field_simp [haC, hzN]
      have harg : 4 * Real.pi * (a * ‖z‖) = c * ‖z‖ := by
        dsimp [a]
        field_simp [Real.pi_ne_zero]
      have hcoeff : ((a⁻¹) ^ 2) * a ^ 2 = 1 := by
        field_simp [ha.ne']
      have hcoefR : (a⁻¹) ^ 2 * (a ^ 2 * Complex.normSq z) = Complex.normSq z := by
        calc
          _ = ((a⁻¹) ^ 2 * a ^ 2) * Complex.normSq z := by ring
          _ = Complex.normSq z := by rw [hcoeff, one_mul]
      dsimp [reflectionAux_rf_t5_arch_factor, base]
      rw [hnormSq, hangle, hnorm, harg]
      calc
        _ = (((a⁻¹) ^ 2 * (a ^ 2 * Complex.normSq z) : ℝ) : ℂ) *
            ArtinPrimitiveRoots.A1.omegaAng 1 z *
            (ArtinPrimitiveRoots.A1.besselK (1 / 3) (c * ‖z‖) : ℂ) := by
              push_cast
              ring
        _ = (Complex.normSq z : ℂ) * ArtinPrimitiveRoots.A1.omegaAng 1 z *
            (ArtinPrimitiveRoots.A1.besselK (1 / 3) (c * ‖z‖) : ℂ) := by
              rw [hcoefR]
  simpa only [hEq] using hscaled


end Reflection

end ArtinPrimitiveRoots.A2
