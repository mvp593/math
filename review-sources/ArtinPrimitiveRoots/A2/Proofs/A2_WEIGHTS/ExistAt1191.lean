import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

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

theorem pComplexCpow_norm (s : ℂ) (hs : 0 < s.re) (z : ℂ) :
    ‖(Complex.normSq z : ℂ) ^ s‖ = Complex.normSq z ^ s.re := by
  by_cases hz : z = 0
  · subst z
    simpa only [Complex.normSq_zero, Complex.ofReal_zero] using
      (Complex.norm_cpow_eq_rpow_re_of_nonneg (x := 0) (y := s) (by norm_num)
        (ne_of_gt hs))
  · exact Complex.norm_cpow_eq_rpow_re_of_pos (Complex.normSq_pos.mpr hz) s

theorem pComplexCpow_integrable (g : SchwartzMap ℂ ℂ) (s : ℂ)
    (hs : 0 < s.re) :
    Integrable (fun z : ℂ => g z * (Complex.normSq z : ℂ) ^ s) A1.Theta.mulHaarC := by
  have hpowCont : Continuous (fun z : ℂ => (Complex.normSq z : ℂ) ^ s) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (Complex.continuousAt_ofReal_cpow_const (Complex.normSq z) s (Or.inl hs)).comp
      Complex.continuous_normSq.continuousAt
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ => g z * (Complex.normSq z : ℂ) ^ s) A1.Theta.mulHaarC :=
    (g.continuous.mul hpowCont).aestronglyMeasurable
  have hnorm (z : ℂ) :
      ‖g z * (Complex.normSq z : ℂ) ^ s‖ =
        ‖g z‖ * Complex.normSq z ^ s.re := by
    rw [norm_mul, pComplexCpow_norm s hs z]
  have hreal := ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable
    g s.re hs
  have hnormInt : Integrable
      (fun z : ℂ => ‖g z * (Complex.normSq z : ℂ) ^ s‖) A1.Theta.mulHaarC :=
    hreal.congr (Filter.Eventually.of_forall fun z => (hnorm z).symm)
  exact (integrable_norm_iff hmeas).1 hnormInt

theorem pFiniteCpow_norm {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (s : ℂ) (hs : 0 < s.re) (y : v.adicCompletion F) :
    ‖(absFin v y : ℂ) ^ s‖ = absFin v y ^ s.re := by
  have hy0 : 0 ≤ absFin v y := by
    rw [Theta.absFin_eq_norm]
    exact norm_nonneg _
  by_cases hy : absFin v y = 0
  · rw [hy]
    change ‖(0 : ℂ) ^ s‖ = (0 : ℝ) ^ s.re
    exact Complex.norm_cpow_eq_rpow_re_of_nonneg (x := 0) (y := s) (by norm_num)
      (ne_of_gt hs)
  · exact Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne hy0 (Ne.symm hy)) s

theorem pFiniteCpow_integrable {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (μ : Theta.LocHaar v) (f : v.adicCompletion F → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun y => f y * (absFin v y : ℂ) ^ s) (Theta.mulHaarFin μ) := by
  have hAbsCont : Continuous (absFin v) := by
    have hEq : absFin v = fun y : v.adicCompletion F => ‖y‖ := by
      funext y
      exact Theta.absFin_eq_norm v y
    rw [hEq]
    exact continuous_norm
  have hpowCont : Continuous (fun y => (absFin v y : ℂ) ^ s) := by
    apply continuous_iff_continuousAt.2
    intro y
    exact (Complex.continuousAt_ofReal_cpow_const (absFin v y) s (Or.inl hs)).comp
      hAbsCont.continuousAt
  have hmeas : AEStronglyMeasurable
      (fun y => f y * (absFin v y : ℂ) ^ s) (Theta.mulHaarFin μ) :=
    (hf.mul hpowCont).aestronglyMeasurable
  have hreal := ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
    v μ f hf hfc s.re hs
  have hnorm (y : v.adicCompletion F) :
      ‖f y * (absFin v y : ℂ) ^ s‖ = ‖f y‖ * absFin v y ^ s.re := by
    rw [norm_mul, pFiniteCpow_norm v s hs y]
  have hnormInt : Integrable
      (fun y => ‖f y * (absFin v y : ℂ) ^ s‖) (Theta.mulHaarFin μ) :=
    hreal.congr (Filter.Eventually.of_forall fun y => (hnorm y).symm)
  exact (integrable_norm_iff hmeas).1 hnormInt


end ArtinPrimitiveRoots.Proofs.a2_weights_p
