import ArtinPrimitiveRoots.A2.Reflection.MissingPart007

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
theorem reflectionAux_rf_sheetHypC_dilate {δ : ℝ} (a : ℝ) (ha : 0 < a)
    (f : ℂ → ℂ) (hf : SheetHypC δ f) :
    SheetHypC δ (fun z => f ((a : ℂ) * z)) := by
  constructor
  · have hlin : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : ℂ => (a : ℂ) * z) {z | z ≠ 0} := by fun_prop
    apply hf.1.comp hlin
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hz
  · intro j A hA
    obtain ⟨C, hC⟩ := hf.2 j A hA
    refine ⟨max C 0 * max (a ^ (2 * δ)) (a ^ (-2 * A)), ?_⟩
    intro z hz
    have haz : (a : ℂ) * z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hz
    have hderiv : ArtinPrimitiveRoots.A1.normDeriv j
        (fun z => f ((a : ℂ) * z)) z =
        ArtinPrimitiveRoots.A1.normDeriv j f ((a : ℂ) * z) := by
      unfold ArtinPrimitiveRoots.A1.normDeriv
      apply congrArg (fun g : ℝ → ℂ => iteratedDeriv j g 0)
      funext t
      congr 1
      push_cast
      ring
    have hns : Complex.normSq ((a : ℂ) * z) = a * a * Complex.normSq z := by
      simp [Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
    have hsq : a * a = a ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      ring
    have hp1 : Complex.normSq ((a : ℂ) * z) ^ δ =
        a ^ (2 * δ) * Complex.normSq z ^ δ := by
      rw [hns, Real.mul_rpow (mul_nonneg ha.le ha.le) (Complex.normSq_nonneg z)]
      rw [hsq]
      exact congrArg (fun t : ℝ => t * Complex.normSq z ^ δ)
        (Real.rpow_mul ha.le (2 : ℝ) δ).symm
    have hp2 : Complex.normSq ((a : ℂ) * z) ^ (-A) =
        a ^ (-2 * A) * Complex.normSq z ^ (-A) := by
      rw [hns, Real.mul_rpow (mul_nonneg ha.le ha.le) (Complex.normSq_nonneg z)]
      rw [hsq]
      calc
        _ = a ^ (2 * (-A)) * Complex.normSq z ^ (-A) :=
          congrArg (fun t : ℝ => t * Complex.normSq z ^ (-A))
            (Real.rpow_mul ha.le (2 : ℝ) (-A)).symm
        _ = a ^ (-2 * A) * Complex.normSq z ^ (-A) := by
          congr 1
          ring
    let r := Complex.normSq z
    have hr1 : 0 ≤ r ^ δ := Real.rpow_nonneg (Complex.normSq_nonneg z) _
    have hr2 : 0 ≤ r ^ (-A) := Real.rpow_nonneg (Complex.normSq_nonneg z) _
    have hmin : min (a ^ (2 * δ) * r ^ δ) (a ^ (-2 * A) * r ^ (-A)) ≤
        max (a ^ (2 * δ)) (a ^ (-2 * A)) * min (r ^ δ) (r ^ (-A)) := by
      by_cases hxy : r ^ δ ≤ r ^ (-A)
      · calc
          _ ≤ a ^ (2 * δ) * r ^ δ := min_le_left _ _
          _ ≤ max (a ^ (2 * δ)) (a ^ (-2 * A)) * r ^ δ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hr1
          _ = _ := by rw [min_eq_left hxy]
      · have hyx : r ^ (-A) ≤ r ^ δ := le_of_not_ge hxy
        calc
          _ ≤ a ^ (-2 * A) * r ^ (-A) := min_le_right _ _
          _ ≤ max (a ^ (2 * δ)) (a ^ (-2 * A)) * r ^ (-A) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hr2
          _ = _ := by rw [min_eq_right hyx]
    have hbase : ‖ArtinPrimitiveRoots.A1.normDeriv j f ((a : ℂ) * z)‖ ≤
        C * min (Complex.normSq ((a : ℂ) * z) ^ δ)
          (Complex.normSq ((a : ℂ) * z) ^ (-A)) := hC ((a : ℂ) * z) haz
    have hminNonneg : 0 ≤ min (Complex.normSq ((a : ℂ) * z) ^ δ)
        (Complex.normSq ((a : ℂ) * z) ^ (-A)) := by
      exact le_min (Real.rpow_nonneg (Complex.normSq_nonneg _) _)
        (Real.rpow_nonneg (Complex.normSq_nonneg _) _)
    have hscaled : min (Complex.normSq ((a : ℂ) * z) ^ δ)
        (Complex.normSq ((a : ℂ) * z) ^ (-A)) ≤
        max (a ^ (2 * δ)) (a ^ (-2 * A)) * min (r ^ δ) (r ^ (-A)) := by
      rw [hp1, hp2]
      simpa [r] using hmin
    rw [hderiv]
    calc
      _ ≤ C * min (Complex.normSq ((a : ℂ) * z) ^ δ)
          (Complex.normSq ((a : ℂ) * z) ^ (-A)) := hbase
      _ ≤ max C 0 * min (Complex.normSq ((a : ℂ) * z) ^ δ)
          (Complex.normSq ((a : ℂ) * z) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hminNonneg
      _ ≤ max C 0 * (max (a ^ (2 * δ)) (a ^ (-2 * A)) * min (r ^ δ) (r ^ (-A))) :=
        mul_le_mul_of_nonneg_left hscaled (le_max_right _ _)
      _ = max C 0 * max (a ^ (2 * δ)) (a ^ (-2 * A)) *
          min (Complex.normSq z ^ δ) (Complex.normSq z ^ (-A)) := by
        rw [← mul_assoc]

theorem reflectionAux_rf_sheetHypC_const_mul {δ : ℝ} (c : ℂ) (f : ℂ → ℂ)
    (hf : SheetHypC δ f) : SheetHypC δ (fun z => c * f z) := by
  constructor
  · exact contDiffOn_const.mul hf.1
  · intro j A hA
    obtain ⟨C, hC⟩ := hf.2 j A hA
    refine ⟨‖c‖ * C, ?_⟩
    intro z hz
    have hderiv : ArtinPrimitiveRoots.A1.normDeriv j
        (fun z => c * f z) z = c * ArtinPrimitiveRoots.A1.normDeriv j f z := by
      unfold ArtinPrimitiveRoots.A1.normDeriv
      simp
    rw [hderiv, norm_mul]
    calc
      _ ≤ ‖c‖ * (C * min (Complex.normSq z ^ δ) (Complex.normSq z ^ (-A))) :=
        mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)
      _ = ‖c‖ * C * min (Complex.normSq z ^ δ) (Complex.normSq z ^ (-A)) := by ring


end Reflection

end ArtinPrimitiveRoots.A2
