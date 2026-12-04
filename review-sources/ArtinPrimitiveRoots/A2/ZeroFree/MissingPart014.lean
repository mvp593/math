import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart013

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

theorem zeroFreeAux_rows_vertical_gaussian_pole_neg (x : ℝ) (hx : x < 0) :
    vertical x (fun z : ℂ => Complex.exp (z ^ 2) / z) = (-1 / 2 : ℂ) := by
  let y : ℝ := -x
  have hy : 0 < y := by dsimp [y]; linarith
  let f : ℝ → ℂ := fun t =>
    Complex.exp (((y : ℂ) + t * Complex.I) ^ 2) / ((y : ℂ) + t * Complex.I)
  have hreflect : (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding f
    simpa [Function.comp_def] using h
  have hpoint (t : ℝ) :
      Complex.exp (((x : ℂ) + t * Complex.I) ^ 2) / ((x : ℂ) + t * Complex.I) =
        -f (-t) := by
    have hline : (x : ℂ) + t * Complex.I = -((y : ℂ) + (-t) * Complex.I) := by
      apply Complex.ext <;> simp [y] <;> ring
    calc
      _ = Complex.exp ((-((y : ℂ) + (-t) * Complex.I)) ^ 2) /
          -((y : ℂ) + (-t) * Complex.I) := by rw [hline]
      _ = - (Complex.exp (((y : ℂ) + (-t) * Complex.I) ^ 2) /
          ((y : ℂ) + (-t) * Complex.I)) := by
            rw [neg_sq, div_neg]
      _ = -f (-t) := by simp [f, Complex.ofReal_neg]
  have hIntegral :
      (∫ t : ℝ, Complex.exp (((x : ℂ) + t * Complex.I) ^ 2) /
        ((x : ℂ) + t * Complex.I)) =
          -(∫ t : ℝ, Complex.exp (((y : ℂ) + t * Complex.I) ^ 2) /
            ((y : ℂ) + t * Complex.I)) := by
    calc
      _ = ∫ t : ℝ, -f (-t) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hpoint t
      _ = -(∫ t : ℝ, f (-t)) := by rw [integral_neg]
      _ = -(∫ t : ℝ, f t) := by rw [hreflect]
      _ = _ := by rfl
  have hpos := zeroFreeAux_rows_vertical_gaussian_pole_pos y hy
  have hpos' :
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, Complex.exp (((y : ℂ) + t * Complex.I) ^ 2) /
          ((y : ℂ) + t * Complex.I) = (1 / 2 : ℂ) := by
    simpa [vertical] using hpos
  unfold vertical
  rw [hIntegral]
  calc
    (1 / (2 * Real.pi) : ℂ) *
        -(∫ t : ℝ, Complex.exp (((y : ℂ) + t * Complex.I) ^ 2) /
          ((y : ℂ) + t * Complex.I)) =
        -((1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, Complex.exp (((y : ℂ) + t * Complex.I) ^ 2) /
            ((y : ℂ) + t * Complex.I)) := by ring
    _ = (-1 / 2 : ℂ) := by rw [hpos']; norm_num

theorem zeroFreeAux_rows_gaussian_pole_line_integrable (x : ℝ) (hx : x ≠ 0) :
    Integrable (fun t : ℝ => Complex.exp (((x : ℂ) + t * Complex.I) ^ 2) /
      ((x : ℂ) + t * Complex.I)) := by
  let line : ℝ → ℂ := fun t => (x : ℂ) + t * Complex.I
  have hLineRe (t : ℝ) : (line t).re = x := by simp [line]
  have hLineIm (t : ℝ) : (line t).im = t := by simp [line]
  have hLineNe (t : ℝ) : line t ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    rw [hLineRe t] at hRe
    exact hx (by simpa using hRe)
  have hLineCont : Continuous line := by fun_prop
  have hExpCont : Continuous (fun t : ℝ => Complex.exp ((line t) ^ 2)) := by fun_prop
  have hcont : Continuous (fun t : ℝ => Complex.exp ((line t) ^ 2) / line t) := by
    have hInv : Continuous (fun t : ℝ => (line t)⁻¹) := hLineCont.inv₀ hLineNe
    change Continuous ((fun t : ℝ => Complex.exp ((line t) ^ 2)) *
      (fun t : ℝ => (line t)⁻¹))
    exact hExpCont.mul hInv
  have hsq (t : ℝ) : ((line t) ^ 2).re = x ^ 2 - t ^ 2 := by
    rw [pow_two, Complex.mul_re, hLineRe, hLineIm]
    ring
  have hnorm (t : ℝ) :
      ‖Complex.exp ((line t) ^ 2) / line t‖ =
        Real.exp (x ^ 2) * Real.exp (-t ^ 2) / ‖line t‖ := by
    rw [norm_div, Complex.norm_exp, hsq, Real.exp_sub, Real.exp_neg]
    simp [div_eq_mul_inv]
  have hden (t : ℝ) : |x| ≤ ‖line t‖ := by
    simpa only [hLineRe] using (Complex.abs_re_le_norm (line t))
  have hmajorant (t : ℝ) :
      ‖Complex.exp ((line t) ^ 2) / line t‖ ≤
        (Real.exp (x ^ 2) / |x|) * Real.exp (-t ^ 2) := by
    rw [hnorm]
    have hxabs : 0 < |x| := abs_pos.mpr hx
    calc
      _ ≤ Real.exp (x ^ 2) * Real.exp (-t ^ 2) / |x| :=
        div_le_div_of_nonneg_left (by positivity) hxabs (hden t)
      _ = _ := by ring
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num : 0 < (1 : ℝ)))
  have hbound : Integrable
      (fun t : ℝ => (Real.exp (x ^ 2) / |x|) * Real.exp (-t ^ 2)) :=
    hgauss.const_mul (Real.exp (x ^ 2) / |x|)
  apply hbound.mono' hcont.aestronglyMeasurable
  filter_upwards [] with t
  exact hmajorant t

theorem zeroFreeAux_rows_vertical_simple_pole_decomp (a b : ℝ) (res : ℂ)
    (F G K : ℂ → ℂ)
    (hab : a ≤ b)
    (hGdiff : DifferentiableOn ℂ G {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hGA : Integrable (fun t : ℝ => G ((a : ℂ) + t * Complex.I)))
    (hGB : Integrable (fun t : ℝ => G ((b : ℂ) + t * Complex.I)))
    (hKA : Integrable (fun t : ℝ => K ((a : ℂ) + t * Complex.I)))
    (hKB : Integrable (fun t : ℝ => K ((b : ℂ) + t * Complex.I)))
    (hbot : Tendsto (fun T : ℝ =>
      ∫ x : ℝ in a..b, G ((x : ℂ) + (-T) * Complex.I)) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ =>
      ∫ x : ℝ in a..b, G ((x : ℂ) + T * Complex.I)) atTop (𝓝 0))
    (hFA : ∀ t : ℝ, F ((a : ℂ) + t * Complex.I) =
      G ((a : ℂ) + t * Complex.I) + res * K ((a : ℂ) + t * Complex.I))
    (hFB : ∀ t : ℝ, F ((b : ℂ) + t * Complex.I) =
      G ((b : ℂ) + t * Complex.I) + res * K ((b : ℂ) + t * Complex.I))
    (hKvalueA : vertical a K = (-1 / 2 : ℂ))
    (hKvalueB : vertical b K = (1 / 2 : ℂ)) :
    vertical b F = vertical a F + res := by
  have hshift := OAI.SevenEighths.Continuation.vertical_integral_eq_of_horizontal_vanish
    G hab hGdiff hGA hGB hbot htop
  have hGvertical : vertical b G = vertical a G := by
    unfold vertical
    rw [hshift.symm]
  have hlineA :
      (∫ t : ℝ, F ((a : ℂ) + t * Complex.I)) =
        (∫ t : ℝ, G ((a : ℂ) + t * Complex.I)) +
          res * ∫ t : ℝ, K ((a : ℂ) + t * Complex.I) := by
    calc
      _ = ∫ t : ℝ,
          G ((a : ℂ) + t * Complex.I) + res * K ((a : ℂ) + t * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hFA t
      _ = _ := by
        rw [integral_add hGA (hKA.const_mul res), integral_const_mul]
  have hlineB :
      (∫ t : ℝ, F ((b : ℂ) + t * Complex.I)) =
        (∫ t : ℝ, G ((b : ℂ) + t * Complex.I)) +
          res * ∫ t : ℝ, K ((b : ℂ) + t * Complex.I) := by
    calc
      _ = ∫ t : ℝ,
          G ((b : ℂ) + t * Complex.I) + res * K ((b : ℂ) + t * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hFB t
      _ = _ := by
        rw [integral_add hGB (hKB.const_mul res), integral_const_mul]
  have hVdecompA : vertical a F = vertical a G + res * vertical a K := by
    unfold vertical
    rw [hlineA]
    ring
  have hVdecompB : vertical b F = vertical b G + res * vertical b K := by
    unfold vertical
    rw [hlineB]
    ring
  calc
    vertical b F = vertical b G + res * vertical b K := hVdecompB
    _ = vertical a G + res * vertical a K + res := by
      rw [hGvertical, hKvalueB, hKvalueA]
      norm_num
      ring
    _ = vertical a F + res := by rw [← hVdecompA]

theorem zeroFreeAux_rows_regularize_simple_pole (a b p : ℝ) (A F : ℂ → ℂ)
    (hap : a < p) (hpb : p < b)
    (hA : DifferentiableOn ℂ A {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ p → F z = A z / (z - p)) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z : ℂ | a ≤ z.re ∧ z.re ≤ b} ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ p →
        F z = G z + A p * Complex.exp ((z - p) ^ 2) / (z - p) := by
  let strip : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b}
  let E : ℂ → ℂ := fun z => Complex.exp ((z - p) ^ 2)
  let N : ℂ → ℂ := fun z => A z - A p * E z
  let G : ℂ → ℂ := dslope N p
  have hEdiff : Differentiable ℂ E := by fun_prop
  have hNdiff : DifferentiableOn ℂ N strip := by
    change DifferentiableOn ℂ (fun z => A z - A p * E z) strip
    exact hA.sub (hEdiff.differentiableOn.const_mul (A p))
  have hstripN : strip ∈ 𝓝 (p : ℂ) := by
    apply Filter.mem_of_superset
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
          (show a < (p : ℂ).re ∧ (p : ℂ).re < b by simpa using ⟨hap, hpb⟩))
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hGdiff : DifferentiableOn ℂ G strip := by
    exact (Complex.differentiableOn_dslope hstripN).2 hNdiff
  have hNp : N p = 0 := by simp [N, E]
  have hGform (z : ℂ) (hz : z ≠ p) : G z = (N z - N p) / (z - p) := by
    dsimp [G]
    rw [dslope_of_ne N hz, slope_def_field]
  refine ⟨G, ?_, ?_⟩
  · simpa [strip] using hGdiff
  · intro z hzl hzr hzp
    rw [hF z hzl hzr hzp, hGform z hzp, hNp]
    dsimp [N, E]
    field_simp [sub_ne_zero.mpr hzp]
    ring


end ZeroFree

end ArtinPrimitiveRoots.A2
