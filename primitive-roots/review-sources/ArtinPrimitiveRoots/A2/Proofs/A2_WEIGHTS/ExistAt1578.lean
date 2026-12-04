import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0740
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0884
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1091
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

theorem pExpMul_cpow (t q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((Real.exp t * q : ℝ) : ℂ) ^ s =
      Complex.exp ((t : ℂ) * s) * (q : ℂ) ^ s := by
  have he : 0 < Real.exp t := Real.exp_pos _
  have hprod : 0 < Real.exp t * q := mul_pos he hq
  have hlogProd : Complex.log ((Real.exp t * q : ℝ) : ℂ) =
      ((t + Real.log q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hprod.le, Real.log_mul he.ne' hq.ne', Real.log_exp]
  have hlogQ : Complex.log (q : ℂ) = (Real.log q : ℂ) :=
    (Complex.ofReal_log hq.le).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), hlogProd, hlogQ,
    Complex.ofReal_add, add_mul, Complex.exp_add]

theorem pCpow_mul_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s : ℂ) (hs : 0 < s.re) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  by_cases hx0 : x = 0
  · subst x
    have hsne : s ≠ 0 := by
      intro h
      subst s
      simp at hs
    simp [hsne]
  by_cases hy0 : y = 0
  · subst y
    have hsne : s ≠ 0 := by
      intro h
      subst s
      simp at hs
    simp [hsne]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hprod : 0 < x * y := mul_pos hxpos hypos
  have hlogProd : Complex.log ((x * y : ℝ) : ℂ) =
      ((Real.log x + Real.log y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hprod.le, Real.log_mul hxpos.ne' hypos.ne']
  have hlogX : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log hxpos.le).symm
  have hlogY : Complex.log (y : ℂ) = (Real.log y : ℂ) :=
    (Complex.ofReal_log hypos.le).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne'), hlogProd,
    hlogX, hlogY, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem pCpow_finset_prod {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (z : ℂ) (hz : 0 < z.re) :
    ((∏ i ∈ s, q i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (q i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hqS : ∀ j ∈ s, 0 ≤ q j := fun j hj =>
        hq j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      rw [pCpow_mul_nonneg (q i) (∏ j ∈ s, q j) (hq i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun j hj => hqS j hj) z hz]
      rw [ih hqS]

theorem pComplexMellin_euler (g : SchwartzMap ℂ ℂ) (s : ℂ)
    (hs : 0 < s.re) :
    (∫ z : ℂ, pEulerSchwartz g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC) =
      -s * ∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC := by
  let q : ℂ → ℝ := Complex.normSq
  let μ : Measure ℂ := A1.Theta.mulHaarC
  let F : ℝ → ℂ → ℂ := fun t z =>
    g ((Real.exp (t / 2) : ℂ) * z) * (q z : ℂ) ^ s
  let F' : ℝ → ℂ → ℂ := fun t z =>
    pEulerSchwartz g ((Real.exp (t / 2) : ℂ) * z) * (q z : ℂ) ^ s
  have hpowCont : Continuous (fun z : ℂ => (q z : ℂ) ^ s) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (Complex.continuousAt_ofReal_cpow_const (q z) s (Or.inl hs)).comp
      Complex.continuous_normSq.continuousAt
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    apply ((g.continuous.comp ?_).mul hpowCont).aestronglyMeasurable
    fun_prop
  have hF_int : Integrable (F 0) μ := by
    convert pComplexCpow_integrable g s hs using 1 <;> ext z <;> simp [F, q]
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    apply ((pEulerSchwartz g).continuous.comp ?_ |>.mul hpowCont).aestronglyMeasurable
    fun_prop
  obtain ⟨C, hC, hscale⟩ := pRadialSchwartzWeightBound_uniformScale
    (pEulerSchwartz g) s.re 1 hs (by norm_num)
  let B : ℂ → ℝ := fun z => C * bridgeComplexMajorant s.re z
  have hB : Integrable B μ := by
    dsimp [B]
    exact (bridgeComplexMajorant_integrable s.re hs).const_mul C
  have hbound : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t z‖ ≤ B z := by
    filter_upwards with z
    intro t ht
    have ht' : |t| ≤ 1 := by
      have ht'' : dist t 0 < 1 := by simpa [Metric.mem_ball] using ht
      simpa [Real.dist_eq] using ht''.le
    have h := hscale t ht' z
    simpa [F', B, q, Complex.norm_mul, pComplexCpow_norm s hs z] using h
  have hdiff : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (F · z) (F' t z) t := by
    filter_upwards with z
    intro t ht
    have hdiffAt : DifferentiableAt ℝ
        (fun u : ℝ => g ((Real.exp (u / 2) : ℂ) * z)) t := by
      fun_prop
    have hchain : HasDerivAt
        (fun u : ℝ => g ((Real.exp (u / 2) : ℂ) * z))
        (pEulerSchwartz g ((Real.exp (t / 2) : ℂ) * z)) t := by
      convert hdiffAt.hasDerivAt using 1
      exact (pEulerChain g z t).symm
    simpa [F, F'] using hchain.mul_const ((q z : ℂ) ^ s)
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hB hdiff
  have hF_scalar (t : ℝ) : ∫ z, F t z ∂μ =
      Complex.exp (-((t : ℂ) * s)) * ∫ z, g z * (q z : ℂ) ^ s ∂μ := by
    let a : ℝ := Real.exp (t / 2)
    have ha : 0 < a := Real.exp_pos _
    have hqscale (z : ℂ) : q ((a : ℂ) * z) = a ^ 2 * q z := by
      change Complex.normSq ((a : ℂ) * z) = a ^ 2 * Complex.normSq z
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      ring
    have ha2 : a ^ 2 = Real.exp t := by
      dsimp [a]
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    have hpow (z : ℂ) : (q z : ℂ) ^ s =
        Complex.exp (-((t : ℂ) * s)) * (q ((a : ℂ) * z) : ℂ) ^ s := by
      by_cases hz : z = 0
      · subst z
        have hsne : s ≠ 0 := by
          intro h
          subst s
          simp at hs
        simp [q, hsne]
      · have hqpos : 0 < q z := Complex.normSq_pos.mpr hz
        rw [hqscale, ha2]
        have hmul := pExpMul_cpow t (q z) hqpos s
        calc
          (q z : ℂ) ^ s =
              (Complex.exp (-((t : ℂ) * s)) * Complex.exp ((t : ℂ) * s)) *
                (q z : ℂ) ^ s := by
                  rw [← Complex.exp_add]
                  simp
          _ = Complex.exp (-((t : ℂ) * s)) *
                ((Real.exp t * q z : ℝ) : ℂ) ^ s := by
                  rw [hmul]
                  ring
    have hpoint (z : ℂ) : F t z =
        Complex.exp (-((t : ℂ) * s)) *
          (g ((a : ℂ) * z) * (q ((a : ℂ) * z) : ℂ) ^ s) := by
      simp only [F, q, a]
      rw [hpow]
      ring
    calc
      _ = ∫ z, Complex.exp (-((t : ℂ) * s)) *
          (g ((a : ℂ) * z) * (q ((a : ℂ) * z) : ℂ) ^ s) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            exact hpoint z
      _ = Complex.exp (-((t : ℂ) * s)) *
          ∫ z, g ((a : ℂ) * z) * (q ((a : ℂ) * z) : ℂ) ^ s ∂μ := by
            rw [integral_const_mul]
      _ = _ := by
            rw [← mulHaarC_integral_comp_smul a ha
              (fun z : ℂ => g z * (q z : ℂ) ^ s)]
            simp [μ]
  have hFfun : (fun t : ℝ => ∫ z, F t z ∂μ) =
      fun t : ℝ => Complex.exp (-((t : ℂ) * s)) *
        ∫ z, g z * (q z : ℂ) ^ s ∂μ := funext hF_scalar
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * s))) (-s) 0 := by
    convert hasDerivAt_exp_smul_const (𝕂 := ℝ) (-s) (0 : ℝ) using 1
    · ext t
      rw [← Complex.exp_eq_exp_ℂ]
      congr 1
      change -((t : ℂ) * s) = (t : ℂ) * (-s)
      ring
    · simp
  have hscalar := hexp.mul_const (∫ z, g z * (q z : ℂ) ^ s ∂μ)
  rw [hFfun] at hUnder
  have hderivEq := hUnder.2.unique hscalar
  simpa [F', q, μ] using hderivEq


end ArtinPrimitiveRoots.Proofs.a2_weights_p
