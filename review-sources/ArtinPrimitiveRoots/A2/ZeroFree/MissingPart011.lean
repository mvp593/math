import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart008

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

set_option maxHeartbeats 4000000 in
theorem zeroFreeAux_rows_small_shift_w (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 2 ≤ Z) (rows : Finset U.U)
    (huRows : ∀ u ∈ rows, u ≠ U.one) (ξ z : ℂ)
    (hξlo : 1 + δ1 ≤ ξ.re) (hξhi : ξ.re ≤ 4)
    (hz : z.re = 4 / 10) :
    vertical 4 (fun w => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) =
      vertical (3 / 1000) (fun w => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) := by
  let strip : Set ℂ := {w | 3 / 1000 ≤ w.re ∧ w.re ≤ 4}
  let G : ℂ → ℂ := fun w => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z
  obtain ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, hAeq, hAdecPos,
      hC0, hCconv, hconv, hcontrol⟩ := zeroFreeAux_rows_small_kernel_control R sd W η U HA HC hEuler ε hε
  have hGdiff : DifferentiableOn ℂ G strip := by
    change DifferentiableOn ℂ
      (fun w => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) strip
    apply DifferentiableOn.fun_sum
    intro u hu
    have hξhp : 998 / 1000 - 1 / 100000 < ξ.re := by
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith
    have hzhp : 4 / 10 - 1 / 100000 < z.re := by rw [hz]; norm_num
    exact zeroFreeAux_rows_small_kernel_differentiableOn_w R sd W η U HA HC hEuler
      Z (by positivity) u ξ z (huRows u hu) hξhp hzhp
  let Cshift : ℝ := ∑ u ∈ rows,
    C0 * Z ^ Estar ξ.re 4 z.re * (U.q u) ^ (1 / 10 + ε) *
      Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv)
  have hCshift : 0 ≤ Cshift := by
    dsimp [Cshift]
    apply Finset.sum_nonneg
    intro u hu
    have hcoef : 0 ≤ C0 * Z ^ Estar ξ.re 4 z.re * (U.q u) ^ (1 / 10 + ε) :=
      mul_nonneg
        (mul_nonneg hC0.le (Real.rpow_nonneg (by linarith : 0 ≤ Z) _))
        (Real.rpow_nonneg (le_of_lt (U.q_pos u)) _)
    exact mul_nonneg
      (mul_nonneg hcoef (Real.exp_pos _).le)
      (Real.rpow_nonneg (by positivity) _)
  have hline (x : ℝ) (hx : x ∈ Set.Icc (3 / 1000 : ℝ) 4) (t : ℝ) :
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤ Cshift * (1 + |t|) ^ (-2 : ℝ) := by
    have hxlo : 3 / 1000 ≤ x := hx.1
    have hxhi : x ≤ 4 := hx.2
    let w : ℂ := (x : ℂ) + t * Complex.I
    have hwre : w.re = x := by simp [w]
    have hwim : w.im = t := by simp [w]
    have hEstar : Estar ξ.re w.re z.re ≤ Estar ξ.re 4 z.re := by
      rw [hwre]
      norm_num [Estar, a, b, h0]
      nlinarith [hxhi]
    have hZpow : Z ^ Estar ξ.re w.re z.re ≤ Z ^ Estar ξ.re 4 z.re :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hEstar
    have hcoef (u : U.U) :
        C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) ≤
        C0 * Z ^ Estar ξ.re 4 z.re * (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) := by
      have hrest : 0 ≤ (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) := by
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (U.q_pos u).le _) (Real.exp_pos _).le)
          (Real.rpow_nonneg (by positivity) _)
      calc
        _ = (C0 * Z ^ Estar ξ.re w.re z.re) *
            ((U.q u) ^ (1 / 10 + ε) * Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Aconv)) := by ring
        _ ≤ (C0 * Z ^ Estar ξ.re 4 z.re) *
            ((U.q u) ^ (1 / 10 + ε) * Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Aconv)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZpow hC0.le) hrest
        _ = _ := by ring
    have hsumNorm := norm_sum_le rows
      (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hsumBound :
        (∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖) ≤
          ∑ u ∈ rows,
            (C0 * Z ^ Estar ξ.re 4 z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv)) *
              (1 + |t|) ^ (-2 : ℝ) := by
      exact Finset.sum_le_sum fun u hu => by
        have h := hcontrol Z hZ u (huRows u hu) ξ w z hξlo hξhi
          (by rw [hwre]; exact hxlo) (by rw [hwre]; exact hxhi)
          (by norm_num [hz]) (by norm_num [hz])
        rw [hwim] at h
        calc
          _ ≤ (C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv)) *
                (1 + |t|) ^ (-2 : ℝ) := by simpa [mul_assoc] using h
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef u) (Real.rpow_nonneg (by positivity) _)
    have hsumEq :
        (∑ u ∈ rows,
          (C0 * Z ^ Estar ξ.re 4 z.re * (U.q u) ^ (1 / 10 + ε) *
            Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv)) *
              (1 + |t|) ^ (-2 : ℝ)) = Cshift * (1 + |t|) ^ (-2 : ℝ) := by
      dsimp [Cshift]
      rw [← Finset.sum_mul]
    calc
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤
          ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
            simpa [G] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
  let E : ℝ → ℝ := fun t => (1 + |t|) ^ (-2 : ℝ)
  have hEint : Integrable E := by
    simpa [E] using zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  have hEven : ∀ t : ℝ, E (-t) = E t := by intro t; simp [E, abs_neg]
  have hineq : ∀ t : ℝ, t ≤ 1 + |t| := by
    intro t
    calc
      t ≤ |t| := le_abs_self _
      _ ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hBase : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
    tendsto_atTop_mono hineq tendsto_id
  have hLim : Tendsto E atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))).comp hBase
    have hpow' : Tendsto (fun t : ℝ => ((1 + |t|) ^ (2 : ℝ))⁻¹) atTop (𝓝 0) := by
      convert hpow using 1
      funext t
      change ((1 + |t|) ^ (2 : ℝ))⁻¹ = (1 + |t|) ^ (-(2 : ℝ))
      exact (Real.rpow_neg (by positivity : 0 ≤ 1 + |t|) (2 : ℝ)).symm
    have hEq : (fun t : ℝ => E t) = fun t => ((1 + |t|) ^ (2 : ℝ))⁻¹ := by
      funext t
      dsimp [E]
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |t|)]
    change Tendsto (fun t : ℝ => E t) atTop (𝓝 0)
    rw [hEq]
    exact hpow'
  have hab : (3 / 1000 : ℝ) ≤ 4 := by norm_num
  have hLineContinuous (x : ℝ) (hx : x ∈ Set.Icc (3 / 1000 : ℝ) 4) :
      Continuous (fun t : ℝ => G ((x : ℂ) + t * Complex.I)) := by
    apply continuousOn_univ.mp
    apply hGdiff.continuousOn.comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (x : ℂ) + t * Complex.I) Set.univ)
    intro t ht
    have hre : ((x : ℂ) + t * Complex.I).re = x := by simp
    change 3 / 1000 ≤ ((x : ℂ) + t * Complex.I).re ∧
      ((x : ℂ) + t * Complex.I).re ≤ 4
    rw [hre]
    exact hx
  have hEndpoint (x : ℝ) (hx : x ∈ Set.Icc (3 / 1000 : ℝ) 4) :
      Integrable (fun t : ℝ => G ((x : ℂ) + t * Complex.I)) := by
    apply (hEint.const_mul Cshift).mono' (hLineContinuous x hx).aestronglyMeasurable
    filter_upwards [] with t
    exact hline x hx t
  have hIntervalBound (T : ℝ) :
      ‖∫ x in (3 / 1000)..4, G ((x : ℂ) + T * Complex.I)‖ ≤
        Cshift * E T * |4 - 3 / 1000| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Set.Icc (3 / 1000 : ℝ) 4 := by
      simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx
    exact hline x hx' T
  have hTop : Tendsto
      (fun T : ℝ => ∫ x in (3 / 1000)..4, G ((x : ℂ) + T * Complex.I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hIntervalBound
      (by simpa [E] using (hLim.const_mul Cshift).mul_const |4 - 3 / 1000|)
  have hBottom : Tendsto
      (fun T : ℝ => ∫ x in (3 / 1000)..4, G ((x : ℂ) + (-T) * Complex.I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound (T : ℝ) :
        ‖∫ x in (3 / 1000)..4, G ((x : ℂ) + (-T) * Complex.I)‖ ≤
          Cshift * E T * |4 - 3 / 1000| := by
      calc
        _ ≤ Cshift * E (-T) * |4 - 3 / 1000| := by
          simpa [Complex.ofReal_neg] using hIntervalBound (-T)
        _ = _ := by rw [hEven]
    exact squeeze_zero (fun _ => norm_nonneg _) hbound
      (by simpa [E] using (hLim.const_mul Cshift).mul_const |4 - 3 / 1000|)
  have hshift := OAI.SevenEighths.Continuation.vertical_integral_eq_of_horizontal_vanish
    G hab hGdiff (hEndpoint (3 / 1000) ⟨le_rfl, by norm_num⟩)
    (hEndpoint 4 ⟨by norm_num, le_rfl⟩) hBottom hTop
  unfold vertical
  exact congrArg (fun v : ℂ => (1 / (2 * Real.pi) : ℂ) * v) hshift.symm

theorem zeroFreeAux_rows_small_shift_xi (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 2 ≤ Z) (rows : Finset U.U)
    (huRows : ∀ u ∈ rows, u ≠ U.one) (w z : ℂ)
    (hw : w.re = 3 / 1000) (hz : z.re = 4 / 10) :
    vertical 4 (fun ξ => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) =
      vertical (1 + δ1) (fun ξ => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) := by
  let strip : Set ℂ := {ξ | 1 + δ1 ≤ ξ.re ∧ ξ.re ≤ 4}
  let G : ℂ → ℂ := fun ξ => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z
  obtain ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, hAeq, hAdecPos,
      hC0, hCconv, hconv, hcontrol⟩ := zeroFreeAux_rows_small_kernel_control R sd W η U HA HC hEuler ε hε
  have hGdiff : DifferentiableOn ℂ G strip := by
    change DifferentiableOn ℂ
      (fun ξ => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) strip
    apply DifferentiableOn.fun_sum
    intro u hu
    have hwhp : 3 / 1000 - 1 / 100000 < w.re := by rw [hw]; norm_num
    have hzhp : 4 / 10 - 1 / 100000 < z.re := by rw [hz]; norm_num
    exact zeroFreeAux_rows_small_kernel_differentiableOn_xi R sd W η U HA HC hEuler
      Z (by positivity) u w z hwhp hzhp
  let Cshift : ℝ := ∑ u ∈ rows,
    C0 * Z ^ Estar 4 w.re z.re * (U.q u) ^ (1 / 10 + ε) *
      (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)
  have hCshift : 0 ≤ Cshift := by
    dsimp [Cshift]
    apply Finset.sum_nonneg
    intro u hu
    have hCZ : 0 ≤ C0 * Z ^ Estar 4 w.re z.re :=
      mul_nonneg hC0.le (Real.rpow_nonneg (by linarith : 0 ≤ Z) _)
    have hq : 0 ≤ (U.q u) ^ (1 / 10 + ε) :=
      Real.rpow_nonneg (le_of_lt (U.q_pos u)) _
    have hpz : 0 ≤ (1 + |z.im|) ^ (-Aconv) :=
      Real.rpow_nonneg (by positivity) _
    have hpw : 0 ≤ (1 + |w.im|) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (mul_nonneg hCZ hq) hpz) hpw
  have hline (x : ℝ) (hx : x ∈ Set.Icc (1 + δ1 : ℝ) 4) (t : ℝ) :
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤
        Cshift * Real.exp (-((t + z.im) ^ 2)) := by
    have hxlo : 1 + δ1 ≤ x := hx.1
    have hxhi : x ≤ 4 := hx.2
    let ξ : ℂ := (x : ℂ) + t * Complex.I
    have hξre : ξ.re = x := by simp [ξ]
    have hξim : ξ.im = t := by simp [ξ]
    have hEstar : Estar ξ.re w.re z.re ≤ Estar 4 w.re z.re := by
      rw [hξre]
      norm_num [Estar, a, b, h0]
      nlinarith [hxhi]
    have hZpow : Z ^ Estar ξ.re w.re z.re ≤ Z ^ Estar 4 w.re z.re :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hEstar
    have hcoef (u : U.U) :
        C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) ≤
        C0 * Z ^ Estar 4 w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
      have hrest : 0 ≤ (U.q u) ^ (1 / 10 + ε) *
          (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) :=
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (U.q_pos u).le _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (by positivity) _)
      calc
        _ = (C0 * Z ^ Estar ξ.re w.re z.re) *
            ((U.q u) ^ (1 / 10 + ε) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by ring
        _ ≤ (C0 * Z ^ Estar 4 w.re z.re) *
            ((U.q u) ^ (1 / 10 + ε) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZpow hC0.le) hrest
        _ = _ := by ring
    have hrow (u : U.U) (hu : u ∈ rows) :
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          (C0 * Z ^ Estar 4 w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) *
              Real.exp (-((t + z.im) ^ 2)) := by
      have h := hcontrol Z hZ u (huRows u hu) ξ w z
        (by rw [hξre]; exact hxlo) (by rw [hξre]; exact hxhi)
        (by norm_num [hw]) (by norm_num [hw])
        (by norm_num [hz]) (by norm_num [hz])
      rw [hξim] at h
      calc
        _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            Real.exp (-((t + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
                simpa [mul_assoc] using h
        _ = (C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) *
              Real.exp (-((t + z.im) ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef u) (Real.exp_pos _).le
    have hsumNorm := norm_sum_le rows
      (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hsumBound :
        (∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖) ≤
          ∑ u ∈ rows,
            (C0 * Z ^ Estar 4 w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) *
                Real.exp (-((t + z.im) ^ 2)) :=
      Finset.sum_le_sum fun u hu => hrow u hu
    have hsumEq :
        (∑ u ∈ rows,
          (C0 * Z ^ Estar 4 w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) *
              Real.exp (-((t + z.im) ^ 2))) =
          Cshift * Real.exp (-((t + z.im) ^ 2)) := by
      dsimp [Cshift]
      rw [← Finset.sum_mul]
    calc
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤
          ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
            simpa [G] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
  let trans : ℂ → ℂ := fun ξ => ξ - z.im * Complex.I
  let Fcont : ℂ → ℂ := fun ξ => G (trans ξ)
  have hTransDiff : Differentiable ℂ trans := by fun_prop
  have hTransOn : DifferentiableOn ℂ trans strip := hTransDiff.differentiableOn
  have hTransMaps : MapsTo trans strip strip := by
    intro ξ hξ
    change 1 + δ1 ≤ ξ.re ∧ ξ.re ≤ 4 at hξ
    have hreal : (trans ξ).re = ξ.re := by simp [trans]
    constructor
    · rw [hreal]
      exact hξ.1
    · rw [hreal]
      exact hξ.2
  have hFdiff : DifferentiableOn ℂ Fcont strip := by
    have h := hGdiff.comp hTransOn hTransMaps
    simpa only [Fcont, Function.comp_def] using h
  have hFbound : ∀ x ∈ Set.Icc (1 + δ1 : ℝ) 4, ∀ y : ℝ,
      ‖Fcont ((x : ℂ) + y * Complex.I)‖ ≤ Cshift * Real.exp (-y ^ 2) := by
    intro x hx y
    have harg : trans ((x : ℂ) + y * Complex.I) =
        (x : ℂ) + (y - z.im) * Complex.I := by
      dsimp [trans]
      apply Complex.ext <;> simp <;> ring
    have h := hline x hx (y - z.im)
    change ‖G (trans ((x : ℂ) + y * Complex.I))‖ ≤ Cshift * Real.exp (-y ^ 2)
    rw [harg]
    rw [Complex.ofReal_sub] at h
    have hy : (y - z.im) + z.im = y := by ring
    rw [hy] at h
    exact h
  have hcontour := OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound
    Fcont (a := 1 + δ1) (b := 4) (C := Cshift) (by norm_num [δ1]) hFdiff hFbound
  have htranslate (σ : ℝ) :
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
    have hcomp : (∫ t : ℝ, G ((σ : ℂ) + (t - z.im) * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) (-z.im)).integral_comp
        (Homeomorph.addLeft (-z.im)).measurableEmbedding
        (fun t : ℝ => G ((σ : ℂ) + t * Complex.I))
      simpa [Function.comp_def, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have harg (t : ℝ) :
        ((σ : ℂ) + t * Complex.I) - z.im * Complex.I =
          (σ : ℂ) + (t - z.im) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    calc
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
          ∫ t : ℝ, G ((σ : ℂ) + (t - z.im) * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        change G (((σ : ℂ) + t * Complex.I) - z.im * Complex.I) =
          G ((σ : ℂ) + (t - z.im) * Complex.I)
        rw [harg]
      _ = ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := hcomp
  have hshiftV : vertical (1 + δ1) Fcont = vertical 4 Fcont := by
    unfold vertical
    rw [hcontour]
  calc
    vertical 4 G = vertical 4 Fcont := by
      unfold vertical
      rw [← htranslate 4]
    _ = vertical (1 + δ1) Fcont := hshiftV.symm
    _ = vertical (1 + δ1) G := by
      unfold vertical
      rw [htranslate (1 + δ1)]


end ZeroFree

end ArtinPrimitiveRoots.A2
