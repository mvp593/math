import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart008
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart009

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

set_option maxHeartbeats 2000000 in
theorem zeroFreeAux_rows_small_kernel_sum_integrable (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 2 ≤ Z) (rows : Finset U.U)
    (huRows : ∀ u ∈ rows, u ≠ U.one)
    (σξ σw σz : ℝ)
    (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4)
    (hwlo : 3 / 1000 ≤ σw) (hwhi : σw ≤ 4)
    (hzlo : 4 / 10 ≤ σz) (hzhi : σz ≤ 2) :
    Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z
          (σξ + p.1 * Complex.I) (σw + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I))
      (volume.prod (volume.prod volume)) := by
  obtain ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, hAeq, hAdecPos,
      hC0, hCconv, hconv, hkernel⟩ :=
    zeroFreeAux_rows_small_kernel_control R sd W η U HA HC hEuler ε hε
  have hmajor := zeroFreeAux_rows_small_real_majorant_integrable Aconv Cconv hAconv hCconv hconv
  let M : ℝ := ∑ u ∈ rows,
    C0 * Z ^ Estar σξ σw σz * (U.q u) ^ (1 / 10 + ε)
  have hM : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg
      (mul_nonneg hC0.le (Real.rpow_nonneg (by linarith : 0 ≤ Z) _))
      (Real.rpow_nonneg (le_of_lt (U.q_pos u)) _)
  let f : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z
      (σξ + p.1 * Complex.I) (σw + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I)
  have hfcont : Continuous f := by
    dsimp [f]
    classical
    exact continuous_finsetSum rows fun u hu =>
      zeroFreeAux_rows_small_kernel_line_continuous R sd W η U HA HC hEuler Z (by linarith)
        u (huRows u hu) σξ σw σz hξlo hξhi hwlo hwhi hzlo hzhi
  have hpoint (p : ℝ × (ℝ × ℝ)) : ‖f p‖ ≤ M *
      (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ)) := by
    let ξ : ℂ := σξ + p.1 * Complex.I
    let w : ℂ := σw + p.2.1 * Complex.I
    let z : ℂ := σz + p.2.2 * Complex.I
    have hξre : ξ.re = σξ := by simp [ξ]
    have hwre : w.re = σw := by simp [w]
    have hzre : z.re = σz := by simp [z]
    have hξim : ξ.im = p.1 := by simp [ξ]
    have hwim : w.im = p.2.1 := by simp [w]
    have hzim : z.im = p.2.2 := by simp [z]
    have hsumNorm := norm_sum_le rows
      (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hsumBound : (∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖) ≤
        ∑ u ∈ rows, C0 * Z ^ Estar σξ σw σz * (U.q u) ^ (1 / 10 + ε) *
          (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
            (1 + |p.2.1|) ^ (-2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have h := hkernel Z hZ u (huRows u hu) ξ w z
        (by rw [hξre]; exact hξlo) (by rw [hξre]; exact hξhi)
        (by rw [hwre]; exact hwlo) (by rw [hwre]; exact hwhi)
        (by rw [hzre]; exact hzlo) (by rw [hzre]; exact hzhi)
      simpa [ξ, w, z, hξre, hwre, hzre, hξim, hwim, hzim,
        mul_assoc, mul_left_comm, mul_comm] using h
    have hsumEq :
        (∑ u ∈ rows, C0 * Z ^ Estar σξ σw σz * (U.q u) ^ (1 / 10 + ε) *
          (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
            (1 + |p.2.1|) ^ (-2 : ℝ))) = M *
          (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
            (1 + |p.2.1|) ^ (-2 : ℝ)) := by
      dsimp [M]
      rw [← Finset.sum_mul]
    calc
      ‖f p‖ ≤ ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
        simpa [f] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
  have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      M * (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ))) (volume.prod (volume.prod volume)) := by
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hmajor.const_mul M
  exact hdom.mono' hfcont.aestronglyMeasurable (ae_of_all _ hpoint)

theorem zeroFreeAux_rows_small_raw_swap_wz (f : ℝ → ℝ → ℂ)
    (hf : Integrable (Function.uncurry f) (volume.prod volume)) :
    ∫ tw : ℝ, ∫ tz : ℝ, f tw tz = ∫ tz : ℝ, ∫ tw : ℝ, f tw tz :=
  integral_integral_swap hf

theorem zeroFreeAux_rows_small_raw_swap_outer (f : ℝ → ℝ → ℝ → ℂ)
    (hf : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))) :
    ∫ tξ : ℝ, ∫ tw : ℝ, ∫ tz : ℝ, f tξ tw tz =
      ∫ tw : ℝ, ∫ tz : ℝ, ∫ tξ : ℝ, f tξ tw tz := by
  let F : ℝ → (ℝ × ℝ) → ℂ := fun tξ p => f tξ p.1 p.2
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    change Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))
    exact hf
  have hSections := hF.prod_right_ae
  have hInner :
      (∫ tξ : ℝ, ∫ tw : ℝ, ∫ tz : ℝ, f tξ tw tz) =
        ∫ tξ : ℝ, MeasureTheory.integral (volume.prod volume) (fun p : ℝ × ℝ => F tξ p) := by
    apply integral_congr_ae
    filter_upwards [hSections] with tξ hsec
    simpa [F] using (integral_prod (fun p : ℝ × ℝ => F tξ p) hsec).symm
  calc
    _ = ∫ tξ : ℝ, MeasureTheory.integral (volume.prod volume)
        (fun p : ℝ × ℝ => F tξ p) := hInner
    _ = MeasureTheory.integral (volume.prod volume)
        (fun p : ℝ × ℝ => ∫ tξ : ℝ, F tξ p) := integral_integral_swap hF
    _ = ∫ tw : ℝ, ∫ tz : ℝ, ∫ tξ : ℝ, f tξ tw tz := by
      simpa [F] using integral_prod _ hF.integral_prod_right

theorem zeroFreeAux_rows_small_raw_swap_wz_outer (f : ℝ → ℝ → ℝ → ℂ)
    (hf : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))) :
    ∫ tξ : ℝ, ∫ tw : ℝ, ∫ tz : ℝ, f tξ tw tz =
      ∫ tξ : ℝ, ∫ tz : ℝ, ∫ tw : ℝ, f tξ tw tz := by
  let F : ℝ → (ℝ × ℝ) → ℂ := fun tξ p => f tξ p.1 p.2
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    change Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))
    exact hf
  have hSections := hF.prod_right_ae
  apply integral_congr_ae
  filter_upwards [hSections] with tξ hsec
  exact zeroFreeAux_rows_small_raw_swap_wz (fun tw tz => f tξ tw tz) hsec

theorem zeroFreeAux_rows_small_triple_swap_wz
    (σξ σw σz : ℝ) (f : ℝ → ℝ → ℝ → ℂ)
    (hInt : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))) :
    tripleVertical σξ σw σz
      (fun ξ w z => f ξ.im w.im z.im) =
    tripleVertical σξ σz σw
      (fun ξ z w => f ξ.im w.im z.im) := by
  unfold tripleVertical vertical
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one, integral_const_mul]
  exact congrArg
    (fun q : ℂ => (1 / (2 * Real.pi) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * q)))
    (zeroFreeAux_rows_small_raw_swap_wz_outer f hInt)

theorem zeroFreeAux_rows_small_triple_swap_outer
    (σξ σw σz : ℝ) (f : ℝ → ℝ → ℝ → ℂ)
    (hInt : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))) :
    tripleVertical σξ σw σz (fun ξ w z => f ξ.im w.im z.im) =
      vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => f ξ.im w.im z.im))) := by
  unfold tripleVertical vertical
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one, integral_const_mul]
  exact congrArg
    (fun q : ℂ => (1 / (2 * Real.pi) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * q)))
    (zeroFreeAux_rows_small_raw_swap_outer f hInt)

set_option maxHeartbeats 1600000 in
theorem zeroFreeAux_rows_small_shift_z (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 2 ≤ Z) (rows : Finset U.U)
    (huRows : ∀ u ∈ rows, u ≠ U.one) (ξ w : ℂ)
    (hξlo : 1 + δ1 ≤ ξ.re) (hξhi : ξ.re ≤ 4)
    (hw : w.re = 4) :
    vertical 2 (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) =
      vertical (4 / 10) (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) := by
  let strip : Set ℂ := {z | 4 / 10 ≤ z.re ∧ z.re ≤ 2}
  let G : ℂ → ℂ := fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z
  obtain ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, hAeq, hAdecPos,
      hC0, hCconv, hconv, hcontrol⟩ :=
    zeroFreeAux_rows_small_kernel_control R sd W η U HA HC hEuler ε hε
  have hGdiff : DifferentiableOn ℂ G strip := by
    change DifferentiableOn ℂ
      (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) strip
    apply DifferentiableOn.fun_sum
    intro u hu
    have hξhp : 998 / 1000 - 1 / 100000 < ξ.re := by
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith
    have hwhp : 3 / 1000 - 1 / 100000 < w.re := by rw [hw]; norm_num
    exact zeroFreeAux_rows_small_kernel_differentiableOn_z R sd W η U HA HC hEuler
      Z (by positivity) u ξ w hξhp hwhp
  let Cshift : ℝ := ∑ u ∈ rows,
    C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)
  have hCshift : 0 ≤ Cshift := by
    dsimp [Cshift]
    apply Finset.sum_nonneg
    intro u hu
    exact mul_nonneg
      (mul_nonneg hC0.le (Real.rpow_nonneg (by linarith : 0 ≤ Z) _))
      (Real.rpow_nonneg (le_of_lt (U.q_pos u)) _)
  have hline (x : ℝ) (hx : x ∈ Set.Icc (4 / 10 : ℝ) 2) (y : ℝ) :
      ‖G ((x : ℂ) + y * Complex.I)‖ ≤
        Cshift * Real.exp (-((ξ.im + y) ^ 2)) := by
    have hxlo : 4 / 10 ≤ x := hx.1
    have hxhi : x ≤ 2 := hx.2
    let z : ℂ := (x : ℂ) + y * Complex.I
    have hzre : z.re = x := by simp [z]
    have hzim : z.im = y := by simp [z]
    have hEstar : Estar ξ.re w.re z.re ≤ Estar ξ.re 4 2 := by
      rw [hw, hzre]
      norm_num [Estar, a, b, h0]
      nlinarith [hxhi]
    have hZpow : Z ^ Estar ξ.re w.re z.re ≤ Z ^ Estar ξ.re 4 2 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hEstar
    have hpolyZ : (1 + |z.im|) ^ (-Aconv) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg z.im])
        (by linarith [hAconv])
    have hpolyW : (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg w.im]) (by norm_num)
    have hpoly : (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      mul_le_one₀ hpolyZ (Real.rpow_nonneg (by nlinarith [abs_nonneg w.im]) _) hpolyW
    have hcoef (u : U.U) :
        C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) ≤
          C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε) := by
      have hqnon : 0 ≤ (U.q u) ^ (1 / 10 + ε) :=
        Real.rpow_nonneg (U.q_pos u).le _
      calc
        _ = (C0 * Z ^ Estar ξ.re w.re z.re) * (U.q u) ^ (1 / 10 + ε) := by ring
        _ ≤ (C0 * Z ^ Estar ξ.re 4 2) * (U.q u) ^ (1 / 10 + ε) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hZpow hC0.le) hqnon
        _ = _ := by ring
    have hrow (u : U.U) (hu : u ∈ rows) :
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          (C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)) *
            Real.exp (-((ξ.im + y) ^ 2)) := by
      have h := hcontrol Z hZ u (huRows u hu) ξ w z hξlo hξhi
        (by norm_num [hw]) (by norm_num [hw])
        (by rw [hzre]; exact hxlo) (by rw [hzre]; exact hxhi)
      have hcoeffnon : 0 ≤ C0 * Z ^ Estar ξ.re w.re z.re *
          (U.q u) ^ (1 / 10 + ε) := by
        exact mul_nonneg
          (mul_nonneg hC0.le (Real.rpow_nonneg (by linarith : 0 ≤ Z) _))
          (Real.rpow_nonneg (le_of_lt (U.q_pos u)) _)
      have hcoeffgauss : 0 ≤ C0 * Z ^ Estar ξ.re w.re z.re *
          (U.q u) ^ (1 / 10 + ε) * Real.exp (-((ξ.im + y) ^ 2)) :=
        mul_nonneg hcoeffnon (Real.exp_pos _).le
      rw [show Real.exp (-((ξ.im + z.im) ^ 2)) =
        Real.exp (-((ξ.im + y) ^ 2)) by rw [hzim]] at h
      calc
        _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            Real.exp (-((ξ.im + y) ^ 2)) *
              ((1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using h
        _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            Real.exp (-((ξ.im + y) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left hpoly hcoeffgauss
        _ ≤ (C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)) *
            Real.exp (-((ξ.im + y) ^ 2)) := by
              have hExp : 0 ≤ Real.exp (-((ξ.im + y) ^ 2)) := (Real.exp_pos _).le
              calc
                _ = (C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε)) *
                    Real.exp (-((ξ.im + y) ^ 2)) := by ring
                _ ≤ (C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)) *
                    Real.exp (-((ξ.im + y) ^ 2)) :=
                      mul_le_mul_of_nonneg_right (hcoef u) hExp
    have hsumNorm := norm_sum_le rows
      (fun u => rowKernel R sd W η U HA HC u Z ξ w z)
    have hsumBound :
        (∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖) ≤
          ∑ u ∈ rows,
            (C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)) *
              Real.exp (-((ξ.im + y) ^ 2)) :=
      Finset.sum_le_sum fun u hu => hrow u hu
    have hsumEq :
        (∑ u ∈ rows,
          (C0 * Z ^ Estar ξ.re 4 2 * (U.q u) ^ (1 / 10 + ε)) *
            Real.exp (-((ξ.im + y) ^ 2))) = Cshift * Real.exp (-((ξ.im + y) ^ 2)) := by
      dsimp [Cshift]
      rw [← Finset.sum_mul]
    calc
      ‖G ((x : ℂ) + y * Complex.I)‖ ≤
          ∑ u ∈ rows, ‖rowKernel R sd W η U HA HC u Z ξ w z‖ := by
            simpa [G] using hsumNorm
      _ ≤ _ := hsumBound
      _ = _ := hsumEq
  let trans : ℂ → ℂ := fun z => z - ξ.im * Complex.I
  let Fcont : ℂ → ℂ := fun z => G (trans z)
  have hTransDiff : Differentiable ℂ trans := by fun_prop
  have hTransOn : DifferentiableOn ℂ trans strip := hTransDiff.differentiableOn
  have hTransMaps : MapsTo trans strip strip := by
    intro z hz
    have hreal : (trans z).re = z.re := by simp [trans]
    constructor
    · rw [hreal]
      exact hz.1
    · rw [hreal]
      exact hz.2
  have hFdiff : DifferentiableOn ℂ Fcont strip := by
    have h := hGdiff.comp hTransOn hTransMaps
    simpa only [Fcont, Function.comp_def] using h
  have hFbound : ∀ x ∈ Set.Icc (4 / 10 : ℝ) 2, ∀ y : ℝ,
      ‖Fcont ((x : ℂ) + y * Complex.I)‖ ≤ Cshift * Real.exp (-y ^ 2) := by
    intro x hx y
    have hz : trans ((x : ℂ) + y * Complex.I) = (x : ℂ) + (y - ξ.im) * Complex.I := by
      dsimp [trans]
      apply Complex.ext <;> simp <;> ring
    have h := hline x hx (y - ξ.im)
    change ‖G (trans ((x : ℂ) + y * Complex.I))‖ ≤ Cshift * Real.exp (-y ^ 2)
    rw [hz]
    rw [Complex.ofReal_sub] at h
    have hy : ξ.im + (y - ξ.im) = y := by ring
    rw [hy] at h
    exact h
  have hcontour := OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound
    Fcont (a := 4 / 10) (b := 2) (C := Cshift) (by norm_num) hFdiff hFbound
  have htranslate (σ : ℝ) :
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
    have hcomp : (∫ t : ℝ, G ((σ : ℂ) + (t - ξ.im) * Complex.I)) =
        ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) (-ξ.im)).integral_comp
        (Homeomorph.addLeft (-ξ.im)).measurableEmbedding
        (fun t : ℝ => G ((σ : ℂ) + t * Complex.I))
      simpa [Function.comp_def, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have harg (t : ℝ) :
        ((σ : ℂ) + t * Complex.I) - ξ.im * Complex.I =
          (σ : ℂ) + (t - ξ.im) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    calc
      (∫ t : ℝ, Fcont ((σ : ℂ) + t * Complex.I)) =
          ∫ t : ℝ, G ((σ : ℂ) + (t - ξ.im) * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        change G (((σ : ℂ) + t * Complex.I) - ξ.im * Complex.I) =
          G ((σ : ℂ) + (t - ξ.im) * Complex.I)
        rw [harg]
      _ = ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) := hcomp
  have hshiftV : vertical (4 / 10) Fcont = vertical 2 Fcont := by
    unfold vertical
    rw [hcontour]
  calc
    vertical 2 G = vertical 2 Fcont := by
      unfold vertical
      rw [← htranslate 2]
    _ = vertical (4 / 10) Fcont := hshiftV.symm
    _ = vertical (4 / 10) G := by
      unfold vertical
      rw [htranslate (4 / 10)]



end ZeroFree

end ArtinPrimitiveRoots.A2
