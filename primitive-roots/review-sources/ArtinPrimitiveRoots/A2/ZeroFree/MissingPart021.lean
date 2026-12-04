import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart009
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart020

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

theorem zeroFreeAux_rows_sol_principal_right_integrable
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z)
    (σξ σz : ℝ) (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4)
    (hzlo : 1 / 6 + δ1 ≤ σz) (hzhi : σz ≤ 2) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
      rowKernel R sd W η U HA HC U.one Z
        (σξ + p.1 * Complex.I) (4 + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I))
      (volume.prod (volume.prod volume)) := by
  obtain ⟨Aconv, Cconv, hAconv, hCconv, hconv⟩ :=
    zf_height_convolution (2 : ℝ) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := zeroFreeAux_rows_sol_principal_right_kernel_control
    R sd W η U HA HC hEuler (Aconv + 2) (by linarith)
  have hmajor := zeroFreeAux_rows_small_real_majorant_integrable Aconv Cconv hAconv hCconv hconv
  let M : ℝ := C * Z ^ Estar σξ 4 σz
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let f : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    rowKernel R sd W η U HA HC U.one Z
      (σξ + p.1 * Complex.I) (4 + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I)
  have hfcont : Continuous f := zeroFreeAux_rows_sol_principal_line_continuous
    R sd W η U HA HC hEuler Z (by linarith) σξ 4 σz hξlo (by norm_num)
      (by norm_num [δ1] at hzlo ⊢; linarith) (by norm_num)
      (by norm_num [δ1] at hzlo ⊢; linarith)
  have hpoint (p : ℝ × (ℝ × ℝ)) : ‖f p‖ ≤ M *
      (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ)) := by
    have hkernel := hbound Z hZ (σξ + p.1 * Complex.I)
      (4 + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I)
      (by simpa using hξlo) (by simpa using hξhi) (by simp)
      (by simpa using hzlo) (by simpa using hzhi)
    have hZpow : (1 + |p.2.2|) ^ (-(Aconv + 2)) ≤
        (1 + |p.2.2|) ^ (-Aconv) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2.2]) (by linarith)
    have hWpow : (1 + |p.2.1|) ^ (-(Aconv + 2)) ≤
        (1 + |p.2.1|) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2.1]) (by linarith)
    calc
      ‖f p‖ ≤ M * Real.exp (-((p.1 + p.2.2) ^ 2)) *
          (1 + |p.2.2|) ^ (-(Aconv + 2)) *
            (1 + |p.2.1|) ^ (-(Aconv + 2)) := by
        simpa [f, M] using hkernel
      _ ≤ M * Real.exp (-((p.1 + p.2.2) ^ 2)) *
          (1 + |p.2.2|) ^ (-Aconv) * (1 + |p.2.1|) ^ (-2 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hZpow (mul_nonneg hM (Real.exp_pos _).le)
        · exact hWpow
        · positivity
        · positivity
      _ = _ := by ring
  have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) => M *
      (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ))) (volume.prod (volume.prod volume)) := by
    simpa only [smul_eq_mul] using hmajor.const_mul M
  exact hdom.mono' hfcont.aestronglyMeasurable (ae_of_all _ hpoint)

theorem zeroFreeAux_rows_sol_principal_initial_xi (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 2 ≤ Z) (w z : ℂ) (hw : w.re = 4) (hz : z.re = 2) :
    vertical 4 (fun ξ => rowKernel R sd W η U HA HC U.one Z ξ w z) =
      vertical (1 + δ1) (fun ξ => rowKernel R sd W η U HA HC U.one Z ξ w z) := by
  let strip : Set ℂ := {ξ | 1 + δ1 ≤ ξ.re ∧ ξ.re ≤ 4}
  let G : ℂ → ℂ := fun ξ => rowKernel R sd W η U HA HC U.one Z ξ w z
  have hZpos : 0 < Z := by linarith
  obtain ⟨C, hC, hcontrol⟩ := zeroFreeAux_rows_sol_principal_right_kernel_control
    R sd W η U HA HC hEuler (2 : ℝ) (by norm_num)
  have hGdiff : DifferentiableOn ℂ G strip :=
    zeroFreeAux_rows_small_kernel_differentiableOn_xi R sd W η U HA HC hEuler Z hZpos U.one w z
      (by rw [hw]; norm_num) (by rw [hz]; norm_num)
  let Cshift : ℝ := C * Z ^ Estar 4 4 2
  have hline (x : ℝ) (hx : x ∈ Set.Icc (1 + δ1 : ℝ) 4) (t : ℝ) :
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤
        Cshift * Real.exp (-((t + z.im) ^ 2)) := by
    have hkernel := hcontrol Z hZ ((x : ℂ) + t * Complex.I) w z
      (by simpa using hx.1) (by simpa using hx.2) hw
      (by rw [hz]; norm_num [δ1]) hz.le
    have hEstar : Estar x 4 2 ≤ Estar 4 4 2 := by
      norm_num [Estar, a, b, h0]
      nlinarith [hx.2]
    have hZpow : Z ^ Estar x 4 2 ≤ Z ^ Estar 4 4 2 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hEstar
    have hpolyZ : (1 + |z.im|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im]) (by norm_num)
    have hpolyW : (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by norm_num)
    have hpoly : (1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      mul_le_one₀ hpolyZ (Real.rpow_nonneg (by positivity) _) hpolyW
    calc
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤ C * Z ^ Estar x 4 2 *
          Real.exp (-((t + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) := by
        simpa [G, hw, hz] using hkernel
      _ = (C * Z ^ Estar x 4 2 * Real.exp (-((t + z.im) ^ 2))) *
          ((1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ)) := by ring
      _ ≤ (C * Z ^ Estar x 4 2 * Real.exp (-((t + z.im) ^ 2))) * 1 :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ Cshift * Real.exp (-((t + z.im) ^ 2)) := by
        simpa only [mul_one, Cshift] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow hC.le)
            (Real.exp_pos (-((t + z.im) ^ 2))).le
  let trans : ℂ → ℂ := fun ξ => ξ - z.im * Complex.I
  let Fcont : ℂ → ℂ := fun ξ => G (trans ξ)
  have hTransDiff : Differentiable ℂ trans := by fun_prop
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
    have h := hGdiff.comp hTransDiff.differentiableOn hTransMaps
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

theorem zeroFreeAux_rows_sol_principal_initial_z (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ)
    (hξlo : 1 + δ1 ≤ ξ.re) (hξhi : ξ.re ≤ 4) (hw : w.re = 4) :
    vertical 2 (fun z => rowKernel R sd W η U HA HC U.one Z ξ w z) =
      vertical (1 / 6 + δ1) (fun z => rowKernel R sd W η U HA HC U.one Z ξ w z) := by
  let strip : Set ℂ := {z | 1 / 6 + δ1 ≤ z.re ∧ z.re ≤ 2}
  let G : ℂ → ℂ := fun z => rowKernel R sd W η U HA HC U.one Z ξ w z
  have hZpos : 0 < Z := by linarith
  have hδ : 0 < δ1 := by norm_num [δ1]
  obtain ⟨C, hC, hcontrol⟩ := zeroFreeAux_rows_sol_principal_right_kernel_control
    R sd W η U HA HC hEuler (2 : ℝ) (by norm_num)
  have hGdiff : DifferentiableOn ℂ G strip := by
    obtain ⟨hMdiff, _, _, _, _⟩ := (po_weights_exist R sd).2 W
    have hMstrip : DifferentiableOn ℂ (weightM R sd W) strip := by
      apply hMdiff.mono
      intro z hz
      exact lt_of_lt_of_le (by norm_num [δ1]) hz.1
    have hXbase : ((Z ^ a : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZpos a))
    have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
    have hXexp : Differentiable ℂ (fun z : ℂ => (1 / 2 : ℂ) - z) := by fun_prop
    have hX : Differentiable ℂ (fun z : ℂ =>
        ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)) := by
      intro z
      exact (hXexp z).const_cpow (Or.inl hXbase)
    have hZexp : Differentiable ℂ (fun z : ℂ => ξ + z - 1) := by fun_prop
    have hZpow : Differentiable ℂ (fun z : ℂ => (Z : ℂ) ^ (ξ + z - 1)) := by
      intro z
      exact (hZexp z).const_cpow (Or.inl hZbase)
    have hY : Differentiable ℂ (fun _z : ℂ =>
        ((Z ^ b : ℝ) : ℂ) ^ (w - 1)) := differentiable_const _
    have hGauss : Differentiable ℂ (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) := by
      fun_prop
    have hW : Differentiable ℂ (fun _z : ℂ => weightW1hat W w) := differentiable_const _
    have hMellin : DifferentiableOn ℂ
        (fun z => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) strip := by
      unfold mellinWeight
      exact (((((hX.differentiableOn.mul hZpow.differentiableOn).mul
        hY.differentiableOn).mul hGauss.differentiableOn).mul hMstrip).mul
          hW.differentiableOn)
    have hLz : DifferentiableOn ℂ (fun z => HA.LS S 1 (6 * z)) strip := by
      apply (zeroFreeAux_rows_LS_trivial_differentiableOn HA S).comp
        ((show Differentiable ℂ (fun z : ℂ => 6 * z) by fun_prop).differentiableOn)
      intro z hz
      change 1 < (6 * z).re
      have hre : (6 * z).re = 6 * z.re := by simp
      rw [hre]
      nlinarith [hz.1]
    have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
    let pmap : ℂ → Triple := fun z => ![ξ, w, z]
    have hpmap : Differentiable ℂ pmap := by
      intro z
      apply differentiableAt_pi.2
      intro j
      fin_cases j <;> simp [pmap] <;> fun_prop
    have hMaps : MapsTo pmap strip {p | eulerNeighborhood p} := by
      intro z hz
      right
      change 998 / 1000 - 1 / 100000 < ξ.re ∧
        95 / 100 - 1 / 100000 < w.re ∧ 16 / 100 - 1 / 100000 < z.re
      refine ⟨lt_of_lt_of_le (by norm_num [δ1]) hξlo, ?_,
        lt_of_lt_of_le (by norm_num [δ1]) hz.1⟩
      rw [hw]
      norm_num
    have hHC : DifferentiableOn ℂ (fun z => HC.H U.one ![ξ, w, z]) strip :=
      (hHP.2.1 U.one).comp hpmap.differentiableOn hMaps
    have hLw : DifferentiableOn ℂ (fun _z : ℂ => HA.LS S 1 w) strip :=
      (differentiable_const _).differentiableOn
    have hInv : DifferentiableOn ℂ (fun _z : ℂ => (HA.LS S η ξ)⁻¹) strip :=
      (differentiable_const _).differentiableOn
    have hGeq : G = fun z => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
        HA.LS S 1 (6 * z) * HA.LS S 1 w * HC.H U.one ![ξ, w, z] / HA.LS S η ξ := by
      funext z
      exact zeroFreeAux_rows_principalKernel_eq R sd W η U HA HC Z ξ w z
    rw [hGeq]
    simp only [div_eq_mul_inv]
    exact (((hMellin.mul hLz).mul hLw).mul hHC).mul hInv
  let Cshift : ℝ := C * Z ^ Estar ξ.re 4 2
  have hline (x : ℝ) (hx : x ∈ Set.Icc (1 / 6 + δ1 : ℝ) 2) (t : ℝ) :
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤
        Cshift * Real.exp (-((ξ.im + t) ^ 2)) := by
    have hkernel := hcontrol Z hZ ξ w ((x : ℂ) + t * Complex.I) hξlo hξhi hw
      (by simpa using hx.1) (by simpa using hx.2)
    have hEstar : Estar ξ.re 4 x ≤ Estar ξ.re 4 2 := by
      norm_num [Estar, a, b, h0]
      nlinarith [hx.2]
    have hZpow : Z ^ Estar ξ.re 4 x ≤ Z ^ Estar ξ.re 4 2 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) hEstar
    have hpolyZ : (1 + |t|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)
    have hpolyW : (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by norm_num)
    have hpoly : (1 + |t|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) ≤ 1 :=
      mul_le_one₀ hpolyZ (Real.rpow_nonneg (by positivity) _) hpolyW
    calc
      ‖G ((x : ℂ) + t * Complex.I)‖ ≤ C * Z ^ Estar ξ.re 4 x *
          Real.exp (-((ξ.im + t) ^ 2)) *
            (1 + |t|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) := by
        simpa [G, hw] using hkernel
      _ = (C * Z ^ Estar ξ.re 4 x * Real.exp (-((ξ.im + t) ^ 2))) *
          ((1 + |t|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ)) := by ring
      _ ≤ (C * Z ^ Estar ξ.re 4 x * Real.exp (-((ξ.im + t) ^ 2))) * 1 :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ Cshift * Real.exp (-((ξ.im + t) ^ 2)) := by
        simpa only [mul_one, Cshift] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow hC.le)
            (Real.exp_pos (-((ξ.im + t) ^ 2))).le
  let trans : ℂ → ℂ := fun z => z - ξ.im * Complex.I
  let Fcont : ℂ → ℂ := fun z => G (trans z)
  have hTransDiff : Differentiable ℂ trans := by fun_prop
  have hTransMaps : MapsTo trans strip strip := by
    intro z hz
    change 1 / 6 + δ1 ≤ z.re ∧ z.re ≤ 2 at hz
    have hreal : (trans z).re = z.re := by simp [trans]
    constructor
    · rw [hreal]
      exact hz.1
    · rw [hreal]
      exact hz.2
  have hFdiff : DifferentiableOn ℂ Fcont strip := by
    have h := hGdiff.comp hTransDiff.differentiableOn hTransMaps
    simpa only [Fcont, Function.comp_def] using h
  have hFbound : ∀ x ∈ Set.Icc (1 / 6 + δ1 : ℝ) 2, ∀ y : ℝ,
      ‖Fcont ((x : ℂ) + y * Complex.I)‖ ≤ Cshift * Real.exp (-y ^ 2) := by
    intro x hx y
    have harg : trans ((x : ℂ) + y * Complex.I) =
        (x : ℂ) + (y - ξ.im) * Complex.I := by
      dsimp [trans]
      apply Complex.ext <;> simp <;> ring
    have h := hline x hx (y - ξ.im)
    change ‖G (trans ((x : ℂ) + y * Complex.I))‖ ≤ Cshift * Real.exp (-y ^ 2)
    rw [harg]
    rw [Complex.ofReal_sub] at h
    have hy : ξ.im + (y - ξ.im) = y := by ring
    rw [hy] at h
    exact h
  have hcontour := OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound
    Fcont (a := 1 / 6 + δ1) (b := 2) (C := Cshift) (by norm_num [δ1]) hFdiff hFbound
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
  have hshiftV : vertical (1 / 6 + δ1) Fcont = vertical 2 Fcont := by
    unfold vertical
    rw [hcontour]
  calc
    vertical 2 G = vertical 2 Fcont := by
      unfold vertical
      rw [← htranslate 2]
    _ = vertical (1 / 6 + δ1) Fcont := hshiftV.symm
    _ = vertical (1 / 6 + δ1) G := by
      unfold vertical
      rw [htranslate (1 / 6 + δ1)]


end ZeroFree

end ArtinPrimitiveRoots.A2
