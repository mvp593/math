import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart032
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart042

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

variable (ZD : ZeroDensityData η U HA)
variable (DE : DyadEnumeration η U)
/-- A summable frequency and height majorant on the initial probe contours. -/
theorem zeroFreeAux_initial_rowKernel_majorant (hEuler : EulerHypotheses R η) :
    ∃ Ac Adec C Cconv : ℝ, 1 < Ac ∧ Ac ≤ Adec ∧ 0 < C ∧ 0 < Cconv ∧
      (∀ t : ℝ, ∫ v : ℝ, Real.exp (-((t + v) ^ 2)) * (1 + |v|) ^ (-Ac) ≤
        Cconv * (1 + |t|) ^ (-3 : ℝ)) ∧
      ∀ u : U.U, ∀ Z : ℝ, 2 ≤ Z → ∀ ξ w z : ℂ,
        ξ.re = 4 → w.re = 4 → z.re = 2 →
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          C * Z ^ Estar 4 4 2 * (U.q u) ^ (-5 / 4 : ℝ) *
            Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
              (1 + |w.im|) ^ (-3 : ℝ) := by
  obtain ⟨AF, hAF, hconvK⟩ := zeroFreeAux_kummer_incomplete_convexity_bound
    (R := R) (η := η) (U := U) (HA := HA) hEuler
  obtain ⟨CK0, hCK0, hK⟩ := hconvK (1 / 8) (by norm_num)
  obtain ⟨CP, CK1, B, hCP, hCK1, hB, hPbound, hK1bound, hInv⟩ :=
    zeroFreeAux_initial_contour_LS_bounds (η := η) (U := U) (HA := HA)
  let CK : ℝ := CK0 + CK1
  have hCK : 0 < CK := add_pos hCK0 hCK1
  have hKall (u : U.U) (w : ℂ) (hw : w.re = 4) :
      ‖HA.LS S (U.kummer u) w‖ ≤ CK * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) *
        (2 + |w.im|) ^ AF := by
    have hqpos : 0 < U.q u := U.q_pos u
    by_cases hu : u = U.one
    · subst u
      rw [U.kummer_one, U.q_one, Real.one_rpow, mul_one]
      have hpoly : 1 ≤ (2 + |w.im|) ^ AF :=
        Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) hAF.le
      calc
        _ ≤ CK1 := hK1bound w hw
        _ = CK1 * 1 := by ring
        _ ≤ CK * (2 + |w.im|) ^ AF :=
          mul_le_mul (by dsimp [CK]; linarith) hpoly (by norm_num) hCK.le
    · calc
        _ ≤ CK0 * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) * (2 + |w.im|) ^ AF :=
          hK u hu w (by rw [hw]; norm_num) (by rw [hw])
        _ ≤ _ := by gcongr; dsimp [CK]; linarith
  obtain ⟨Ac, Cconv, hAc, hCconv, hConvolution⟩ := zf_height_convolution 3 (by norm_num)
  let Adec : ℝ := max Ac (AF + 3)
  have hAcA : Ac ≤ Adec := le_max_left _ _
  have hGap : AF + 3 ≤ Adec := le_max_right _ _
  have hA : 0 < Adec := lt_of_lt_of_le (by linarith : 0 < Ac) hAcA
  obtain ⟨CD, hCD, hDecay⟩ := zf_height_decay (R := R) (sd := sd) (W := W)
    4 4 4 4 2 2 Adec (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA
  have hHP := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  obtain ⟨CH, hCH, hHbound⟩ := hHP.2.2.2 (1 / 8) (by norm_num)
  let C : ℝ := CD * CP * CK * CH * B * 2 ^ AF
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Ac, Adec, C, Cconv, hAc, hAcA, hC, hCconv, hConvolution, ?_⟩
  intro u Z hZ ξ w z hξ hw hz
  have hZpos : 0 < Z := by linarith
  have hqpos : 0 < U.q u := U.q_pos u
  have hD : ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
      CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (1 + |w.im|) ^ (-Adec) := hDecay ξ w z
      (by rw [hξ]) (by rw [hξ]) (by rw [hw]) (by rw [hw]) (by rw [hz]) (by rw [hz])
  have hP : ‖HA.LS S 1 (6 * z)‖ ≤ CP := hPbound (6 * z) (by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
    norm_num)
  have hNeighborhood : eulerNeighborhood ![ξ,w,z] := by
    left
    refine ⟨?_, ?_, ?_⟩
    · change 998 / 1000 - 1 / 100000 < ξ.re
      rw [hξ]; norm_num
    · change 3 / 1000 - 1 / 100000 < w.re
      rw [hw]; norm_num
    · change 4 / 10 - 1 / 100000 < z.re
      rw [hz]; norm_num
  have hH : ‖HC.H u ![ξ,w,z]‖ ≤ CH * (U.q u) ^ (1 / 8 : ℝ) :=
    hHbound u ![ξ,w,z] hNeighborhood
  have hI : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B := hInv u ξ hξ
  have hAbsorb := zeroFreeAux_absorb_kummer_height AF Adec w.im hAF.le hGap
  have hqpow : (U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) *
      (U.q u) ^ (1 / 8 : ℝ) = (U.q u) ^ (-5 / 4 : ℝ) := by
    rw [← Real.rpow_add (U.q_pos u), ← Real.rpow_add (U.q_pos u), hz]
    norm_num
  have hmajor := zeroFreeAux_rowKernel_height_majorant (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) u Z ξ w z hZpos
    hCD.le hCP.le hCK.le hCH.le hD hP (hKall u w hw) hH hI
  have hcoef0 : 0 ≤ (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
      Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) := by positivity
  have hq0 : 0 ≤ (U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) *
      (U.q u) ^ (1 / 8 : ℝ) := by positivity
  calc
    _ ≤ Z ^ Estar ξ.re w.re z.re *
        (CD * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
          (1 + |w.im|) ^ (-Adec)) * (U.q u) ^ (-z.re) * CP *
        (CK * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) * (2 + |w.im|) ^ AF) *
        (CH * (U.q u) ^ (1 / 8 : ℝ)) * B := hmajor
    _ = (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        ((1 + |w.im|) ^ (-Adec) * (2 + |w.im|) ^ AF) *
        ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) *
          (U.q u) ^ (1 / 8 : ℝ)) := by ring
    _ ≤ (CD * CP * CK * CH * B) * Z ^ Estar ξ.re w.re z.re *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
        (2 ^ AF * (1 + |w.im|) ^ (-3 : ℝ)) *
        ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + 1 / 8 : ℝ) *
          (U.q u) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAbsorb hcoef0) hq0
    _ = C * Z ^ Estar 4 4 2 * (U.q u) ^ (-5 / 4 : ℝ) *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
          (1 + |w.im|) ^ (-3 : ℝ) := by
      rw [hqpow, hξ, hw, hz]
      dsimp [C]
      ring

/-- Initial-contour row integrability and summability of the L1 row norms. -/
theorem zeroFreeAux_initial_row_integrals_summable (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 2 ≤ Z) :
    (∀ u : U.U, Integrable (fun t : ℝ × ℝ × ℝ =>
      rowKernel R sd W η U HA HC u Z
        (4 + t.1 * Complex.I) (4 + t.2.1 * Complex.I) (2 + t.2.2 * Complex.I))) ∧
      Summable (fun u : U.U => ∫ t : ℝ × ℝ × ℝ,
        ‖rowKernel R sd W η U HA HC u Z
          (4 + t.1 * Complex.I) (4 + t.2.1 * Complex.I) (2 + t.2.2 * Complex.I)‖) := by
  obtain ⟨hqsum, hCountable, hDE, hPart⟩ := zeroFreeAux_frequency_absolute_dyads (η := η) (U := U)
  obtain ⟨Ac, Adec, C, Cconv, hAc, hAcA, hC, hCconv, hConvolution, hPoint⟩ :=
    zeroFreeAux_initial_rowKernel_majorant (R := R) (sd := sd) (W := W) (η := η)
      (U := U) (HA := HA) (HC := HC) hEuler
  have hZpos : 0 < Z := by linarith
  have hAdec : 0 < Adec := by linarith
  have hAcpos : 0 < Ac := by linarith
  let ξLine : ℝ × ℝ × ℝ → ℂ := fun t => 4 + t.1 * Complex.I
  let wLine : ℝ × ℝ × ℝ → ℂ := fun t => 4 + t.2.1 * Complex.I
  let zLine : ℝ × ℝ × ℝ → ℂ := fun t => 2 + t.2.2 * Complex.I
  let J (u : U.U) (t : ℝ × ℝ × ℝ) : ℂ :=
    rowKernel R sd W η U HA HC u Z (ξLine t) (wLine t) (zLine t)
  let CZ : ℝ := C * Z ^ Estar 4 4 2
  have hCZ : 0 < CZ := mul_pos hC (Real.rpow_pos_of_pos hZpos _)
  have hξcont : Continuous ξLine := by fun_prop
  have hwcont : Continuous wLine := by fun_prop
  have hzcont : Continuous zLine := by fun_prop
  have hξre (t : ℝ × ℝ × ℝ) : (ξLine t).re = 4 := by simp [ξLine]
  have hwre (t : ℝ × ℝ × ℝ) : (wLine t).re = 4 := by simp [wLine]
  have hzre (t : ℝ × ℝ × ℝ) : (zLine t).re = 2 := by simp [zLine]
  have hLScont (χ : HeckeChar F) (hχ : IsOfFinOrder χ) :
      ContinuousOn (HA.LS S χ) {s : ℂ | 1 < s.re} := by
    have hDiff : DifferentiableOn ℂ (HA.L χ) {s : ℂ | 1 < s.re} := by
      by_cases hχ1 : χ = 1
      · rw [hχ1]
        apply HA.2.2.2.1.mono
        intro s hs
        change 1 < s.re at hs
        change s ≠ 1
        intro heq
        have hre := congrArg Complex.re heq
        norm_num at hre
        linarith
      · obtain ⟨Lc, hLc⟩ := HA.2.2.1 χ hχ hχ1
        have hEq : Lc.value = HA.L χ := hLc
        rw [← hEq]
        exact Lc.differentiable.differentiableOn
    unfold HeckeAnalysis.LS
    exact (hDiff.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) χ).differentiableOn).continuousOn
  have hWeights := (po_weights_exist (R := R) (sd := sd)).2 W
  have hM : DifferentiableOn ℂ (weightM R sd W) {s : ℂ | 0 < s.re} := hWeights.1
  have hW : Differentiable ℂ (weightW1hat W) := hWeights.2.1
  have hMline : Continuous (fun t : ℝ × ℝ × ℝ => weightM R sd W (zLine t)) :=
    hM.continuousOn.comp_continuous hzcont (by intro t; change 0 < (zLine t).re; rw [hzre]; norm_num)
  have hWline : Continuous (fun t : ℝ × ℝ × ℝ => weightW1hat W (wLine t)) :=
    hW.continuous.comp hwcont
  have hbaseX : ((Z ^ a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hZpos a).ne'
  have hbaseZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  have hbaseY : ((Z ^ b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hZpos b).ne'
  have hXexp : Continuous (fun t : ℝ × ℝ × ℝ => (1 / 2 : ℂ) - zLine t) := by fun_prop
  have hZexp : Continuous (fun t : ℝ × ℝ × ℝ => ξLine t + zLine t - 1) := by fun_prop
  have hYexp : Continuous (fun t : ℝ × ℝ × ℝ => wLine t - 1) := by fun_prop
  have hXpow := hXexp.const_cpow (Or.inl hbaseX)
  have hZpow := hZexp.const_cpow (Or.inl hbaseZ)
  have hYpow := hYexp.const_cpow (Or.inl hbaseY)
  have hExp : Continuous (fun t : ℝ × ℝ × ℝ =>
      Complex.exp ((ξLine t + zLine t - 1) ^ 2)) := by fun_prop
  have hMellin : Continuous (fun t : ℝ × ℝ × ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξLine t) (wLine t) (zLine t)) := by
    unfold mellinWeight
    exact (((((hXpow.mul hZpow).mul hYpow).mul hExp).mul hMline).mul hWline)
  have hHP := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  let pLine : ℝ × ℝ × ℝ → Triple := fun t => ![ξLine t, wLine t, zLine t]
  have hpcont : Continuous pLine := by fun_prop
  have heuler (t : ℝ × ℝ × ℝ) : eulerNeighborhood (pLine t) := by
    left
    refine ⟨?_, ?_, ?_⟩
    · change 998 / 1000 - 1 / 100000 < (ξLine t).re
      rw [hξre]; norm_num
    · change 3 / 1000 - 1 / 100000 < (wLine t).re
      rw [hwre]; norm_num
    · change 4 / 10 - 1 / 100000 < (zLine t).re
      rw [hzre]; norm_num
  have hJmeas (u : U.U) : Measurable (J u) := by
    have hqbase : (U.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (U.q_pos u).ne'
    have hqexp : Continuous (fun t : ℝ × ℝ × ℝ => -(zLine t)) := by fun_prop
    have hqpow := hqexp.const_cpow (Or.inl hqbase)
    have hKfin := zeroFreeAux_kummer_finiteOrder (η := η) (U := U) u hEuler.1
    have hKline : Continuous (fun t : ℝ × ℝ × ℝ => HA.LS S (U.kummer u) (wLine t)) :=
      (hLScont (U.kummer u) hKfin).comp_continuous hwcont
        (by intro t; change 1 < (wLine t).re; rw [hwre]; norm_num)
    have hScont : Continuous (fun t : ℝ × ℝ × ℝ => 6 * zLine t) := by fun_prop
    have hPline : Continuous (fun t : ℝ × ℝ × ℝ => HA.LS S 1 (6 * zLine t)) :=
      (hLScont 1 zeroFreeAux_one_finiteOrder).comp_continuous hScont (by
        intro t
        change 1 < (6 * zLine t).re
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hzre]
        norm_num)
    have hHline : Continuous (fun t : ℝ × ℝ × ℝ => HC.H u (pLine t)) :=
      (hHP.2.1 u).continuousOn.comp_continuous hpcont heuler
    have hrowEq : rowTwist η U u = U.omega u := by
      simpa [rowTwist] using (U.omega_induces_twist u).symm
    have hrowFin : IsOfFinOrder (rowTwist η U u) := by
      rw [hrowEq]; exact U.omega_finiteOrder u
    have hRline : Continuous (fun t : ℝ × ℝ × ℝ => HA.LS S (rowTwist η U u) (ξLine t)) :=
      (hLScont _ hrowFin).comp_continuous hξcont
        (by intro t; change 1 < (ξLine t).re; rw [hξre]; norm_num)
    dsimp [J, rowKernel]
    exact ((((hMellin.measurable.mul hqpow.measurable).mul hPline.measurable).mul
      hKline.measurable).mul hHline.measurable).div hRline.measurable
  have hpoint (u : U.U) (t : ℝ × ℝ × ℝ) : ‖J u t‖ ≤
      CZ * (U.q u) ^ (-5 / 4 : ℝ) * Real.exp (-((t.1 + t.2.2) ^ 2)) *
        (1 + |t.2.2|) ^ (-Adec) * (1 + |t.2.1|) ^ (-3 : ℝ) := by
    simpa [J, CZ, ξLine, wLine, zLine, mul_assoc] using
      hPoint u Z hZ (ξLine t) (wLine t) (zLine t) (hξre t) (hwre t) (hzre t)
  have hWpoly : Integrable (fun t : ℝ => (1 + |t|) ^ (-3 : ℝ)) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 3 := by simp
    simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) hdim)
  have hGaussian : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  let Iw : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)
  have hIw : 0 ≤ Iw := integral_nonneg (fun _ => by positivity)
  let CInt : ℝ := CZ * Iw * Cconv * Iw
  have hCInt : 0 ≤ CInt := by dsimp [CInt]; positivity
  have hFiber (u : U.U) (t : ℝ) :
      Integrable (fun v : ℝ × ℝ => J u (t, v)) (volume.prod volume) := by
    have hqpos : 0 < U.q u := U.q_pos u
    let D0 : ℝ := CZ * (U.q u) ^ (-5 / 4 : ℝ) * Real.exp (t ^ 2)
    have hDom : Integrable (fun v : ℝ × ℝ =>
        D0 * ((1 + |v.1|) ^ (-3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * v.2 ^ 2)))
        (volume.prod volume) := (hWpoly.mul_prod hGaussian).const_mul D0
    have hMeas : AEStronglyMeasurable (fun v : ℝ × ℝ => J u (t, v)) (volume.prod volume) :=
      ((hJmeas u).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
    apply hDom.mono' hMeas
    exact Filter.Eventually.of_forall (fun v => by
      have hzpoly : (1 + |v.2|) ^ (-Adec) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg v.2]) (by linarith)
      calc
        _ ≤ CZ * (U.q u) ^ (-5 / 4 : ℝ) * Real.exp (-((t + v.2) ^ 2)) *
            (1 + |v.2|) ^ (-Adec) * (1 + |v.1|) ^ (-3 : ℝ) := hpoint u (t, v)
        _ ≤ CZ * (U.q u) ^ (-5 / 4 : ℝ) *
            (Real.exp (t ^ 2) * Real.exp (-(1 / 2 : ℝ) * v.2 ^ 2)) * 1 *
              (1 + |v.1|) ^ (-3 : ℝ) := by
          gcongr
          · exact zeroFreeAux_gaussian_shift_bound t v.2
        _ = _ := by dsimp [D0]; ring)
  have hDouble (u : U.U) (t : ℝ) :
      (∫ v : ℝ × ℝ, ‖J u (t, v)‖) ≤
        (CZ * (U.q u) ^ (-5 / 4 : ℝ)) * Iw * Cconv * (1 + |t|) ^ (-3 : ℝ) := by
    have hqpos : 0 < U.q u := U.q_pos u
    have hd := zeroFreeAux_double_height_integral_bound (σw := 4) (σz := 2)
      (fun w z => rowKernel R sd W η U HA HC u Z (4 + t * Complex.I) w z)
      (hFiber u t) Adec Ac 3 (CZ * (U.q u) ^ (-5 / 4 : ℝ)) Cconv t
      hAdec hAcpos hAcA (by positivity) hCconv.le
      (fun v => by simpa [J, ξLine, wLine, zLine] using hpoint u (t, v))
      (hConvolution t)
    simpa [J, ξLine, wLine, zLine, Iw] using hd
  have hOuter (u : U.U) : Integrable (fun t : ℝ => ∫ v : ℝ × ℝ, ‖J u (t, v)‖) := by
    have hs : StronglyMeasurable (fun t : ℝ => ∫ v : ℝ × ℝ, ‖J u (t, v)‖) :=
      (hJmeas u).norm.stronglyMeasurable.integral_prod_right'
    have hd := hWpoly.const_mul ((CZ * (U.q u) ^ (-5 / 4 : ℝ)) * Iw * Cconv)
    apply hd.mono' hs.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun v => norm_nonneg _))]
      exact hDouble u t)
  have hTriple (u : U.U) : Integrable (J u) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    apply (integrable_prod_iff (hJmeas u).stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun t => ?_), hOuter u⟩
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact hFiber u t
  have hL1 (u : U.U) : (∫ t : ℝ × ℝ × ℝ, ‖J u t‖) ≤ CInt * (U.q u) ^ (-5 / 4 : ℝ) := by
    have hProd : Integrable (fun t : ℝ × (ℝ × ℝ) => ‖J u t‖) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ (ℝ × ℝ)]
      exact (hTriple u).norm
    calc
      _ = ∫ t : ℝ, ∫ v : ℝ × ℝ, ‖J u (t, v)‖ := by
        rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
        exact integral_prod (fun t : ℝ × (ℝ × ℝ) => ‖J u t‖) hProd
      _ ≤ ∫ t : ℝ, ((CZ * (U.q u) ^ (-5 / 4 : ℝ)) * Iw * Cconv) *
          (1 + |t|) ^ (-3 : ℝ) :=
        integral_mono (hOuter u)
          (hWpoly.const_mul ((CZ * (U.q u) ^ (-5 / 4 : ℝ)) * Iw * Cconv))
          (hDouble u)
      _ = ((CZ * (U.q u) ^ (-5 / 4 : ℝ)) * Iw * Cconv) * Iw := by
        rw [integral_const_mul]
      _ = _ := by dsimp [CInt]; ring
  have hRowsum : Summable (fun u : U.U => ∫ t : ℝ × ℝ × ℝ, ‖J u t‖) :=
    Summable.of_nonneg_of_le (fun u => integral_nonneg (fun t => norm_nonneg _))
      hL1 (hqsum.mul_left CInt)
  exact ⟨hTriple, hRowsum⟩


end ZeroFree

end ArtinPrimitiveRoots.A2
