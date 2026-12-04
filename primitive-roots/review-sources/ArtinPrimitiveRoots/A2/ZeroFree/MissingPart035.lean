import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart034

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
theorem zeroFreeAux_rowKernel_good_pair_bounds (hEuler : EulerHypotheses R η)
    (ε A1 : ℝ) (hε : 0 < ε) (hA1 : 1 / ZD.ρ < A1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z T : ℝ, 2 ≤ Z → ZD.U0 ≤ T →
      ∀ u : U.U, u ≠ U.one → u ∈ frequencyDyad η U T → u ∉ ZD.E T →
      ∀ ξ : ℂ, 998 / 1000 ≤ ξ.re → ξ.re ≤ 1 + δ1 →
      (ξ.re = 1 + δ1 ∨ |ξ.im| ≤ T ^ ZD.ρ) →
      Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume) ∧
        ‖zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z ξ‖ ≤
          C * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε) *
            (1 + |ξ.im|) ^ (-(A1 + 2)) := by
  obtain ⟨AF, Ac, Adec, Cconv, CD, CP, CK, CH,
      hAF, hAc, hGap, hAcAdec, hCconv, hCD, hCP, hCK, hCH,
      hconv, hDecay, hPrincipal, hKummer, hHbound⟩ :=
    zeroFreeAux_rowKernel_good_constants (R := R) (sd := sd) (W := W) (η := η) (U := U)
      (HA := HA) (HC := HC) (ZD := ZD) hEuler ε A1 hε hA1
  obtain ⟨Brec, hBrec, hrec⟩ := ZD.reciprocal (ε / 3) (by linarith)
  let Bright : ℝ := (NumberField.dedekindZeta F (1 + δ1)).re *
    zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1
  let B : ℝ := Brec + |Bright| + 1
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg Bright]
  have hBrecB : Brec ≤ B := by dsimp [B]; linarith [abs_nonneg Bright]
  have hBrightB : Bright ≤ B := by
    dsimp [B]
    linarith [le_abs_self Bright]
  let Ckernel : ℝ := CD * CP * CK * CH * B * 2 ^ AF *
    2 ^ (1 / 10 + ε / 3 + ε / 3)
  let Iw : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-3 : ℝ)
  let Cpair : ℝ := ‖(1 / (2 * Real.pi) : ℂ) ^ 2‖ * Ckernel * Iw * Cconv
  have hCkernel : 0 ≤ Ckernel := by dsimp [Ckernel]; positivity
  have hIw : 0 ≤ Iw := integral_nonneg (fun _ => by positivity)
  have hCpair : 0 ≤ Cpair := by dsimp [Cpair]; positivity
  have hAdec : 0 < Adec := by linarith
  refine ⟨Cpair + 1, by linarith, ?_⟩
  intro Z T hZ hT u hu hShell hGood ξ hξlo hξhi hregion
  have hZpos : 0 < Z := by linarith
  have hT2 : 2 ≤ T := le_trans ZD.U0_two hT
  have hTpos : 0 < T := by linarith
  have hTp : 1 ≤ T ^ (ε / 3) := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
      (by linarith : (0 : ℝ) ≤ ε / 3)
    simpa only [Real.rpow_zero] using hp
  have hinv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B * T ^ (ε / 3) := by
    rcases hregion with hright | hheight
    · calc
        _ ≤ Bright := zeroFreeAux_rowTwist_right_inverse_bound (S := S) (η := η) (U := U) (HA := HA) u ξ hright
        _ ≤ B := hBrightB
        _ ≤ B * T ^ (ε / 3) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hTp hB.le
    · have hheight' : |ξ.im| ≤ 2 * T ^ ZD.ρ := by
        have hHnonneg := Real.rpow_nonneg hTpos.le ZD.ρ
        linarith
      exact ((hrec T hT u hShell hGood ξ hξlo hheight').2).trans
        (mul_le_mul_of_nonneg_right hBrecB (Real.rpow_nonneg hTpos.le _))
  let C0 : ℝ := Ckernel * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε)
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hpoint : ∀ v : ℝ × ℝ,
      ‖zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ v‖ ≤
        C0 * Real.exp (-((ξ.im + v.2) ^ 2)) * (1 + |v.2|) ^ (-Adec) *
          (1 + |v.1|) ^ (-3 : ℝ) := by
    intro v
    let w : ℂ := ((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I
    let z : ℂ := ((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I
    have hw : w.re = 3 / 1000 := by simp [w]
    have hz : z.re = 4 / 10 := by simp [z]
    have hpEuler : eulerNeighborhood ![ξ, w, z] := by
      left
      refine ⟨?_, ?_, ?_⟩
      · change 998 / 1000 - 1 / 100000 < ξ.re
        linarith
      · change 3 / 1000 - 1 / 100000 < w.re
        rw [hw]; norm_num
      · change 4 / 10 - 1 / 100000 < z.re
        rw [hz]; norm_num
    have hrow := zeroFreeAux_rowKernel_shell_height_bound (R := R) (sd := sd) (W := W)
      (η := η) (U := U) (HA := HA) (HC := HC) u Z T ε ξ w z hZpos hTpos hε
      hShell.2.le hCD.le hCP.le hCK.le hCH.le hB.le hAF.le hGap
      (hDecay ξ w z hξlo hξhi hw hz) (hPrincipal z hz)
      (hKummer u hu w (by rw [hw]) (by rw [hw]; norm_num))
      (hHbound u ![ξ, w, z] hpEuler) hinv hw hz
    simpa [zeroFreeAux_rowKernelHeightFiber, zeroFreeAux_rowKernelAt, C0, Ckernel, w, z] using hrow
  let B0 : ℝ := C0 * Real.exp (ξ.im ^ 2)
  have hGaussian : ∀ v : ℝ × ℝ,
      ‖zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ v‖ ≤
        B0 * Real.exp (-(1 / 2 : ℝ) * v.2 ^ 2) * (1 + |v.1|) ^ (-3 : ℝ) := by
    intro v
    have hpoly : (1 + |v.2|) ^ (-Adec) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg v.2]) (by linarith)
    have htail : Real.exp (-((ξ.im + v.2) ^ 2)) * (1 + |v.2|) ^ (-Adec) ≤
        Real.exp (ξ.im ^ 2) * Real.exp (-(1 / 2 : ℝ) * v.2 ^ 2) := by
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hpoly).trans
        (zeroFreeAux_gaussian_shift_bound ξ.im v.2)
    calc
      _ ≤ C0 * Real.exp (-((ξ.im + v.2) ^ 2)) * (1 + |v.2|) ^ (-Adec) *
          (1 + |v.1|) ^ (-3 : ℝ) := hpoint v
      _ = (C0 * (Real.exp (-((ξ.im + v.2) ^ 2)) * (1 + |v.2|) ^ (-Adec))) *
          (1 + |v.1|) ^ (-3 : ℝ) := by ring
      _ ≤ (C0 * (Real.exp (ξ.im ^ 2) * Real.exp (-(1 / 2 : ℝ) * v.2 ^ 2))) *
          (1 + |v.1|) ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail hC0)
          (Real.rpow_nonneg (by positivity) _)
      _ = _ := by dsimp [B0]; ring
  have hfKernel := zeroFreeAux_rowKernel_integrable_of_gaussian_bound (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) hEuler u hu Z hZpos ξ hξlo B0
    (fun v => by simpa [zeroFreeAux_rowKernelHeightFiber, zeroFreeAux_rowKernelAt, Complex.ofReal_div] using hGaussian v)
  have hfiber : Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume) := by
    change Integrable (fun v : ℝ × ℝ => rowKernel R sd W η U HA HC u Z ξ
      (((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I)
      (((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I)) (volume.prod volume)
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
      Measure.volume_eq_prod ℝ ℝ] using hfKernel
  have hpair := zeroFreeAux_vertical_pair_height_bound (σw := 3 / 1000) (σz := 4 / 10)
    (fun w z => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z ξ w z) hfiber
    Adec Ac (A1 + 2) C0 Cconv ξ.im hAdec (by linarith) hAcAdec hC0 hCconv.le
    hpoint (hconv ξ.im)
  have hbound : ‖zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z ξ‖ ≤
      Cpair * Z ^ Estar ξ.re (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε) *
        (1 + |ξ.im|) ^ (-(A1 + 2)) := by
    simpa [zeroFreeAux_rowKernelHeightPair, Cpair, C0, Iw, mul_assoc, mul_left_comm, mul_comm] using hpair
  refine ⟨hfiber, hbound.trans ?_⟩
  gcongr
  linarith

theorem zeroFreeAux_rowKernel_right_pair_integrable (hEuler : EulerHypotheses R η)
    (ε A1 : ℝ) (hε : 0 < ε) (hA1 : 1 / ZD.ρ < A1)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : ZD.U0 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (hGood : u ∉ ZD.E T)
    (Z : ℝ) (hZ : 2 ≤ Z) :
    Integrable (fun t : ℝ => zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z
      ((1 + δ1 : ℝ) + t * Complex.I)) := by
  obtain ⟨C, hC, hbound⟩ := zeroFreeAux_rowKernel_good_pair_bounds (R := R) (sd := sd) (W := W)
    (η := η) (U := U) (HA := HA) (HC := HC) (ZD := ZD) hEuler ε A1 hε hA1
  have hZpos : 0 < Z := by linarith
  let ξLine : ℝ → ℂ := fun t => ((1 + δ1 : ℝ) : ℂ) + t * Complex.I
  have hξcont : Continuous ξLine := by fun_prop
  have hξre (t : ℝ) : (ξLine t).re = 1 + δ1 := by simp [ξLine]
  have hξlo (t : ℝ) : 998 / 1000 ≤ (ξLine t).re := by rw [hξre]; norm_num [δ1]
  have hdata (t : ℝ) := hbound Z T hZ hT u hu hShell hGood (ξLine t) (hξlo t)
    (by rw [hξre]) (Or.inl (hξre t))
  have hrow : rowTwist η U u ≠ 1 := by
    intro heq
    exact hGood (ZD.covers T hT u hShell (Or.inl heq))
  have hrowEq : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have hrowFin : IsOfFinOrder (rowTwist η U u) := by
    rw [hrowEq]
    exact U.omega_finiteOrder u
  let Lr : HeckeLContinuation (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose
  have hLr : Lr.value = HA.L (rowTwist η U u) :=
    (HA.2.2.1 (rowTwist η U u) hrowFin hrow).choose_spec
  have hDiffLr : Differentiable ℂ (HA.L (rowTwist η U u)) := by
    rw [← hLr]
    exact Lr.differentiable
  have hDiffLSr : Differentiable ℂ (HA.LS S (rowTwist η U u)) := by
    unfold HeckeAnalysis.LS
    exact hDiffLr.mul (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (rowTwist η U u))
  have hInvMeas : Measurable (fun t : ℝ => (HA.LS S (rowTwist η U u) (ξLine t))⁻¹) :=
    (hDiffLSr.continuous.comp hξcont).measurable.inv
  have hHP := po_H_product (R := R) (η := η) (U := U) (HC := HC) hEuler
  have hHdiff : DifferentiableOn ℂ (HC.H u) {p | eulerNeighborhood p} := hHP.2.1 u
  let J : ℝ → ℝ × ℝ → ℂ := fun t => zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z (ξLine t)
  have hMeasRight : ∀ v : ℝ × ℝ, Measurable (fun t : ℝ => J t v) := by
    intro v
    let w : ℂ := ((3 / 1000 : ℝ) : ℂ) + v.1 * Complex.I
    let z : ℂ := ((4 / 10 : ℝ) : ℂ) + v.2 * Complex.I
    have hw : w.re = 3 / 1000 := by simp [w]
    have hz : z.re = 4 / 10 := by simp [z]
    let pLine : ℝ → Triple := fun t => ![ξLine t, w, z]
    have hpcont : Continuous pLine := by fun_prop
    have heuler : ∀ t, eulerNeighborhood (pLine t) := by
      intro t
      left
      refine ⟨?_, ?_, ?_⟩
      · change 998 / 1000 - 1 / 100000 < (ξLine t).re
        rw [hξre]; norm_num [δ1]
      · change 3 / 1000 - 1 / 100000 < w.re
        rw [hw]; norm_num
      · change 4 / 10 - 1 / 100000 < z.re
        rw [hz]; norm_num
    have hHLine : Continuous (fun t : ℝ => HC.H u ![ξLine t, w, z]) :=
      hHdiff.continuousOn.comp_continuous hpcont heuler
    have hbaseZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
    have hExpo : Continuous (fun t : ℝ => ξLine t + z - 1) := by fun_prop
    have hCpow : Continuous (fun t : ℝ => (Z : ℂ) ^ (ξLine t + z - 1)) :=
      hExpo.const_cpow (Or.inl hbaseZ)
    have hExp : Continuous (fun t : ℝ => Complex.exp ((ξLine t + z - 1) ^ 2)) := by fun_prop
    have hMellin : Continuous (fun t : ℝ =>
        mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξLine t) w z) := by
      unfold mellinWeight
      exact ((((continuous_const.mul hCpow).mul continuous_const).mul hExp).mul
        continuous_const).mul continuous_const
    have hNum : Continuous (fun t : ℝ =>
        mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξLine t) w z *
          (U.q u : ℂ) ^ (-z) * HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w *
            HC.H u ![ξLine t, w, z]) :=
      (((hMellin.mul continuous_const).mul continuous_const).mul continuous_const).mul hHLine
    change Measurable (fun t : ℝ => rowKernel R sd W η U HA HC u Z (ξLine t) w z)
    unfold rowKernel
    simp only [div_eq_mul_inv]
    exact hNum.measurable.mul hInvMeas
  have hFiberCont : ∀ t : ℝ, Continuous (fun v : ℝ × ℝ => J t v) := by
    intro t
    have hc := zeroFreeAux_rowKernel_continuous_wz (R := R) (sd := sd) (W := W)
      (η := η) (U := U) (HA := HA) (HC := HC) hEuler u hu Z hZpos (ξLine t) (hξlo t)
    simpa [J, zeroFreeAux_rowKernelHeightFiber, zeroFreeAux_rowKernelAt, Complex.ofReal_div] using hc
  have hSwap : Measurable (Function.uncurry (fun v : ℝ × ℝ => fun t : ℝ => J t v)) :=
    measurable_uncurry_of_continuous_of_measurable hFiberCont hMeasRight
  have hJoint : StronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => J p.1 p.2) := by
    have hs : StronglyMeasurable
        ((Function.uncurry (fun v : ℝ × ℝ => fun t : ℝ => J t v)) ∘
          (Prod.swap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ)) :=
      hSwap.stronglyMeasurable.comp_measurable measurable_swap
    simpa only [Function.comp_def, Function.uncurry, Prod.swap] using hs
  have hIntMeas : StronglyMeasurable (fun t : ℝ => ∫ v : ℝ × ℝ, J t v) :=
    hJoint.integral_prod_right'
  have hPairEq (t : ℝ) : zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z (ξLine t) =
      (1 / (2 * Real.pi) : ℂ) ^ 2 * ∫ v : ℝ × ℝ, J t v := by
    have hf : Integrable (J t) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (hdata t).1
    exact zeroFreeAux_vertical_pair_eq_integral_prod (σw := 3 / 1000) (σz := 4 / 10)
      (fun w z => zeroFreeAux_rowKernelAt R sd W η U HA HC u Z (ξLine t) w z) hf
  have hPairMeas : StronglyMeasurable (fun t : ℝ =>
      zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z (ξLine t)) := by
    have hs : StronglyMeasurable (fun t : ℝ => (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ∫ v : ℝ × ℝ, J t v) := stronglyMeasurable_const.mul hIntMeas
    convert hs using 1
    ext t
    exact hPairEq t
  have hA1pos : 0 < A1 := lt_trans (one_div_pos.mpr ZD.ρ_pos) hA1
  have hTail : Integrable (fun t : ℝ => (1 + |t|) ^ (-(A1 + 2))) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < A1 + 2 := by simp; linarith
    simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) hdim
  have hdom := hTail.const_mul (C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) *
    T ^ (1 / 10 + ε))
  apply hdom.mono' hPairMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa [ξLine] using (hdata t).2)


end ZeroFree

end ArtinPrimitiveRoots.A2
