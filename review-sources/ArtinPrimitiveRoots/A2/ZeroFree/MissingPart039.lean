import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart032
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart038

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
theorem zeroFreeAux_zeroDensityData_nonempty : Nonempty (ZeroDensityData η U HA) := by
  classical
  have hωη : U.omega U.one = η := by
    rw [U.omega_induces_twist, U.kummer_one]
    apply ContinuousMonoidHom.ext
    intro x
    change η x * ((1 : ℂˣ)⁻¹) = η x
    simp
  have hη : IsOfFinOrder η := by
    rw [← hωη]
    exact U.omega_finiteOrder U.one
  let L : ∀ u : U.U, U.omega u ≠ 1 → HeckeLContinuation (U.omega u) :=
    fun u hn => Classical.choose (HA.2.2.1 (U.omega u) (U.omega_finiteOrder u) hn)
  have hLeq (u : U.U) (hn : U.omega u ≠ 1) : (L u hn).value = HA.L (U.omega u) :=
    Classical.choose_spec (HA.2.2.1 (U.omega u) (U.omega_finiteOrder u) hn)
  let Linc : ∀ u : U.U, U.omega u ≠ 1 →
      IncompleteHeckeLContinuation S (η * (U.kummer u)⁻¹) := fun u hn => {
    value := HA.LS S (η * (U.kummer u)⁻¹)
    differentiableOn := by
      have hc : Differentiable ℂ (HA.L (U.omega u)) := by
        rw [← hLeq u hn]
        exact (L u hn).differentiable
      rw [U.omega_induces_twist] at hc
      unfold HeckeAnalysis.LS
      exact hc.differentiableOn.mul
        (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (η * (U.kummer u)⁻¹)).differentiableOn
    agrees := by
      intro s hs
      have hχ : IsOfFinOrder (η * (U.kummer u)⁻¹) := by
        rw [← U.omega_induces_twist]
        exact U.omega_finiteOrder u
      unfold HeckeAnalysis.LS
      have hraw : HA.L (η * (U.kummer u)⁻¹) s =
          heckeLSeries (η * (U.kummer u)⁻¹) s := HA.2.1 _ s hs
      rw [hraw, ← zeroFreeAux_incompleteHeckeLSeries_eq_complete_factors _ hχ s hs] }
  have hfactor (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (s : ℂ) (hs : 0 < s.re) :
      (∏ v ∈ S.Sf, (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hqpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hqpos]
      rfl
    have hsmall : ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      calc
        _ = ‖χ.primeValue v‖ * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (zeroFreeAux_primeValue_norm_le_one χ hχ v) (norm_nonneg _)
        _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by rw [one_mul, hpow]
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
    intro hz
    have heq := congrArg norm (sub_eq_zero.mp hz)
    simp only [norm_one] at heq
    linarith
  haveI : IsTotallyComplex F := D.isTotallyComplex
  obtain ⟨AF, hAF, hGrowth⟩ := zf_convexity_growth_bound (F := F)
  obtain ⟨ρ, U0, Cexc, E, hρ, hρupper, hU0, hCexc, hmain, hrec⟩ :=
    Proofs.A2ZeroDetect.zero_density_core S D η hη U L Linc AF hAF AF hAF hGrowth
  refine ⟨⟨ρ, hρ, U0, hU0, Cexc, hCexc, E, ?_, ?_, ?_, ?_⟩⟩
  · intro T hT u hu
    exact (hmain T hT).1 u hu
  · intro T hT
    simpa only [Real.rpow_eq_pow] using (hmain T hT).2.1
  · intro T hT u hu hbad
    have heq := U.omega_induces_twist u
    apply (hmain T hT).2.2 u hu.1 hu.2
    rcases hbad with hp | ⟨s, hs, ht, hz⟩
    · exact Or.inl (heq.trans hp)
    · by_cases hn : U.omega u = 1
      · exact Or.inl hn
      · refine Or.inr ⟨hn, s, hs, ht, ?_⟩
        rw [hLeq u hn, heq]
        exact hz
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := hrec ε hε
    refine ⟨C, hC, ?_⟩
    intro T hT u hu hgood s hs ht
    have heq := U.omega_induces_twist u
    have hn : U.omega u ≠ 1 := by
      intro hp
      exact hgood ((hmain T hT).2.2 u hu.1 hu.2 (Or.inl hp))
    have hl : HA.L (U.omega u) s ≠ 0 := by
      intro hz
      apply hgood
      apply (hmain T hT).2.2 u hu.1 hu.2
      refine Or.inr ⟨hn, s, by linarith, ?_, ?_⟩
      · have hpow : 0 ≤ T ^ ρ := Real.rpow_nonneg (by linarith) _
        have hheight : |s.im| ≤ 4 * T ^ ρ := by nlinarith
        simpa only [Real.rpow_eq_pow] using hheight
      · rw [hLeq u hn]
        exact hz
    constructor
    · change HA.L (η * (U.kummer u)⁻¹) s *
        (∏ v ∈ S.Sf, (1 - (η * (U.kummer u)⁻¹).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0
      rw [← heq]
      exact mul_ne_zero hl (hfactor _ (U.omega_finiteOrder u) s (by linarith))
    · have hh := hb T hT u hu.1 hu.2 hgood hn s hs ht
      exact hh

theorem zeroFreeAux_rowKernel_right_integrable_of_shell (hEuler : EulerHypotheses R η)
    (ε A1 : ℝ) (hε : 0 < ε) (hA1 : 1 / ZD.ρ < A1)
    (u : U.U) (hu : u ≠ U.one) (T : ℝ) (hT : 2 ≤ T)
    (hShell : u ∈ frequencyDyad η U T) (Z : ℝ) (hZ : 2 ≤ Z) :
    (∀ ξ : ℂ, ξ.re = 1 + δ1 →
      Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume)) ∧
    Integrable (fun t : ℝ => zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z
      ((1 + δ1 : ℝ) + t * Complex.I)) := by
  obtain ⟨AF, Ac, Adec, Cconv, CD, CP, CK, CH,
      hAF, hAc, hGap, hAcAdec, hCconv, hCD, hCP, hCK, hCH,
      hconv, hDecay, hPrincipal, hKummer, hHbound⟩ :=
    zeroFreeAux_rowKernel_good_constants (R := R) (sd := sd) (W := W) (η := η) (U := U)
      (HA := HA) (HC := HC) (ZD := ZD) hEuler ε A1 hε hA1
  let Bright : ℝ := (NumberField.dedekindZeta F (1 + δ1)).re *
    zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) + 1
  let B : ℝ := |Bright| + 1
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg Bright]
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
  have hZpos : 0 < Z := by linarith
  have hTpos : 0 < T := by linarith
  have hTp : 1 ≤ T ^ (ε / 3) := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
      (by linarith : (0 : ℝ) ≤ ε / 3)
    simpa only [Real.rpow_zero] using hp
  have hboundAll (ξ : ℂ) (hξright : ξ.re = 1 + δ1) :
      Integrable (zeroFreeAux_rowKernelHeightFiber R sd W η U HA HC u Z ξ) (volume.prod volume) ∧
        ‖zeroFreeAux_rowKernelHeightPair R sd W η U HA HC u Z ξ‖ ≤
          Cpair * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (1 / 10 + ε) *
            (1 + |ξ.im|) ^ (-(A1 + 2)) := by
    have hξlo : 998 / 1000 ≤ ξ.re := by rw [hξright]; norm_num [δ1]
    have hξhi : ξ.re ≤ 1 + δ1 := hξright.le
    have hinv : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ B * T ^ (ε / 3) := by
      calc
        _ ≤ Bright := zeroFreeAux_rowTwist_right_inverse_bound (S := S) (η := η) (U := U)
          (HA := HA) u ξ hξright
        _ ≤ B := hBrightB
        _ ≤ B * T ^ (ε / 3) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hTp hB.le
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
    exact ⟨hfiber, by simpa only [hξright] using hbound⟩
  refine ⟨fun ξ hξ => (hboundAll ξ hξ).1, ?_⟩
  let ξLine : ℝ → ℂ := fun t => ((1 + δ1 : ℝ) : ℂ) + t * Complex.I
  have hξcont : Continuous ξLine := by fun_prop
  have hξre (t : ℝ) : (ξLine t).re = 1 + δ1 := by simp [ξLine]
  have hξlo (t : ℝ) : 998 / 1000 ≤ (ξLine t).re := by rw [hξre]; norm_num [δ1]
  have hdata (t : ℝ) := hboundAll (ξLine t) (hξre t)
  have hrowEq : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have hrowFin : IsOfFinOrder (rowTwist η U u) := by
    rw [hrowEq]
    exact U.omega_finiteOrder u
  have hDiffLr : DifferentiableOn ℂ (HA.L (rowTwist η U u)) {s : ℂ | 1 < s.re} := by
    by_cases hrow : rowTwist η U u = 1
    · rw [hrow]
      apply HA.2.2.2.1.mono
      intro s hs
      change 1 < s.re at hs
      change s ≠ 1
      intro heq
      have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
    · obtain ⟨Lr, hLr⟩ := HA.2.2.1 (rowTwist η U u) hrowFin hrow
      have hEq : Lr.value = HA.L (rowTwist η U u) := hLr
      rw [← hEq]
      exact Lr.differentiable.differentiableOn
  have hDiffLSr : DifferentiableOn ℂ (HA.LS S (rowTwist η U u))
      {s : ℂ | 1 < s.re} := by
    unfold HeckeAnalysis.LS
    exact hDiffLr.mul
      (zeroFreeAux_omittedEulerFactors_differentiable (S := S) (rowTwist η U u)).differentiableOn
  have hLSLine : Continuous (fun t : ℝ => HA.LS S (rowTwist η U u) (ξLine t)) :=
    hDiffLSr.continuousOn.comp_continuous hξcont (by
      intro t
      change 1 < (ξLine t).re
      rw [hξre]
      norm_num [δ1])
  have hInvMeas : Measurable (fun t : ℝ => (HA.LS S (rowTwist η U u) (ξLine t))⁻¹) :=
    hLSLine.measurable.inv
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
  have hdom := hTail.const_mul (Cpair * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) *
    T ^ (1 / 10 + ε))
  apply hdom.mono' hPairMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa [ξLine] using (hdata t).2)



end ZeroFree

end ArtinPrimitiveRoots.A2
