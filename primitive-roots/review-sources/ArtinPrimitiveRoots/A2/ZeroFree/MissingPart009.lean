import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart006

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

theorem zeroFreeAux_rows_small_real_majorant_integrable (Aconv Cconv : ℝ)
    (hAconv : 1 < Aconv) (hCconv : 0 < Cconv)
    (hconv : ∀ T : ℝ, ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) *
      (1 + |v|) ^ (-Aconv) ≤ Cconv * (1 + |T|) ^ (-2 : ℝ)) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
      Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ)) (volume.prod (volume.prod volume)) := by
  let fW : ℝ → ℝ := fun t => (1 + |t|) ^ (-2 : ℝ)
  let fZ : ℝ → ℝ → ℝ := fun x z =>
    Real.exp (-((x + z) ^ 2)) * (1 + |z|) ^ (-Aconv)
  let g : ℝ × (ℝ × ℝ) → ℝ := fun p => fZ p.1 p.2.2 * fW p.2.1
  have hWint : Integrable fW := by
    simpa [fW] using zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  have hWnonneg : ∀ t, 0 ≤ fW t := by intro t; dsimp [fW]; positivity
  have hZint (x : ℝ) : Integrable (fZ x) := by
    simpa [fZ] using zeroFreeAux_rows_integrable_shifted_gaussian_poly Aconv x hAconv
  have hpowcont (q : ℝ) : Continuous (fun t : ℝ => (1 + |t|) ^ q) := by
    have hbase : Continuous (fun t : ℝ => 1 + |t|) := by fun_prop
    apply hbase.rpow_const
    intro t
    exact Or.inl (ne_of_gt (by positivity))
  have hgauss : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      Real.exp (-((p.1 + p.2.2) ^ 2))) := by fun_prop
  have hpolyZ : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      (1 + |p.2.2|) ^ (-Aconv)) := by
    have hmap : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := by fun_prop
    exact (hpowcont (-Aconv)).comp hmap
  have hpolyW : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      (1 + |p.2.1|) ^ (-2 : ℝ)) := by
    have hmap : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := by fun_prop
    exact (hpowcont (-2 : ℝ)).comp hmap
  have hGcont : Continuous g := by
    dsimp [g, fW, fZ]
    exact (hgauss.mul hpolyZ).mul hpolyW
  have hGmeas : AEStronglyMeasurable g (volume.prod (volume.prod volume)) :=
    hGcont.aestronglyMeasurable
  have hsection (x : ℝ) :
      Integrable (fun p : ℝ × ℝ => fW p.1 * fZ x p.2) (volume.prod volume) :=
    hWint.mul_prod (hZint x)
  let Iw : ℝ := ∫ t : ℝ, fW t
  have hIw : 0 ≤ Iw := by
    dsimp [Iw]
    exact integral_nonneg fun t => hWnonneg t
  have hsectionNormEq (x : ℝ) :
      (∫ p : ℝ × ℝ, ‖fW p.1 * fZ x p.2‖) =
        ∫ p : ℝ × ℝ, fW p.1 * fZ x p.2 := by
    apply integral_congr_ae
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg]
    positivity
  have hsectionIntegral (x : ℝ) :
      (∫ p : ℝ × ℝ, fW p.1 * fZ x p.2) = Iw * ∫ z : ℝ, fZ x z := by
    calc
      _ = ∫ t : ℝ, ∫ z : ℝ, fW t * fZ x z :=
        integral_prod _ (hsection x)
      _ = ∫ t : ℝ, fW t * (∫ z : ℝ, fZ x z) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [integral_const_mul]
      _ = Iw * ∫ z : ℝ, fZ x z := by
        rw [integral_mul_const]
  have hsectionBound (x : ℝ) :
      (∫ p : ℝ × ℝ, ‖fW p.1 * fZ x p.2‖) ≤
        (Iw * Cconv) * (1 + |x|) ^ (-2 : ℝ) := by
    rw [hsectionNormEq, hsectionIntegral]
    calc
      _ ≤ Iw * (Cconv * (1 + |x|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hconv x) hIw
      _ = _ := by ring
  have hpolyInt : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) :=
    zeroFreeAux_rows_integrable_poly_decay (p := (2 : ℝ)) (by norm_num)
  let gout : ℝ → ℝ := fun x => (Iw * Cconv) * (1 + |x|) ^ (-2 : ℝ)
  have hgout : Integrable gout := by
    simpa [gout, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
      hpolyInt.const_mul (Iw * Cconv)
  have hnormMeas : AEStronglyMeasurable
      (fun x : ℝ => ∫ p : ℝ × ℝ, ‖g (x, p)‖) volume :=
    hGmeas.norm.integral_prod_right'
  have hnormFunction : Integrable
      (fun x : ℝ => ∫ p : ℝ × ℝ, ‖g (x, p)‖) := by
    apply hgout.mono' hnormMeas
    filter_upwards [] with x
    have hnon : 0 ≤ ∫ p : ℝ × ℝ, ‖g (x, p)‖ :=
      integral_nonneg fun p => norm_nonneg _
    have houter : 0 ≤ gout x := by dsimp [gout]; positivity
    have hboundG : (∫ p : ℝ × ℝ, ‖g (x, p)‖) ≤ gout x := by
      calc
        _ = ∫ p : ℝ × ℝ, ‖fW p.1 * fZ x p.2‖ := by
          apply integral_congr_ae
          filter_upwards [] with p
          simp [g, fW, fZ, mul_comm]
        _ ≤ _ := by simpa [gout] using hsectionBound x
    have hnormBound :
        ‖∫ p : ℝ × ℝ, ‖g (x, p)‖‖ ≤ gout x := by
      rw [Real.norm_eq_abs, abs_of_nonneg hnon]
      exact hboundG
    exact hnormBound
  exact (integrable_prod_iff hGmeas).2
    ⟨ae_of_all _ (fun x => by simpa [g, mul_comm] using hsection x), hnormFunction⟩

theorem zeroFreeAux_rows_small_kernel_line_continuous (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 0 < Z) (u : U.U) (hu : u ≠ U.one)
    (σξ σw σz : ℝ)
    (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4)
    (hwlo : 3 / 1000 ≤ σw) (hwhi : σw ≤ 4)
    (hzlo : 4 / 10 ≤ σz) (hzhi : σz ≤ 2) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      rowKernel R sd W η U HA HC u Z
        (σξ + p.1 * Complex.I) (σw + p.2.1 * Complex.I) (σz + p.2.2 * Complex.I)) := by
  let ξp : ℝ × (ℝ × ℝ) → ℂ := fun p => σξ + p.1 * Complex.I
  let wp : ℝ × (ℝ × ℝ) → ℂ := fun p => σw + p.2.1 * Complex.I
  let zp : ℝ × (ℝ × ℝ) → ℂ := fun p => σz + p.2.2 * Complex.I
  have hξcont : Continuous ξp := by fun_prop
  have hwcont : Continuous wp := by fun_prop
  have hzcont : Continuous zp := by fun_prop
  have hξre (p : ℝ × (ℝ × ℝ)) : (ξp p).re = σξ := by simp [ξp]
  have hwre (p : ℝ × (ℝ × ℝ)) : (wp p).re = σw := by simp [wp]
  have hzre (p : ℝ × (ℝ × ℝ)) : (zp p).re = σz := by simp [zp]
  obtain ⟨hMdiff, hWdiff, _, _, _⟩ := (po_weights_exist R sd).2 W
  have hMlineOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => weightM R sd W (zp p)) Set.univ := by
    apply hMdiff.continuousOn.comp hzcont.continuousOn
    intro p hp
    change 0 < (zp p).re
    rw [hzre]
    exact lt_of_lt_of_le (by norm_num) hzlo
  have hMline : Continuous (fun p : ℝ × (ℝ × ℝ) => weightM R sd W (zp p)) :=
    continuousOn_univ.mp hMlineOn
  have hWline : Continuous (fun p : ℝ × (ℝ × ℝ) => weightW1hat W (wp p)) :=
    hWdiff.continuous.comp hwcont
  have hXbase : ((Z ^ a : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZ a))
  have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hYbase : ((Z ^ b : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZ b))
  have hMellin : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξp p) (wp p) (zp p)) := by
    unfold mellinWeight
    have hXexp : Continuous (fun p : ℝ × (ℝ × ℝ) => (1 / 2 : ℂ) - zp p) := by fun_prop
    have hZexp : Continuous (fun p : ℝ × (ℝ × ℝ) => ξp p + zp p - 1) := by fun_prop
    have hYexp : Continuous (fun p : ℝ × (ℝ × ℝ) => wp p - 1) := by fun_prop
    have hX : Continuous (fun p => ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - zp p)) := by
      exact hXexp.const_cpow (Or.inl hXbase)
    have hZ : Continuous (fun p => (Z : ℂ) ^ (ξp p + zp p - 1)) := by
      exact hZexp.const_cpow (Or.inl hZbase)
    have hY : Continuous (fun p => ((Z ^ b : ℝ) : ℂ) ^ (wp p - 1)) := by
      exact hYexp.const_cpow (Or.inl hYbase)
    have hG : Continuous (fun p => Complex.exp ((ξp p + zp p - 1) ^ 2)) := by fun_prop
    exact (((((hX.mul hZ).mul hY).mul hG).mul hMline).mul hWline)
  have hKfin : IsOfFinOrder (U.kummer u) := zeroFreeAux_rows_kummer_finiteOrder R η U hEuler u
  have hKne : U.kummer u ≠ 1 := by
    intro h
    exact hu ((U.kummer_principal_iff u).mp h)
  have hKdiff : Differentiable ℂ (HA.LS S (U.kummer u)) :=
    zeroFreeAux_rows_small_LS_differentiable (HA := HA) (S := S) (U.kummer u) hKfin hKne
  have hKline : Continuous (fun p : ℝ × (ℝ × ℝ) => HA.LS S (U.kummer u) (wp p)) :=
    hKdiff.continuous.comp hwcont
  have hLzDiff : DifferentiableOn ℂ (HA.LS S (1 : HeckeChar F)) {s | 1 < s.re} :=
    zeroFreeAux_rows_LS_trivial_differentiableOn HA S
  let zsix : ℝ × (ℝ × ℝ) → ℂ := fun p => 6 * zp p
  have hzsixCont : Continuous zsix := by fun_prop
  have hzsixMaps : MapsTo zsix Set.univ {s | 1 < s.re} := by
    intro p hp
    change 1 < (6 * zp p).re
    rw [show (6 * zp p).re = 6 * (zp p).re by simp, hzre]
    nlinarith [hzlo]
  have hLzOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (zsix p)) Set.univ := by
    apply hLzDiff.continuousOn.comp hzsixCont.continuousOn
    exact hzsixMaps
  have hLzline : Continuous (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (zsix p)) :=
    continuousOn_univ.mp hLzOn
  have htw : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have htwfin : IsOfFinOrder (rowTwist η U u) := by rw [htw]; exact U.omega_finiteOrder u
  obtain ⟨fω, hfω⟩ := U.omega_primitive u
  have htwprim : IsPrimitiveConductor (rowTwist η U u) fω := by rw [htw]; exact hfω
  have hInvDiff : DifferentiableOn ℂ (HA.LS S (rowTwist η U u)) {s | 1 < s.re} :=
    zeroFreeAux_rows_small_LS_differentiableOn (HA := HA) (S := S) (rowTwist η U u) htwfin
  have hInvNe : ∀ s, 1 < s.re → HA.LS S (rowTwist η U u) s ≠ 0 := by
    intro s hs
    exact (zeroFreeAux_rows_LS_inverse_bound HA S (rowTwist η U u) htwfin fω htwprim hs).1
  have hInvOn : DifferentiableOn ℂ
      (fun s => (HA.LS S (rowTwist η U u) s)⁻¹) {s | 1 < s.re} := by
    apply hInvDiff.inv
    intro s hs
    exact hInvNe s hs
  have hξMaps : MapsTo ξp Set.univ {s | 1 < s.re} := by
    intro p hp
    change 1 < (ξp p).re
    rw [hξre]
    have hδ : 0 < δ1 := by norm_num [δ1]
    linarith [hξlo]
  have hInvOnLine : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) => (HA.LS S (rowTwist η U u) (ξp p))⁻¹) Set.univ := by
    apply hInvOn.continuousOn.comp hξcont.continuousOn
    exact hξMaps
  have hInvLine : Continuous
      (fun p : ℝ × (ℝ × ℝ) => (HA.LS S (rowTwist η U u) (ξp p))⁻¹) :=
    continuousOn_univ.mp hInvOnLine
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  let pmap : ℝ × (ℝ × ℝ) → Triple := fun p => ![ξp p, wp p, zp p]
  have hpmap : Continuous pmap := by fun_prop
  have hMaps : MapsTo pmap Set.univ {p | eulerNeighborhood p} := by
    intro p hp
    left
    change (998 / 1000 - 1 / 100000 < (ξp p).re ∧
      3 / 1000 - 1 / 100000 < (wp p).re ∧ 4 / 10 - 1 / 100000 < (zp p).re)
    refine ⟨?_, ?_, ?_⟩
    · rw [hξre]
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith [hξlo]
    · rw [hwre]
      linarith [hwlo]
    · rw [hzre]
      linarith [hzlo]
  have hHCOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => HC.H u (pmap p)) Set.univ := by
    apply (hHP.2.1 u).continuousOn.comp hpmap.continuousOn
    exact hMaps
  have hHCline : Continuous (fun p : ℝ × (ℝ × ℝ) => HC.H u ![ξp p, wp p, zp p]) := by
    have h := continuousOn_univ.mp hHCOn
    simpa [pmap] using h
  have hqbase : (U.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (U.q_pos u))
  have hqexp : Continuous (fun p : ℝ × (ℝ × ℝ) => -zp p) := by fun_prop
  have hqline : Continuous (fun p : ℝ × (ℝ × ℝ) => (U.q u : ℂ) ^ (-zp p)) := by
    exact hqexp.const_cpow (Or.inl hqbase)
  change Continuous (fun p : ℝ × (ℝ × ℝ) =>
    (mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξp p) (wp p) (zp p) *
      (U.q u : ℂ) ^ (-zp p) * HA.LS S 1 (zsix p) * HA.LS S (U.kummer u) (wp p) *
        HC.H u ![ξp p, wp p, zp p]) / HA.LS S (rowTwist η U u) (ξp p))
  simp only [div_eq_mul_inv]
  have h₁ := hMellin.mul hqline
  have h₂ := h₁.mul hLzline
  have h₃ := h₂.mul hKline
  have h₄ := h₃.mul hHCline
  exact h₄.mul hInvLine


end ZeroFree

end ArtinPrimitiveRoots.A2
