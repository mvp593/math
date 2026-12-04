import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart013
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart015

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

theorem zeroFreeAux_rows_sol_mellin_w_one (Z : ℝ) (hZ : 0 < Z) (ξ z : ℂ) :
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 z =
      (Z : ℂ) ^ ((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W 1 := by
  have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hlog : (Complex.log (Z : ℂ) * (a : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log hZ.le]
    simp
  have hXpow : ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z) =
      (Z : ℂ) ^ ((a : ℂ) * ((1 / 2 : ℂ) - z)) := by
    rw [Complex.ofReal_cpow hZ.le a]
    exact (Complex.cpow_mul (x := (Z : ℂ)) (y := (a : ℂ)) ((1 / 2 : ℂ) - z)
      (by rw [hlog]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hlog]; exact Real.pi_pos.le)).symm
  have hExponent : (a : ℂ) * ((1 / 2 : ℂ) - z) + (ξ + z - 1) =
      (a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z := by
    simp only [h0, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold mellinWeight
  rw [hXpow]
  simp only [sub_self, Complex.cpow_zero, mul_one]
  rw [← Complex.cpow_add _ _ hZbase, hExponent]

theorem zeroFreeAux_rows_sol_principal_right_kernel_control
    (hEuler : EulerHypotheses R η) (A0 : ℝ) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ ξ w z : ℂ,
      1 + δ1 ≤ ξ.re → ξ.re ≤ 4 → w.re = 4 →
      1 / 6 + δ1 ≤ z.re → z.re ≤ 2 →
        ‖rowKernel R sd W η U HA HC U.one Z ξ w z‖ ≤
          C * Z ^ Estar ξ.re w.re z.re *
            Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
  let σ : ℝ := 1 + 6 * δ1
  have hσ : 1 < σ := by norm_num [σ, δ1]
  let CS : ℝ := 2 ^ S.Sf.card
  let Cζ : ℝ := (NumberField.dedekindZeta F (σ : ℂ)).re
  let CZ : ℝ := Cζ * CS
  have hCζ : 0 ≤ Cζ := zeroFreeAux_rows_small_dedekindZeta_real_nonneg (F := F) σ hσ
  have hCZ : 0 ≤ CZ := by dsimp [CZ, CS]; positivity
  have hOne : IsOfFinOrder (1 : HeckeChar F) := by simp
  have hOnePrim : IsPrimitiveConductor (1 : HeckeChar F) ⊤ := by
    refine ⟨by simp, ?_, ?_⟩
    · intro v x hx hxinv hval
      change (1 : HeckeChar F).loc v x = 1
      simp [HeckeChar.loc]
    · intro g hg hgc
      have hnorm : Ideal.absNorm g ≠ 0 := by
        intro h
        exact hg (Ideal.absNorm_eq_zero_iff.mp h)
      simpa using (Nat.one_le_iff_ne_zero.mpr hnorm)
  obtain ⟨m, ψ, hseries⟩ :=
    zeroFreeAux_rows_heckeLSeries_eq_ray (1 : HeckeChar F) hOne ⊤ hOnePrim
  have hPrincipal (s : ℂ) (hs : σ ≤ s.re) : ‖HA.LS S 1 s‖ ≤ CZ := by
    have hsone : 1 < s.re := lt_of_lt_of_le hσ hs
    have hRay := Hecke.norm_LSeriesRay_le (K := F) (s := s) ψ hsone
    have hcomplete : HA.L 1 s = Hecke.LSeriesRay ψ s := by
      calc
        HA.L 1 s = heckeLSeries (1 : HeckeChar F) s := HA.2.1 1 s hsone
        _ = Hecke.LSeriesRay ψ s := hseries s hsone
    have hfactor := zeroFreeAux_rows_principal_omittedFactors_norm_le (S := S) s
      (by linarith : 0 < s.re)
    have hLS : HA.LS S 1 s = Hecke.LSeriesRay ψ s *
        ∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
      unfold HeckeAnalysis.LS
      rw [hcomplete]
    have hζ : (NumberField.dedekindZeta F (s.re : ℂ)).re ≤ Cζ :=
      zeroFreeAux_rows_small_dedekindZeta_real_antitone (F := F) hσ hs
    have hRayUpper : ‖Hecke.LSeriesRay ψ s‖ ≤ Cζ := hRay.1.trans hζ
    calc
      _ = ‖Hecke.LSeriesRay ψ s‖ *
          ‖∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by rw [hLS, norm_mul]
      _ ≤ Cζ * CS := mul_le_mul hRayUpper hfactor (norm_nonneg _) hCζ
      _ = CZ := rfl
  let CW : ℝ := zeroFreeAux_rows_absNorm_majorant (F := F) * CS
  have hCW : 0 ≤ CW := by
    exact mul_nonneg zeroFreeAux_rows_absNorm_majorant_nonneg (by dsimp [CS]; positivity)
  obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
  let CI : ℝ := (NumberField.dedekindZeta F ((1 + δ1 : ℝ) : ℂ)).re * CS
  have hCI : 0 ≤ CI := by
    exact mul_nonneg
      (zeroFreeAux_rows_small_dedekindZeta_real_nonneg (F := F) (1 + δ1) (by norm_num [δ1]))
      (by dsimp [CS]; positivity)
  have hInv (ξ : ℂ) (hξ : 1 + δ1 ≤ ξ.re) : ‖(HA.LS S η ξ)⁻¹‖ ≤ CI := by
    have hsone : 1 < ξ.re := lt_of_lt_of_le (by norm_num [δ1]) hξ
    have hrecip := (zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hsone).2
    have hmono := zeroFreeAux_rows_small_dedekindZeta_real_antitone (F := F)
      (by norm_num [δ1] : 1 < 1 + δ1) hξ
    calc
      _ ≤ (NumberField.dedekindZeta F (ξ.re : ℂ)).re * CS := hrecip
      _ ≤ (NumberField.dedekindZeta F ((1 + δ1 : ℝ) : ℂ)).re * CS :=
        mul_le_mul_of_nonneg_right hmono (by dsimp [CS]; positivity)
      _ = CI := rfl
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  obtain ⟨CH, hCH, hHbound⟩ := hHP.2.2.2 (1 : ℝ) (by norm_num)
  obtain ⟨CM, hCM, hHeight⟩ := zf_height_decay R sd W
    (1 + δ1) 4 4 4 (1 / 6 + δ1) 2 A0
    (by norm_num [δ1]) le_rfl (by norm_num [δ1]) (by norm_num [δ1]) hA0
  let D0 : ℝ := CM * CZ * CW * CH * CI
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  refine ⟨D0 + 1, by positivity, ?_⟩
  intro Z hZ ξ w z hξlo hξhi hw hzlo hzhi
  have hZpos : 0 < Z := by linarith
  have hsZ : σ ≤ (6 * z).re := by
    have hre : (6 * z).re = 6 * z.re := by simp
    rw [hre]
    dsimp only [σ]
    nlinarith [hzlo]
  have hLsZ := hPrincipal (6 * z) hsZ
  have hLsW : ‖HA.LS S 1 w‖ ≤ CW :=
    zeroFreeAux_rows_LS_norm_bound HA S 1 hOne (by rw [hw]; norm_num)
  have hregion : eulerNeighborhood ![ξ, w, z] := by
    right
    change 998 / 1000 - 1 / 100000 < ξ.re ∧
      95 / 100 - 1 / 100000 < w.re ∧ 16 / 100 - 1 / 100000 < z.re
    refine ⟨lt_of_lt_of_le (by norm_num [δ1]) hξlo, ?_,
      lt_of_lt_of_le (by norm_num [δ1]) hzlo⟩
    rw [hw]
    norm_num
  have hH : ‖HC.H U.one ![ξ, w, z]‖ ≤ CH := by
    simpa only [U.q_one, Real.one_rpow, mul_one] using hHbound U.one ![ξ, w, z] hregion
  have hM := hHeight ξ w z hξlo hξhi (by rw [hw]) (by rw [hw]) hzlo hzhi
  have hMnonneg : 0 ≤ CM * Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by positivity
  have hbound := zeroFreeAux_rows_principalKernel_norm_bound_of_factors R sd W η U HA HC Z hZpos ξ w z
    (CM * Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) CZ CW CH CI
    hMnonneg hCZ hCW hCH.le hCI hM hLsZ hLsW hH (hInv ξ hξlo)
  have hTail : 0 ≤ Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
      (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by positivity
  calc
    _ ≤ Z ^ Estar ξ.re w.re z.re *
        (CM * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) * CZ * CW * CH * CI := hbound
    _ = D0 * (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) := by dsimp only [D0]; ring
    _ ≤ (D0 + 1) * (Z ^ Estar ξ.re w.re z.re * Real.exp (-((ξ.im + z.im) ^ 2)) *
        (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) :=
      mul_le_mul_of_nonneg_right (by linarith) hTail
    _ = _ := by ring

theorem zeroFreeAux_rows_sol_principal_line_continuous
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 0 < Z)
    (σξ σw σz : ℝ) (hξ : 1 + δ1 ≤ σξ)
    (hw : 95 / 100 ≤ σw) (hz : 16 / 100 ≤ σz)
    (hwne : σw ≠ 1) (hzne : 6 * σz ≠ 1) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      rowKernel R sd W η U HA HC U.one Z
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
    exact lt_of_lt_of_le (by norm_num) hz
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
  have hPLdiff : DifferentiableOn ℂ (HA.LS S (1 : HeckeChar F)) {s | s ≠ 1} := by
    have hfactor : Differentiable ℂ (fun s : ℂ =>
        ∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) := by
      refine Differentiable.fun_finsetProd ?_
      intro v hv
      have hn0 : 0 < Ideal.absNorm v.asIdeal :=
        Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
      have hn : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hn0)
      have hpow : Differentiable ℂ (fun s : ℂ =>
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
        intro s
        exact (differentiableAt_id.neg).const_cpow (Or.inl hn)
      exact (differentiable_const (1 : ℂ)).sub
        ((differentiable_const ((1 : HeckeChar F).primeValue v)).mul hpow)
    change DifferentiableOn ℂ (fun s => HA.L (1 : HeckeChar F) s *
      ∏ v ∈ S.Sf, (1 - (1 : HeckeChar F).primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) _
    exact HA.2.2.2.1.mul hfactor.differentiableOn
  have hwMaps : MapsTo wp Set.univ {s | s ≠ 1} := by
    intro p hp
    change wp p ≠ 1
    intro heq
    apply hwne
    have hre := congrArg Complex.re heq
    simpa [wp] using hre
  have hLwOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (wp p)) Set.univ :=
    hPLdiff.continuousOn.comp hwcont.continuousOn hwMaps
  have hLwline : Continuous (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (wp p)) :=
    continuousOn_univ.mp hLwOn
  let zsix : ℝ × (ℝ × ℝ) → ℂ := fun p => 6 * zp p
  have hzsixCont : Continuous zsix := by fun_prop
  have hzsixMaps : MapsTo zsix Set.univ {s | s ≠ 1} := by
    intro p hp
    change 6 * zp p ≠ 1
    intro heq
    apply hzne
    have hre := congrArg Complex.re heq
    simpa [zp] using hre
  have hLzOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (zsix p)) Set.univ :=
    hPLdiff.continuousOn.comp hzsixCont.continuousOn hzsixMaps
  have hLzline : Continuous (fun p : ℝ × (ℝ × ℝ) => HA.LS S 1 (zsix p)) :=
    continuousOn_univ.mp hLzOn
  obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
  have hInvDiff : DifferentiableOn ℂ (HA.LS S η) {s | 1 < s.re} :=
    zeroFreeAux_rows_small_LS_differentiableOn (HA := HA) (S := S) η hEuler.1
  have hInvNe : ∀ s, 1 < s.re → HA.LS S η s ≠ 0 := by
    intro s hs
    exact (zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hs).1
  have hInvOn : DifferentiableOn ℂ (fun s => (HA.LS S η s)⁻¹) {s | 1 < s.re} := by
    apply hInvDiff.inv
    intro s hs
    exact hInvNe s hs
  have hξMaps : MapsTo ξp Set.univ {s | 1 < s.re} := by
    intro p hp
    change 1 < (ξp p).re
    rw [hξre]
    have hδ : 0 < δ1 := by norm_num [δ1]
    linarith [hξ]
  have hInvOnLine : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) => (HA.LS S η (ξp p))⁻¹) Set.univ :=
    hInvOn.continuousOn.comp hξcont.continuousOn hξMaps
  have hInvLine : Continuous (fun p : ℝ × (ℝ × ℝ) => (HA.LS S η (ξp p))⁻¹) :=
    continuousOn_univ.mp hInvOnLine
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  let pmap : ℝ × (ℝ × ℝ) → Triple := fun p => ![ξp p, wp p, zp p]
  have hpmap : Continuous pmap := by fun_prop
  have hMaps : MapsTo pmap Set.univ {p | eulerNeighborhood p} := by
    intro p hp
    right
    change 998 / 1000 - 1 / 100000 < (ξp p).re ∧
      95 / 100 - 1 / 100000 < (wp p).re ∧ 16 / 100 - 1 / 100000 < (zp p).re
    refine ⟨?_, ?_, ?_⟩
    · rw [hξre]
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith [hξ]
    · rw [hwre]
      linarith [hw]
    · rw [hzre]
      linarith [hz]
  have hHCOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => HC.H U.one (pmap p)) Set.univ :=
    (hHP.2.1 U.one).continuousOn.comp hpmap.continuousOn hMaps
  have hHCline : Continuous (fun p : ℝ × (ℝ × ℝ) => HC.H U.one ![ξp p, wp p, zp p]) := by
    simpa only [pmap] using continuousOn_univ.mp hHCOn
  change Continuous (fun p : ℝ × (ℝ × ℝ) =>
    rowKernel R sd W η U HA HC U.one Z (ξp p) (wp p) (zp p))
  have hKernelEq : (fun p : ℝ × (ℝ × ℝ) =>
      rowKernel R sd W η U HA HC U.one Z (ξp p) (wp p) (zp p)) =
      fun p => mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξp p) (wp p) (zp p) *
        HA.LS S 1 (zsix p) * HA.LS S 1 (wp p) * HC.H U.one ![ξp p, wp p, zp p] /
          HA.LS S η (ξp p) := by
    funext p
    exact zeroFreeAux_rows_principalKernel_eq R sd W η U HA HC Z (ξp p) (wp p) (zp p)
  rw [hKernelEq]
  simp only [div_eq_mul_inv]
  exact (((hMellin.mul hLzline).mul hLwline).mul hHCline).mul hInvLine


end ZeroFree

end ArtinPrimitiveRoots.A2
