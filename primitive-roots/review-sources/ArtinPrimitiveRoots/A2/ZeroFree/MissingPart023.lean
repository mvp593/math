import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart017
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart019
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart022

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

theorem zeroFreeAux_rows_sol_principal_w_residue_integrable
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z)
    (σξ : ℝ) (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4) :
    Integrable (fun p : ℝ × ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z
        (σξ + p.1 * Complex.I) 1 ((1 / 6 + δ1 : ℝ) + p.2 * Complex.I) *
      HA.LS S 1 (6 * ((1 / 6 + δ1 : ℝ) + p.2 * Complex.I)) * HA.RS S *
      HC.H U.one ![σξ + p.1 * Complex.I, 1,
        (1 / 6 + δ1 : ℝ) + p.2 * Complex.I] /
      HA.LS S η (σξ + p.1 * Complex.I)) (volume.prod volume) := by
  let σz : ℝ := 1 / 6 + δ1
  let c : ℂ := 1 / (2 * Real.pi)
  let K : ℂ → ℂ → ℂ → ℂ := rowKernel R sd W η U HA HC U.one Z
  let J : ℝ → (ℝ × ℝ) → ℂ := fun σw p =>
    vertical σw (fun w => K (σξ + p.1 * Complex.I) w (σz + p.2 * Complex.I))
  have hInt4 := zeroFreeAux_rows_sol_principal_right_integrable R sd W η U HA HC hEuler Z hZ
    σξ σz hξlo hξhi le_rfl (by norm_num [σz, δ1])
  have hInt95 := zeroFreeAux_rows_sol_principalRw_integrable R sd W η U HA HC hEuler Z hZ
    σξ hξlo hξhi
  have hJ4 : Integrable (J 4) (volume.prod volume) := by
    have hraw := zeroFreeAux_rows_sol_integrable_w_projection (fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (4 + tw * Complex.I) (σz + tz * Complex.I)) hInt4
    simpa only [J, vertical, c, Complex.ofReal_ofNat] using hraw.const_mul c
  have hJ95 : Integrable (J (95 / 100)) (volume.prod volume) := by
    have hraw := zeroFreeAux_rows_sol_integrable_w_projection (fun tξ tw tz =>
      K (σξ + tξ * Complex.I) ((95 / 100 : ℝ) + tw * Complex.I)
        (σz + tz * Complex.I)) hInt95
    simpa only [J, vertical, c] using hraw.const_mul c
  apply (hJ4.sub hJ95).congr
  exact ae_of_all _ fun p => by
    change J 4 p - J (95 / 100) p = _
    have hResidue := zeroFreeAux_rows_sol_principal_w_residue R sd W η U HA HC hEuler Z hZ
      (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)
      (by simpa using hξlo) (by simpa using hξhi) (by simp [σz])
    change J 4 p = J (95 / 100) p + _ at hResidue
    rw [hResidue]
    ring

theorem zeroFreeAux_rows_sol_principal_z_residue_integrable
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z)
    (σξ : ℝ) (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4) :
    Integrable (fun t : ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z (σξ + t * Complex.I) 1 (1 / 6) *
        (HA.RS S ^ 2 / 6) * HC.H U.one ![σξ + t * Complex.I, 1, 1 / 6] /
          HA.LS S η (σξ + t * Complex.I)) := by
  have hZpos : 0 < Z := by linarith
  have hσ : 1 < σξ := by
    have hδ : 0 < δ1 := by norm_num [δ1]
    linarith
  let ξline : ℝ → ℂ := fun t => (σξ : ℂ) + t * Complex.I
  let Ares : ℂ := HA.RS S ^ 2 / 6
  let f : ℝ → ℂ := fun t =>
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6) *
      Ares * HC.H U.one ![ξline t, 1, 1 / 6] / HA.LS S η (ξline t)
  have hξre (t : ℝ) : (ξline t).re = σξ := by simp [ξline]
  have hξcont : Continuous ξline := by fun_prop
  have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  have hMellinCont : Continuous (fun t : ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6)) := by
    have hEq : (fun t : ℝ =>
        mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6)) =
        fun t => (Z : ℂ) ^ ((a : ℂ) / 2 + ξline t - 1 + (h0 : ℂ) * (1 / 6)) *
          Complex.exp ((ξline t + 1 / 6 - 1) ^ 2) *
            weightM R sd W (1 / 6) * weightW1hat W 1 := by
      funext t
      exact zeroFreeAux_rows_sol_mellin_w_one R sd W Z hZpos (ξline t) (1 / 6)
    rw [hEq]
    have hExp : Continuous (fun t : ℝ =>
        (a : ℂ) / 2 + ξline t - 1 + (h0 : ℂ) * (1 / 6)) := by fun_prop
    have hPow : Continuous (fun t : ℝ =>
        (Z : ℂ) ^ ((a : ℂ) / 2 + ξline t - 1 + (h0 : ℂ) * (1 / 6))) :=
      hExp.const_cpow (Or.inl hZbase)
    have hG : Continuous (fun t : ℝ => Complex.exp ((ξline t + 1 / 6 - 1) ^ 2)) := by
      fun_prop
    exact ((hPow.mul hG).mul continuous_const).mul continuous_const
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  let pmap : ℝ → Triple := fun t => ![ξline t, 1, 1 / 6]
  have hpmap : Continuous pmap := by fun_prop
  have hMaps : MapsTo pmap Set.univ {p | eulerNeighborhood p} := by
    intro t ht
    right
    change 998 / 1000 - 1 / 100000 < (ξline t).re ∧
      95 / 100 - 1 / 100000 < (1 : ℂ).re ∧
      16 / 100 - 1 / 100000 < (1 / 6 : ℂ).re
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [hξre]
    linarith
  have hHOn : ContinuousOn (fun t : ℝ => HC.H U.one (pmap t)) Set.univ :=
    (hHP.2.1 U.one).continuousOn.comp hpmap.continuousOn hMaps
  have hHCont : Continuous (fun t : ℝ => HC.H U.one ![ξline t, 1, 1 / 6]) := by
    simpa only [pmap] using continuousOn_univ.mp hHOn
  obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
  have hInvDiff : DifferentiableOn ℂ (HA.LS S η) {s | 1 < s.re} :=
    zeroFreeAux_rows_small_LS_differentiableOn (HA := HA) (S := S) η hEuler.1
  have hInvOn : DifferentiableOn ℂ (fun s => (HA.LS S η s)⁻¹) {s | 1 < s.re} := by
    apply hInvDiff.inv
    intro s hs
    exact (zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hs).1
  have hξMaps : MapsTo ξline Set.univ {s | 1 < s.re} := by
    intro t ht
    change 1 < (ξline t).re
    rw [hξre]
    exact hσ
  have hInvOnLine : ContinuousOn (fun t : ℝ => (HA.LS S η (ξline t))⁻¹) Set.univ :=
    hInvOn.continuousOn.comp hξcont.continuousOn hξMaps
  have hInvCont : Continuous (fun t : ℝ => (HA.LS S η (ξline t))⁻¹) :=
    continuousOn_univ.mp hInvOnLine
  have hfcont : Continuous f := by
    change Continuous (fun t : ℝ =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6) *
        Ares * HC.H U.one ![ξline t, 1, 1 / 6] / HA.LS S η (ξline t))
    simp only [div_eq_mul_inv]
    exact (((hMellinCont.mul continuous_const).mul hHCont).mul hInvCont)
  obtain ⟨Cht, hCht, hheight⟩ := zf_height_decay R sd W
    σξ σξ 1 1 (1 / 6) (1 / 6) 1 le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  obtain ⟨CH, hCH, hHbound⟩ := hHP.2.2.2 (1 : ℝ) (by norm_num)
  let Cinv : ℝ := (NumberField.dedekindZeta F (σξ : ℂ)).re * 2 ^ S.Sf.card
  have hCinv : 0 ≤ Cinv := by
    dsimp [Cinv]
    exact mul_nonneg (zeroFreeAux_rows_small_dedekindZeta_real_nonneg (F := F) σξ hσ) (by positivity)
  have hMellinBound (t : ℝ) :
      ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6)‖ ≤
        (Z ^ Estar σξ 1 (1 / 6) * Cht) * Real.exp (-t ^ 2) := by
    rw [zeroFreeAux_rows_mellinWeight_norm R sd W Z hZpos]
    have hh := hheight (ξline t) (1 : ℂ) (1 / 6 : ℂ)
      (by simp [ξline]) (by simp [ξline]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hh' : ‖Complex.exp ((ξline t + 1 / 6 - 1) ^ 2) *
        weightM R sd W (1 / 6) * weightW1hat W 1‖ ≤ Cht * Real.exp (-t ^ 2) := by
      simpa [ξline] using hh
    simpa [ξline, mul_assoc] using mul_le_mul_of_nonneg_left hh'
      (Real.rpow_nonneg hZpos.le (Estar σξ 1 (1 / 6)))
  have hHline (t : ℝ) : ‖HC.H U.one ![ξline t, 1, 1 / 6]‖ ≤ CH := by
    have hp : eulerNeighborhood (pmap t) := hMaps (mem_univ t)
    simpa [pmap, U.q_one] using hHbound U.one (pmap t) hp
  have hInvline (t : ℝ) : ‖(HA.LS S η (ξline t))⁻¹‖ ≤ Cinv := by
    have hs : 1 < (ξline t).re := by rw [hξre]; exact hσ
    obtain ⟨_, hrecip⟩ := zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη hs
    rw [hξre] at hrecip
    simpa only [Cinv] using hrecip
  let B : ℝ := Z ^ Estar σξ 1 (1 / 6) * Cht * ‖Ares‖ * CH * Cinv
  have hpoint (t : ℝ) : ‖f t‖ ≤ B * Real.exp (-t ^ 2) := by
    have hm := hMellinBound t
    have hH := hHline t
    have hi := hInvline t
    calc
      ‖f t‖ = ‖mellinWeight R sd W (Z ^ a) (Z ^ b) Z (ξline t) 1 (1 / 6)‖ *
          ‖Ares‖ * ‖HC.H U.one ![ξline t, 1, 1 / 6]‖ * ‖(HA.LS S η (ξline t))⁻¹‖ := by
        simp only [f, div_eq_mul_inv, norm_mul]
      _ ≤ ((Z ^ Estar σξ 1 (1 / 6) * Cht) * Real.exp (-t ^ 2)) * ‖Ares‖ * CH * Cinv := by
        gcongr
      _ = B * Real.exp (-t ^ 2) := by dsimp [B]; ring
  have hGauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num : 0 < (1 : ℝ)))
  have hdom : Integrable (fun t : ℝ => B * Real.exp (-t ^ 2)) := hGauss.const_mul B
  exact hdom.mono' hfcont.aestronglyMeasurable (ae_of_all _ hpoint)

theorem zeroFreeAux_rows_sol_principal_z_integrated
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z) :
    rowContribution R sd W η U {U.one} Z =
      principalRw R sd W η U HA HC Z + principalRz R sd W η U HA HC Z +
        vertical (1 + δ1) (fun ξ =>
          mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 (1 / 6) *
            (HA.RS S ^ 2 / 6) * HC.H U.one ![ξ, 1, 1 / 6] / HA.LS S η ξ) := by
  let σξ : ℝ := 1 + δ1
  let σhi : ℝ := 1 / 6 + δ1
  let σlo : ℝ := 16 / 100
  let c : ℂ := 1 / (2 * Real.pi)
  let Q : ℂ → ℂ → ℂ := fun ξ z =>
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 z *
      HA.LS S 1 (6 * z) * HA.RS S * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ
  let Q0 : ℂ → ℂ → ℂ := fun ξ z =>
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 z *
      HA.LS S 1 (6 * z) * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ
  let P : ℂ → ℂ := fun ξ =>
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 (1 / 6) *
      (HA.RS S ^ 2 / 6) * HC.H U.one ![ξ, 1, 1 / 6] / HA.LS S η ξ
  let J : ℝ → ℝ → ℂ := fun σz t =>
    vertical σz (fun z => Q (σξ + t * Complex.I) z)
  have hIntQ : Integrable (fun p : ℝ × ℝ =>
      Q (σξ + p.1 * Complex.I) (σhi + p.2 * Complex.I)) (volume.prod volume) := by
    exact zeroFreeAux_rows_sol_principal_w_residue_integrable R sd W η U HA HC hEuler Z hZ
      σξ le_rfl (by norm_num [σξ, δ1])
  have hJhi : Integrable (J σhi) := by
    simpa only [J, vertical, c] using hIntQ.integral_prod_left.const_mul c
  have hP : Integrable (fun t : ℝ => P (σξ + t * Complex.I)) := by
    exact zeroFreeAux_rows_sol_principal_z_residue_integrable R sd W η U HA HC hEuler Z hZ
      σξ le_rfl (by norm_num [σξ, δ1])
  have hShift (t : ℝ) : J σhi t = J σlo t + P (σξ + t * Complex.I) := by
    let ξ : ℂ := σξ + t * Complex.I
    have hQFactor : Q ξ = fun z => HA.RS S * Q0 ξ z := by
      funext z
      dsimp [Q, Q0]
      ring
    have hResidue := zeroFreeAux_rows_sol_principal_z_residue R sd W η U HA HC hEuler Z hZ ξ
      (by simp [ξ, σξ]) (by norm_num [ξ, σξ, δ1])
    change vertical σhi (Q0 ξ) = vertical σlo (Q0 ξ) +
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 (1 / 6) *
        (HA.RS S / 6) * HC.H U.one ![ξ, 1, 1 / 6] / HA.LS S η ξ at hResidue
    change vertical σhi (Q ξ) = vertical σlo (Q ξ) + P ξ
    rw [hQFactor, zeroFreeAux_rows_vertical_const_mul, zeroFreeAux_rows_vertical_const_mul, hResidue, mul_add]
    congr 1
    dsimp [P]
    ring
  have hJlo : Integrable (J σlo) := by
    apply (hJhi.sub hP).congr
    exact ae_of_all _ fun t => by
      change J σhi t - P (σξ + t * Complex.I) = J σlo t
      rw [hShift]
      ring
  have hSplit :
      vertical σξ (fun ξ => vertical σhi (fun z => Q ξ z)) =
        vertical σξ (fun ξ => vertical σlo (fun z => Q ξ z)) + vertical σξ P := by
    have hAdd : (∫ t : ℝ, J σhi t) =
        (∫ t : ℝ, J σlo t) + ∫ t : ℝ, P (σξ + t * Complex.I) := by
      calc
        _ = ∫ t : ℝ, J σlo t + P (σξ + t * Complex.I) :=
          integral_congr_ae (ae_of_all _ hShift)
        _ = _ := integral_add hJlo hP
    change c * (∫ t : ℝ, J σhi t) =
      c * (∫ t : ℝ, J σlo t) + c * ∫ t : ℝ, P (σξ + t * Complex.I)
    rw [hAdd, mul_add]
  let F0 : ℂ → ℂ → ℂ := fun ξ z =>
    (Z : ℂ) ^ ((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z) *
      Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z *
        HA.LS S 1 (6 * z) * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ
  have hQEq : Q = fun ξ z => (HA.RS S * weightW1hat W 1) * F0 ξ z := by
    funext ξ z
    dsimp [Q]
    rw [zeroFreeAux_rows_sol_mellin_w_one R sd W Z (by linarith : 0 < Z)]
    dsimp [F0]
    ring
  have hRzEq :
      vertical σξ (fun ξ => vertical σlo (fun z => Q ξ z)) =
        principalRz R sd W η U HA HC Z := by
    rw [hQEq, zeroFreeAux_rows_doubleVertical_const_mul]
    rfl
  have hW := zeroFreeAux_rows_sol_principal_w_integrated R sd W η U HA HC hEuler Z hZ
  change rowContribution R sd W η U {U.one} Z =
    principalRw R sd W η U HA HC Z +
      vertical σξ (fun ξ => vertical σhi (fun z => Q ξ z)) at hW
  rw [hSplit, hRzEq] at hW
  simpa only [P, σξ, add_assoc] using hW


end ZeroFree

end ArtinPrimitiveRoots.A2
