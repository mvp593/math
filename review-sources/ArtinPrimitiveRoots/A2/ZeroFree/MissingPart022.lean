import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart010
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart018
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart021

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

theorem zeroFreeAux_rows_sol_principal_initial_shift (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 2 ≤ Z) :
    rowContribution R sd W η U {U.one} Z =
      tripleVertical (1 + δ1) 4 (1 / 6 + δ1)
        (rowKernel R sd W η U HA HC U.one Z) := by
  let K : ℂ → ℂ → ℂ → ℂ := rowKernel R sd W η U HA HC U.one Z
  have hSwapOuter (σξ σw σz : ℝ)
      (hInt : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        K (σξ + q.1 * Complex.I) (σw + q.2.1 * Complex.I)
          (σz + q.2.2 * Complex.I)) (volume.prod (volume.prod volume))) :
      tripleVertical σξ σw σz K =
        vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => K ξ w z))) := by
    let f : ℝ → ℝ → ℝ → ℂ := fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)
    have hleft : tripleVertical σξ σw σz K =
        tripleVertical σξ σw σz (fun ξ w z => f ξ.im w.im z.im) := by
      apply zeroFreeAux_rows_tripleVertical_congr_lines
      intro tξ tw tz
      simp [f]
    have hf : Integrable (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2.1 q.2.2)
        (volume.prod (volume.prod volume)) := by
      simpa [f] using hInt
    have hmid := zeroFreeAux_rows_small_triple_swap_outer σξ σw σz f hf
    have hright :
        vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => f ξ.im w.im z.im))) =
          vertical σw (fun w => vertical σz (fun z => vertical σξ (fun ξ => K ξ w z))) := by
      apply zeroFreeAux_rows_vertical_congr σw
      intro tw
      apply zeroFreeAux_rows_vertical_congr σz
      intro tz
      apply zeroFreeAux_rows_vertical_congr σξ
      intro tξ
      simp [f]
    exact hleft.trans (hmid.trans hright)
  have hIntStart := zeroFreeAux_rows_sol_principal_right_integrable R sd W η U HA HC hEuler Z hZ
    4 2 (by norm_num [δ1]) le_rfl (by norm_num [δ1]) le_rfl
  have hIntEnd := zeroFreeAux_rows_sol_principal_right_integrable R sd W η U HA HC hEuler Z hZ
    (1 + δ1) 2 le_rfl (by norm_num [δ1]) (by norm_num [δ1]) le_rfl
  have hSwapStart := hSwapOuter 4 4 2 hIntStart
  have hSwapEnd := hSwapOuter (1 + δ1) 4 2 hIntEnd
  have hShiftXiNested :
      vertical 4 (fun w => vertical 2 (fun z => vertical 4 (fun ξ => K ξ w z))) =
        vertical 4 (fun w => vertical 2 (fun z => vertical (1 + δ1) (fun ξ => K ξ w z))) := by
    apply zeroFreeAux_rows_vertical_congr 4
    intro tw
    let w : ℂ := 4 + tw * Complex.I
    apply zeroFreeAux_rows_vertical_congr 2
    intro tz
    let z : ℂ := 2 + tz * Complex.I
    simpa [K, w, z] using
      (zeroFreeAux_rows_sol_principal_initial_xi R sd W η U HA HC hEuler Z hZ w z
        (by simp [w]) (by simp [z]))
  have hShiftXi : tripleVertical 4 4 2 K = tripleVertical (1 + δ1) 4 2 K :=
    hSwapStart.trans (hShiftXiNested.trans hSwapEnd.symm)
  have hShiftZ : tripleVertical (1 + δ1) 4 2 K =
      tripleVertical (1 + δ1) 4 (1 / 6 + δ1) K := by
    unfold tripleVertical
    apply zeroFreeAux_rows_vertical_congr (1 + δ1)
    intro tξ
    let ξ : ℂ := (1 + δ1 : ℝ) + tξ * Complex.I
    apply zeroFreeAux_rows_vertical_congr 4
    intro tw
    let w : ℂ := 4 + tw * Complex.I
    simpa [K, ξ, w] using
      (zeroFreeAux_rows_sol_principal_initial_z R sd W η U HA HC hEuler Z hZ ξ w
        (by simp [ξ]) (by norm_num [ξ, δ1]) (by simp [w]))
  simpa only [K] using
    (zeroFreeAux_rows_principal_initial_rowContribution_eq R sd W η U HA HC hEuler Z).trans
      (hShiftXi.trans hShiftZ)

theorem zeroFreeAux_rows_sol_principalRw_integrable
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z)
    (σξ : ℝ) (hξlo : 1 + δ1 ≤ σξ) (hξhi : σξ ≤ 4) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
      rowKernel R sd W η U HA HC U.one Z
        (σξ + p.1 * Complex.I) ((95 / 100 : ℝ) + p.2.1 * Complex.I)
          ((1 / 6 + δ1 : ℝ) + p.2.2 * Complex.I))
      (volume.prod (volume.prod volume)) := by
  obtain ⟨AF, Aconv, C0, Cconv, hAF, hAconv, hC0, hCconv, hconv, hbound⟩ :=
    zeroFreeAux_rows_principal_kernel_control R sd W η U HA HC hEuler
  have hmajor := zeroFreeAux_rows_small_real_majorant_integrable Aconv Cconv hAconv hCconv hconv
  let M : ℝ := C0 * Z ^ Estar σξ (95 / 100) (1 / 6 + δ1)
  let f : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    rowKernel R sd W η U HA HC U.one Z
      (σξ + p.1 * Complex.I) ((95 / 100 : ℝ) + p.2.1 * Complex.I)
        ((1 / 6 + δ1 : ℝ) + p.2.2 * Complex.I)
  have hfcont : Continuous f := zeroFreeAux_rows_sol_principal_line_continuous
    R sd W η U HA HC hEuler Z (by linarith) σξ (95 / 100) (1 / 6 + δ1) hξlo
      le_rfl (by norm_num [δ1]) (by norm_num) (by norm_num [δ1])
  have hpoint (p : ℝ × (ℝ × ℝ)) : ‖f p‖ ≤ M *
      (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ)) := by
    have hkernel := hbound Z hZ (σξ + p.1 * Complex.I)
      ((95 / 100 : ℝ) + p.2.1 * Complex.I)
        ((1 / 6 + δ1 : ℝ) + p.2.2 * Complex.I)
      (by simpa using hξlo) (by simpa using hξhi) (by simp) (by simp)
    simpa [f, M, mul_assoc] using hkernel
  have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) => M *
      (Real.exp (-((p.1 + p.2.2) ^ 2)) * (1 + |p.2.2|) ^ (-Aconv) *
        (1 + |p.2.1|) ^ (-2 : ℝ))) (volume.prod (volume.prod volume)) := by
    simpa only [smul_eq_mul] using hmajor.const_mul M
  exact hdom.mono' hfcont.aestronglyMeasurable (ae_of_all _ hpoint)

theorem zeroFreeAux_rows_sol_integrable_w_projection (f : ℝ → ℝ → ℝ → ℂ)
    (hf : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume))) :
    Integrable (fun p : ℝ × ℝ => ∫ tw : ℝ, f p.1 tw p.2) (volume.prod volume) := by
  have hId : MeasurePreserving (id : ℝ → ℝ) (volume : Measure ℝ) volume :=
    ⟨measurable_id, by simp⟩
  have hperm : MeasurePreserving
      (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.2, p.1.2)))
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) := by
    exact (hId.prod (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))).comp
      (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume)
  have hRearranged : Integrable (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.2 p.1.2)
      ((volume.prod volume).prod volume) :=
    hperm.integrable_comp_of_integrable hf
  exact hRearranged.integral_prod_left

theorem zeroFreeAux_rows_sol_principal_w_integrated
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 2 ≤ Z) :
    rowContribution R sd W η U {U.one} Z =
      principalRw R sd W η U HA HC Z +
        vertical (1 + δ1) (fun ξ => vertical (1 / 6 + δ1) (fun z =>
          mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 z *
            HA.LS S 1 (6 * z) * HA.RS S * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ)) := by
  let σξ : ℝ := 1 + δ1
  let σz : ℝ := 1 / 6 + δ1
  let c : ℂ := 1 / (2 * Real.pi)
  let K : ℂ → ℂ → ℂ → ℂ := rowKernel R sd W η U HA HC U.one Z
  let Q : ℂ → ℂ → ℂ := fun ξ z =>
    mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ 1 z *
      HA.LS S 1 (6 * z) * HA.RS S * HC.H U.one ![ξ, 1, z] / HA.LS S η ξ
  let J : ℝ → (ℝ × ℝ) → ℂ := fun σw p =>
    vertical σw (fun w => K (σξ + p.1 * Complex.I) w (σz + p.2 * Complex.I))
  have hJInt (σw : ℝ)
      (hInt : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        K (σξ + p.1 * Complex.I) (σw + p.2.1 * Complex.I)
          (σz + p.2.2 * Complex.I)) (volume.prod (volume.prod volume))) :
      Integrable (J σw) (volume.prod volume) := by
    have hraw := zeroFreeAux_rows_sol_integrable_w_projection (fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)) hInt
    simpa only [J, vertical, c] using hraw.const_mul c
  have hInt4 : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      K (σξ + p.1 * Complex.I) (4 + p.2.1 * Complex.I)
        (σz + p.2.2 * Complex.I)) (volume.prod (volume.prod volume)) := by
    exact zeroFreeAux_rows_sol_principal_right_integrable R sd W η U HA HC hEuler Z hZ
      σξ σz le_rfl (by norm_num [σξ, δ1]) le_rfl (by norm_num [σz, δ1])
  have hInt95 : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      K (σξ + p.1 * Complex.I) ((95 / 100 : ℝ) + p.2.1 * Complex.I)
        (σz + p.2.2 * Complex.I)) (volume.prod (volume.prod volume)) := by
    exact zeroFreeAux_rows_sol_principalRw_integrable R sd W η U HA HC hEuler Z hZ
      σξ le_rfl (by norm_num [σξ, δ1])
  have hJ4 := hJInt 4 hInt4
  have hJ95 := hJInt (95 / 100) hInt95
  have hResidue (p : ℝ × ℝ) :
      J 4 p = J (95 / 100) p + Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I) := by
    exact zeroFreeAux_rows_sol_principal_w_residue R sd W η U HA HC hEuler Z hZ
      (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)
      (by simp [σξ]) (by norm_num [σξ, δ1]) (by simp [σz])
  have hQInt : Integrable (fun p : ℝ × ℝ =>
      Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)) (volume.prod volume) := by
    apply (hJ4.sub hJ95).congr
    exact ae_of_all _ fun p => by
      change J 4 p - J (95 / 100) p = Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)
      rw [hResidue]
      ring
  have hTriple (σw : ℝ)
      (hInt : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        K (σξ + p.1 * Complex.I) (σw + p.2.1 * Complex.I)
          (σz + p.2.2 * Complex.I)) (volume.prod (volume.prod volume))) :
      tripleVertical σξ σw σz K =
        c * c * MeasureTheory.integral (volume.prod volume) (J σw) := by
    let f : ℝ → ℝ → ℝ → ℂ := fun tξ tw tz =>
      K (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)
    have hf : Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
        (volume.prod (volume.prod volume)) := hInt
    have hleft : tripleVertical σξ σw σz K =
        c * (c * (c * (∫ tξ : ℝ, ∫ tw : ℝ, ∫ tz : ℝ, f tξ tw tz))) := by
      simp only [tripleVertical, vertical, integral_const_mul]
      rfl
    have hright : c * c * MeasureTheory.integral (volume.prod volume) (J σw) =
        c * (c * (c * (∫ tξ : ℝ, ∫ tz : ℝ, ∫ tw : ℝ, f tξ tw tz))) := by
      change c * c * (∫ p : ℝ × ℝ, c * (∫ tw : ℝ, f p.1 tw p.2)
        ∂(volume.prod volume)) = _
      rw [integral_const_mul,
        integral_prod _ (zeroFreeAux_rows_sol_integrable_w_projection f hf)]
      ring
    calc
      tripleVertical σξ σw σz K =
          c * (c * (c * (∫ tξ : ℝ, ∫ tw : ℝ, ∫ tz : ℝ, f tξ tw tz))) := hleft
      _ = c * (c * (c * (∫ tξ : ℝ, ∫ tz : ℝ, ∫ tw : ℝ, f tξ tw tz))) :=
        congrArg (fun q : ℂ => c * (c * (c * q))) (zeroFreeAux_rows_small_raw_swap_wz_outer f hf)
      _ = c * c * MeasureTheory.integral (volume.prod volume) (J σw) := hright.symm
  have hDoubleQ :
      vertical σξ (fun ξ => vertical σz (fun z => Q ξ z)) =
        c * c * MeasureTheory.integral (volume.prod volume)
          (fun p : ℝ × ℝ => Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)) := by
    simp only [vertical, integral_const_mul]
    rw [integral_prod _ hQInt]
    change c * (c * _) = c * c * _
    ring
  have hAdd : MeasureTheory.integral (volume.prod volume) (J 4) =
      MeasureTheory.integral (volume.prod volume) (J (95 / 100)) +
        MeasureTheory.integral (volume.prod volume)
          (fun p : ℝ × ℝ => Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)) := by
    calc
      _ = MeasureTheory.integral (volume.prod volume)
          (fun p : ℝ × ℝ => J (95 / 100) p +
            Q (σξ + p.1 * Complex.I) (σz + p.2 * Complex.I)) :=
        integral_congr_ae (ae_of_all _ hResidue)
      _ = _ := integral_add hJ95 hQInt
  have hAssemble : tripleVertical σξ 4 σz K =
      tripleVertical σξ (95 / 100) σz K +
        vertical σξ (fun ξ => vertical σz (fun z => Q ξ z)) := by
    rw [hTriple 4 hInt4, hTriple (95 / 100) hInt95, hDoubleQ, hAdd, mul_add]
  simpa only [σξ, σz, K, Q, principalRw] using
    (zeroFreeAux_rows_sol_principal_initial_shift R sd W η U HA HC hEuler Z hZ).trans hAssemble


end ZeroFree

end ArtinPrimitiveRoots.A2
