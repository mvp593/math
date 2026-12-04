import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart005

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

theorem zeroFreeAux_rows_tripleVertical_congr_lines
    (σξ σw σz : ℝ) (f g : ℂ → ℂ → ℂ → ℂ)
    (h : ∀ tξ tw tz : ℝ,
      f (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I) =
        g (σξ + tξ * Complex.I) (σw + tw * Complex.I) (σz + tz * Complex.I)) :
    tripleVertical σξ σw σz f = tripleVertical σξ σw σz g := by
  unfold tripleVertical
  apply zeroFreeAux_rows_vertical_congr
  intro tξ
  apply zeroFreeAux_rows_vertical_congr
  intro tw
  apply zeroFreeAux_rows_vertical_congr
  intro tz
  exact h tξ tw tz

theorem zeroFreeAux_rows_far_qpower_bound (T q ε : ℝ) (hT : 1 ≤ T)
    (hqT : T ≤ q) (hqU : q < 2 * T) (hε : 0 < ε) :
    q ^ (-(350000 : ℝ)) * q ^ ε ≤ 2 ^ ε * T ^ (-(350000 : ℝ) + ε) := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hqpos : 0 < q := by linarith [hTpos, hqT]
  have hbase : T ^ (350000 : ℝ) ≤ q ^ (350000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hqT (by norm_num)
  have hTpowpos : 0 < T ^ (350000 : ℝ) := Real.rpow_pos_of_pos hTpos _
  have hqpowpos : 0 < q ^ (350000 : ℝ) := Real.rpow_pos_of_pos hqpos _
  have hinv : (q ^ (350000 : ℝ))⁻¹ ≤ (T ^ (350000 : ℝ))⁻¹ :=
    (inv_le_inv₀ hqpowpos hTpowpos).2 hbase
  have hqneg : q ^ (-(350000 : ℝ)) = (q ^ (350000 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hqpos.le]
  have hTneg : T ^ (-(350000 : ℝ)) = (T ^ (350000 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hTpos.le]
  have hneg : q ^ (-(350000 : ℝ)) ≤ T ^ (-(350000 : ℝ)) := by
    rw [hqneg, hTneg]
    exact hinv
  have hεpow : q ^ ε ≤ (2 * T) ^ ε :=
    Real.rpow_le_rpow (by positivity) hqU.le hε.le
  have hprod : (2 * T) ^ ε = 2 ^ ε * T ^ ε :=
    Real.mul_rpow (by norm_num) (by linarith)
  calc
    q ^ (-(350000 : ℝ)) * q ^ ε ≤ T ^ (-(350000 : ℝ)) * (2 * T) ^ ε :=
      mul_le_mul hneg hεpow (Real.rpow_nonneg hqpos.le _) (Real.rpow_nonneg (by linarith) _)
    _ = T ^ (-(350000 : ℝ)) * (2 ^ ε * T ^ ε) := by rw [hprod]
    _ = 2 ^ ε * (T ^ (-(350000 : ℝ)) * T ^ ε) := by ring
    _ = 2 ^ ε * T ^ (-(350000 : ℝ) + ε) := by rw [← Real.rpow_add hTpos]

theorem zeroFreeAux_rows_initial_rowContribution_eq (hEuler : EulerHypotheses R η)
    (Z : ℝ) (rows : Finset U.U) :
    rowContribution R sd W η U rows Z =
      tripleVertical 4 4 2 (fun ξ w z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) := by
  apply zeroFreeAux_rows_tripleVertical_congr_lines
  intro tξ tw tz
  let ξ : ℂ := 4 + tξ * Complex.I
  let w : ℂ := 4 + tw * Complex.I
  let z : ℂ := 2 + tz * Complex.I
  have hinit : initialRegion ξ w z := by
    norm_num [initialRegion, ξ, w, z]
  have hrow (u : U.U) (hu : u ∈ rows) :
      rowKernel R sd W η U HA HC u Z ξ w z =
        mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
          ((U.q u : ℂ) ^ (-z) * calF R η U u ξ w z) := by
    have hEulerRow := (prop_euler_product R η U HC HA hEuler).2.1 u ξ w z hinit
    unfold rowKernel
    rw [hEulerRow]
    unfold rowTwist
    ring_nf
  have hsum :
      (∑ u ∈ rows, rowKernel R sd W η U HA HC u Z ξ w z) =
        mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
          ∑ u ∈ rows, (U.q u : ℂ) ^ (-z) * calF R η U u ξ w z := by
    calc
      _ = ∑ u ∈ rows, (mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
          ((U.q u : ℂ) ^ (-z) * calF R η U u ξ w z)) :=
            Finset.sum_congr rfl (fun u hu => hrow u hu)
      _ = _ := by rw [Finset.mul_sum]
  exact hsum.symm

theorem zeroFreeAux_rows_small_LS_differentiable (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) (hχne : χ ≠ 1) :
    Differentiable ℂ (HA.LS S χ) := by
  obtain ⟨L, hL⟩ := HA.2.2.1 χ hχ hχne
  have hcomplete : Differentiable ℂ (HA.L χ) := by
    change Differentiable ℂ (HA.1.1 χ)
    rw [← hL]
    exact L.differentiable
  have hfactor : Differentiable ℂ (fun s : ℂ =>
      ∏ v ∈ S.Sf, (1 - χ.primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) := by
    refine Differentiable.fun_finsetProd ?_
    intro v hv
    have hn : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt
        (NumberField.HeightOneSpectrum.one_lt_absNorm v)))
    have hpow : Differentiable ℂ (fun s : ℂ =>
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
      intro s
      exact (differentiable_id.neg s).const_cpow (Or.inl hn)
    exact (differentiable_const (1 : ℂ)).sub
      ((differentiable_const (χ.primeValue v)).mul hpow)
  change Differentiable ℂ (HA.L χ * fun s : ℂ =>
    ∏ v ∈ S.Sf, (1 - χ.primeValue v *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)))
  exact hcomplete.mul hfactor

theorem zeroFreeAux_rows_small_LS_differentiableOn (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) :
    DifferentiableOn ℂ (HA.LS S χ) {s | 1 < s.re} := by
  by_cases hχne : χ = 1
  · subst χ
    exact zeroFreeAux_rows_LS_trivial_differentiableOn HA S
  · exact (zeroFreeAux_rows_small_LS_differentiable (HA := HA) (S := S) χ hχ hχne).differentiableOn

theorem zeroFreeAux_rows_small_kernel_differentiableOn_xi
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 0 < Z)
    (u : U.U) (w z : ℂ)
    (hw : 3 / 1000 - 1 / 100000 < w.re)
    (hz : 4 / 10 - 1 / 100000 < z.re) :
    DifferentiableOn ℂ (fun ξ => rowKernel R sd W η U HA HC u Z ξ w z)
      {ξ | 1 + δ1 ≤ ξ.re ∧ ξ.re ≤ 4} := by
  let strip : Set ℂ := {ξ | 1 + δ1 ≤ ξ.re ∧ ξ.re ≤ 4}
  obtain ⟨hMdiff, _, _, _, _⟩ := (po_weights_exist R sd).2 W
  have hMellin : Differentiable ℂ
      (fun ξ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) := by
    unfold mellinWeight
    have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
    have hZexp : Differentiable ℂ (fun ξ : ℂ => ξ + z - 1) := by fun_prop
    have hZpow : Differentiable ℂ (fun ξ : ℂ => (Z : ℂ) ^ (ξ + z - 1)) := by
      intro ξ
      exact (hZexp ξ).const_cpow (Or.inl hZbase)
    have hX : Differentiable ℂ (fun _ξ : ℂ =>
        ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)) := differentiable_const _
    have hY : Differentiable ℂ (fun _ξ : ℂ =>
        ((Z ^ b : ℝ) : ℂ) ^ (w - 1)) := differentiable_const _
    have hG : Differentiable ℂ (fun ξ : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) := by
      fun_prop
    have hM : Differentiable ℂ (fun _ξ : ℂ => weightM R sd W z) := differentiable_const _
    have hW : Differentiable ℂ (fun _ξ : ℂ => weightW1hat W w) := differentiable_const _
    have h₁ := hX.mul hZpow
    have h₂ := h₁.mul hY
    have h₃ := h₂.mul hG
    have h₄ := h₃.mul hM
    exact h₄.mul hW
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  let pmap : ℂ → Triple := fun ξ => ![ξ, w, z]
  have hpmap : Differentiable ℂ pmap := by
    intro ξ
    apply differentiableAt_pi.2
    intro j
    fin_cases j <;> simp [pmap] <;> fun_prop
  have hMaps : MapsTo pmap strip {p | eulerNeighborhood p} := by
    intro ξ hξ
    left
    change (998 / 1000 - 1 / 100000 < ξ.re ∧
      3 / 1000 - 1 / 100000 < w.re ∧ 4 / 10 - 1 / 100000 < z.re)
    refine ⟨?_, hw, hz⟩
    · exact lt_of_lt_of_le (by norm_num [δ1]) hξ.1
  have hHC : DifferentiableOn ℂ (fun ξ => HC.H u ![ξ, w, z]) strip := by
    exact (hHP.2.1 u).comp hpmap.differentiableOn hMaps
  have htw : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have htwfin : IsOfFinOrder (rowTwist η U u) := by
    rw [htw]
    exact U.omega_finiteOrder u
  obtain ⟨f, hf⟩ := U.omega_primitive u
  have htwprim : IsPrimitiveConductor (rowTwist η U u) f := by
    rw [htw]
    exact hf
  have hLdiff := zeroFreeAux_rows_small_LS_differentiableOn (HA := HA) (S := S)
    (rowTwist η U u) htwfin
  have hLdiff' : DifferentiableOn ℂ (HA.LS S (rowTwist η U u)) strip := by
    apply hLdiff.mono
    intro ξ hξ
    change 1 < ξ.re
    have hδ : 0 < δ1 := by norm_num [δ1]
    linarith [hξ.1]
  have hLne : ∀ ξ ∈ strip, HA.LS S (rowTwist η U u) ξ ≠ 0 := by
    intro ξ hξ
    have hξone : 1 < ξ.re := by
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith [hξ.1]
    exact (zeroFreeAux_rows_LS_inverse_bound HA S (rowTwist η U u) htwfin f htwprim hξone).1
  have hInv : DifferentiableOn ℂ
      (fun ξ => (HA.LS S (rowTwist η U u) ξ)⁻¹) strip := by
    exact hLdiff'.inv hLne
  have hLz : Differentiable ℂ (fun _ξ : ℂ => HA.LS S 1 (6 * z)) :=
    differentiable_const _
  have hK : Differentiable ℂ (fun _ξ : ℂ => HA.LS S (U.kummer u) w) :=
    differentiable_const _
  have hq : Differentiable ℂ (fun _ξ : ℂ => (U.q u : ℂ) ^ (-z)) :=
    differentiable_const _
  unfold rowKernel
  change DifferentiableOn ℂ (fun ξ =>
      (mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
        HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ, w, z]) /
          HA.LS S (rowTwist η U u) ξ) strip
  simp only [div_eq_mul_inv]
  have hMellinOn : DifferentiableOn ℂ
      (fun ξ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) strip :=
    hMellin.differentiableOn
  have hqOn : DifferentiableOn ℂ (fun ξ => (U.q u : ℂ) ^ (-z)) strip :=
    hq.differentiableOn
  have hLzOn : DifferentiableOn ℂ (fun ξ => HA.LS S 1 (6 * z)) strip :=
    hLz.differentiableOn
  have hKOn : DifferentiableOn ℂ (fun ξ => HA.LS S (U.kummer u) w) strip :=
    hK.differentiableOn
  have hprod₁ : DifferentiableOn ℂ
      (fun ξ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z)) strip :=
    hMellinOn.mul hqOn
  have hprod₂ : DifferentiableOn ℂ
      (fun ξ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
        HA.LS S 1 (6 * z)) strip := hprod₁.mul hLzOn
  have hprod₃ : DifferentiableOn ℂ
      (fun ξ => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
        HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w) strip := hprod₂.mul hKOn
  have hprod₄ := hprod₃.mul hHC
  exact hprod₄.mul hInv


end ZeroFree

end ArtinPrimitiveRoots.A2
