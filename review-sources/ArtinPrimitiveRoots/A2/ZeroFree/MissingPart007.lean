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

theorem zeroFreeAux_rows_small_kernel_differentiableOn_z
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 0 < Z)
    (u : U.U) (ξ w : ℂ)
    (hξ : 998 / 1000 - 1 / 100000 < ξ.re)
    (hw : 3 / 1000 - 1 / 100000 < w.re) :
    DifferentiableOn ℂ (fun z => rowKernel R sd W η U HA HC u Z ξ w z)
      {z | 4 / 10 ≤ z.re ∧ z.re ≤ 2} := by
  let strip : Set ℂ := {z | 4 / 10 ≤ z.re ∧ z.re ≤ 2}
  obtain ⟨hMdiff, _, _, _, _⟩ := (po_weights_exist R sd).2 W
  have hMstrip : DifferentiableOn ℂ (weightM R sd W) strip := by
    apply hMdiff.mono
    intro z hz
    exact lt_of_lt_of_le (by norm_num) hz.1
  have hXbase : ((Z ^ a : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZ a))
  have hZbase : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hYbase : ((Z ^ b : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZ b))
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
  have hW : Differentiable ℂ (fun z : ℂ => weightW1hat W w) := differentiable_const _
  have hMellin : DifferentiableOn ℂ
      (fun z => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) strip := by
    unfold mellinWeight
    exact (((((hX.differentiableOn.mul hZpow.differentiableOn).mul
      hY.differentiableOn).mul hGauss.differentiableOn).mul hMstrip).mul
        hW.differentiableOn)
  have hqbase : (U.q u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (U.q_pos u))
  have hqpow : Differentiable ℂ (fun z : ℂ => (U.q u : ℂ) ^ (-z)) := by
    intro z
    exact (differentiable_id.neg z).const_cpow (Or.inl hqbase)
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
    left
    change (998 / 1000 - 1 / 100000 < ξ.re ∧
      3 / 1000 - 1 / 100000 < w.re ∧ 4 / 10 - 1 / 100000 < z.re)
    exact ⟨hξ, hw, lt_of_lt_of_le (by norm_num) hz.1⟩
  have hHC : DifferentiableOn ℂ (fun z => HC.H u ![ξ, w, z]) strip :=
    (hHP.2.1 u).comp hpmap.differentiableOn hMaps
  have hK : Differentiable ℂ (fun _z : ℂ => HA.LS S (U.kummer u) w) :=
    differentiable_const _
  have hInv : Differentiable ℂ (fun _z : ℂ =>
      (HA.LS S (rowTwist η U u) ξ)⁻¹) := differentiable_const _
  have hq : DifferentiableOn ℂ (fun z => (U.q u : ℂ) ^ (-z)) strip :=
    hqpow.differentiableOn
  have hK' : DifferentiableOn ℂ (fun z => HA.LS S (U.kummer u) w) strip :=
    hK.differentiableOn
  have hInv' : DifferentiableOn ℂ (fun z => (HA.LS S (rowTwist η U u) ξ)⁻¹) strip :=
    hInv.differentiableOn
  unfold rowKernel
  change DifferentiableOn ℂ
    (fun z => (mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
      HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ, w, z]) /
        HA.LS S (rowTwist η U u) ξ) strip
  simp only [div_eq_mul_inv]
  have h₁ := hMellin.mul hq
  have h₂ := h₁.mul hLz
  have h₃ := h₂.mul hK'
  have h₄ := h₃.mul hHC
  exact h₄.mul hInv'

theorem zeroFreeAux_rows_small_kernel_differentiableOn_w
    (hEuler : EulerHypotheses R η) (Z : ℝ) (hZ : 0 < Z)
    (u : U.U) (ξ z : ℂ) (hu : u ≠ U.one)
    (hξ : 998 / 1000 - 1 / 100000 < ξ.re)
    (hz : 4 / 10 - 1 / 100000 < z.re) :
    DifferentiableOn ℂ (fun w => rowKernel R sd W η U HA HC u Z ξ w z)
      {w | 3 / 1000 ≤ w.re ∧ w.re ≤ 4} := by
  let strip : Set ℂ := {w | 3 / 1000 ≤ w.re ∧ w.re ≤ 4}
  have hYbase : ((Z ^ b : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hZ b))
  have hYexp : Differentiable ℂ (fun w : ℂ => w - 1) := by fun_prop
  have hY : Differentiable ℂ (fun w : ℂ =>
      ((Z ^ b : ℝ) : ℂ) ^ (w - 1)) := by
    intro w
    exact (hYexp w).const_cpow (Or.inl hYbase)
  have hG : Differentiable ℂ (fun w : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) :=
    differentiable_const _
  have hMellin : Differentiable ℂ
      (fun w => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) := by
    obtain ⟨_, hWdiff, _, _, _⟩ := (po_weights_exist R sd).2 W
    unfold mellinWeight
    have hX : Differentiable ℂ (fun _w : ℂ =>
        ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)) := differentiable_const _
    have hZpow : Differentiable ℂ (fun _w : ℂ =>
        (Z : ℂ) ^ (ξ + z - 1)) := differentiable_const _
    have hY' : Differentiable ℂ (fun w : ℂ =>
        ((Z ^ b : ℝ) : ℂ) ^ (w - 1)) := hY
    have hG' : Differentiable ℂ (fun _w : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) :=
      differentiable_const _
    have hM : Differentiable ℂ (fun _w : ℂ => weightM R sd W z) :=
      differentiable_const _
    exact (((((hX.mul hZpow).mul hY').mul hG').mul hM).mul hWdiff)
  have hKfin : IsOfFinOrder (U.kummer u) := zeroFreeAux_rows_kummer_finiteOrder R η U hEuler u
  have hKne : U.kummer u ≠ 1 := by
    intro h
    exact hu ((U.kummer_principal_iff u).mp h)
  have hK : Differentiable ℂ (HA.LS S (U.kummer u)) :=
    zeroFreeAux_rows_small_LS_differentiable (HA := HA) (S := S)
      (U.kummer u) hKfin hKne
  have hK' : DifferentiableOn ℂ (fun w => HA.LS S (U.kummer u) w) strip :=
    hK.differentiableOn
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  let pmap : ℂ → Triple := fun w => ![ξ, w, z]
  have hpmap : Differentiable ℂ pmap := by
    intro w
    apply differentiableAt_pi.2
    intro j
    fin_cases j <;> simp [pmap] <;> fun_prop
  have hMaps : MapsTo pmap strip {p | eulerNeighborhood p} := by
    intro w hw
    left
    change (998 / 1000 - 1 / 100000 < ξ.re ∧
      3 / 1000 - 1 / 100000 < w.re ∧ 4 / 10 - 1 / 100000 < z.re)
    exact ⟨hξ, lt_of_lt_of_le (by norm_num) hw.1, hz⟩
  have hHC : DifferentiableOn ℂ (fun w => HC.H u ![ξ, w, z]) strip :=
    (hHP.2.1 u).comp hpmap.differentiableOn hMaps
  have hq : Differentiable ℂ (fun _w : ℂ => (U.q u : ℂ) ^ (-z)) :=
    differentiable_const _
  have hLz : Differentiable ℂ (fun _w : ℂ => HA.LS S 1 (6 * z)) :=
    differentiable_const _
  have hInv : Differentiable ℂ (fun _w : ℂ =>
      (HA.LS S (rowTwist η U u) ξ)⁻¹) := differentiable_const _
  unfold rowKernel
  change DifferentiableOn ℂ (fun w =>
    (mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
      HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ, w, z]) /
        HA.LS S (rowTwist η U u) ξ) strip
  simp only [div_eq_mul_inv]
  have hq' : DifferentiableOn ℂ (fun _w : ℂ => (U.q u : ℂ) ^ (-z)) strip :=
    hq.differentiableOn
  have hLz' : DifferentiableOn ℂ (fun _w : ℂ => HA.LS S 1 (6 * z)) strip :=
    hLz.differentiableOn
  have hInv' : DifferentiableOn ℂ (fun _w : ℂ =>
      (HA.LS S (rowTwist η U u) ξ)⁻¹) strip := hInv.differentiableOn
  have hMellin' : DifferentiableOn ℂ
      (fun w => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) strip :=
    hMellin.differentiableOn
  have h₁ := hMellin'.mul hq'
  have h₂ := h₁.mul hLz'
  have h₃ := h₂.mul hK'
  have h₄ := h₃.mul hHC
  exact h₄.mul hInv'

theorem zeroFreeAux_rows_small_kummer_LS_bound (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ AF C : ℝ, 0 < AF ∧ 0 < C ∧
      ∀ u, u ≠ U.one → ∀ w : ℂ, 3 / 1000 ≤ w.re → w.re ≤ 4 →
        ‖HA.LS S (U.kummer u) w‖ ≤
          C * (U.q u) ^ (1 / 2 + ε) * (1 + |w.im|) ^ AF := by
  haveI : IsTotallyComplex F := D.isTotallyComplex
  obtain ⟨AF, hAF, hconvex⟩ := zf_convexity (F := F)
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨CK, hCK, hconvex⟩ := hconvex (ε / 4) hδ
  obtain ⟨Ccond, hCcond, hcond⟩ :=
    U.kummer_twist_conductor_bound hEuler.1 hEuler.2.1
  let γ : ℝ := 1 / 2 + ε / 4
  let Cpre : ℝ := CK * Ccond ^ γ * 2 ^ AF * 2 ^ S.Sf.card
  let C : ℝ := Cpre + 1
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨AF, C, hAF, hC, ?_⟩
  intro u hu w hwlo hwhi
  have hKfin : IsOfFinOrder (U.kummer u) := zeroFreeAux_rows_kummer_finiteOrder R η U hEuler u
  have hKne : U.kummer u ≠ 1 := by
    intro h
    exact hu ((U.kummer_principal_iff u).mp h)
  obtain ⟨m, hm0, hmdvd, hmnorm⟩ := (hcond u).1
  obtain ⟨f, hf⟩ := zeroFreeAux_rows_exists_primitive_conductor
    (U.kummer u) ⟨m, hm0, hmdvd⟩
  have hfnorm : (Ideal.absNorm f : ℝ) ≤ Ccond * U.q u := by
    calc
      (Ideal.absNorm f : ℝ) ≤ Ideal.absNorm m := by
        exact_mod_cast hf.2.2 m hm0 hmdvd
      _ ≤ Ccond * U.q u := hmnorm
  obtain ⟨L, hL⟩ := HA.2.2.1 (U.kummer u) hKfin hKne
  have hconv := hconvex (U.kummer u) hKfin hKne f hf L.value
    ⟨L.differentiable, L.agrees⟩
  have hLbound : ‖HA.L (U.kummer u) w‖ ≤
      CK * (Ideal.absNorm f : ℝ) ^ γ * (2 + |w.im|) ^ AF := by
    change ‖HA.1.1 (U.kummer u) w‖ ≤ _
    rw [← hL]
    exact hconv.1 w hwlo hwhi
  have hfactor (v : FinPlace F) :
      ‖1 - (U.kummer u).primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ ≤ 2 := by
    have hn : 0 < Ideal.absNorm v.asIdeal :=
      Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hnNat : 2 ≤ Ideal.absNorm v.asIdeal := by
      have hv := NumberField.HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast hv
    have hnreal : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
    have hpow : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn)]
      rfl
    have hpowle : (Ideal.absNorm v.asIdeal : ℝ) ^ (-w.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnreal (by linarith)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(U.kummer u).primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ := norm_sub_le _ _
      _ = 1 + ‖(U.kummer u).primeValue v‖ *
          ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ := by simp [norm_mul]
      _ ≤ 2 := by
        have hprime := zeroFreeAux_rows_primeValue_norm_le_one (U.kummer u) hKfin v
        have hprodle := mul_le_one₀ hprime (norm_nonneg
          (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))) (by rw [hpow]; exact hpowle)
        linarith
  have hprod : ‖∏ v ∈ S.Sf,
      (1 - (U.kummer u).primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))‖ ≤ 2 ^ S.Sf.card := by
    calc
      _ ≤ ∏ v ∈ S.Sf, ‖1 - (U.kummer u).primeValue v *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _v ∈ S.Sf, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro v hv
          exact norm_nonneg _
        · intro v hv
          exact hfactor v
      _ = 2 ^ S.Sf.card := by simp
  have hLS : ‖HA.LS S (U.kummer u) w‖ ≤
      CK * (Ideal.absNorm f : ℝ) ^ γ * (2 + |w.im|) ^ AF * 2 ^ S.Sf.card := by
    change ‖HA.L (U.kummer u) w * ∏ v ∈ S.Sf,
      (1 - (U.kummer u).primeValue v *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hLbound hprod (norm_nonneg _) (by positivity)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hqpos := U.q_pos u
  have hfnormPow : (Ideal.absNorm f : ℝ) ^ γ ≤ (Ccond * U.q u) ^ γ :=
    Real.rpow_le_rpow (by positivity) hfnorm hγ
  have hsplit : (Ccond * U.q u) ^ γ = Ccond ^ γ * (U.q u) ^ γ :=
    Real.mul_rpow (le_of_lt hCcond) (le_of_lt hqpos)
  have himBase : 2 + |w.im| ≤ 2 * (1 + |w.im|) := by
    have := abs_nonneg w.im
    linarith
  have himPow : (2 + |w.im|) ^ AF ≤ 2 ^ AF * (1 + |w.im|) ^ AF := by
    calc
      _ ≤ (2 * (1 + |w.im|)) ^ AF := Real.rpow_le_rpow (by positivity) himBase hAF.le
      _ = 2 ^ AF * (1 + |w.im|) ^ AF := Real.mul_rpow (by norm_num) (by positivity)
  calc
    _ ≤ CK * (Ccond ^ γ * (U.q u) ^ γ) *
        (2 ^ AF * (1 + |w.im|) ^ AF) * 2 ^ S.Sf.card := by
      calc
        _ ≤ CK * (Ideal.absNorm f : ℝ) ^ γ *
            (2 + |w.im|) ^ AF * 2 ^ S.Sf.card := hLS
        _ ≤ CK * (Ccond * U.q u) ^ γ *
            (2 + |w.im|) ^ AF * 2 ^ S.Sf.card := by gcongr
        _ ≤ CK * (Ccond ^ γ * (U.q u) ^ γ) *
            (2 ^ AF * (1 + |w.im|) ^ AF) * 2 ^ S.Sf.card := by
          rw [hsplit]
          gcongr
    _ = Cpre * (U.q u) ^ γ * (1 + |w.im|) ^ AF := by
      dsimp [Cpre]
      ring
    _ ≤ C * (U.q u) ^ γ * (1 + |w.im|) ^ AF := by
      have hrest : 0 ≤ (U.q u) ^ γ * (1 + |w.im|) ^ AF := by positivity
      have hCprele : Cpre ≤ C := by dsimp [C]; linarith
      calc
        _ = Cpre * ((U.q u) ^ γ * (1 + |w.im|) ^ AF) := by ring
        _ ≤ C * ((U.q u) ^ γ * (1 + |w.im|) ^ AF) :=
          mul_le_mul_of_nonneg_right hCprele hrest
        _ = _ := by ring
    _ ≤ C * (U.q u) ^ (1 / 2 + ε) * (1 + |w.im|) ^ AF := by
      have hqpow : (U.q u) ^ γ ≤ (U.q u) ^ (1 / 2 + ε) := by
        apply Real.rpow_le_rpow_of_exponent_le (U.q_ge_one u)
        dsimp [γ]
        linarith
      have hcoeff : C * (U.q u) ^ γ ≤ C * (U.q u) ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left hqpow hC.le
      have hheight : 0 ≤ (1 + |w.im|) ^ AF := by positivity
      calc
        _ = (C * (U.q u) ^ γ) * (1 + |w.im|) ^ AF := by ring
        _ ≤ (C * (U.q u) ^ (1 / 2 + ε)) * (1 + |w.im|) ^ AF :=
          mul_le_mul_of_nonneg_right hcoeff hheight
        _ = _ := by ring


end ZeroFree

end ArtinPrimitiveRoots.A2
