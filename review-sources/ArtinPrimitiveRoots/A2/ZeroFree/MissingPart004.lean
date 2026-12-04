import ArtinPrimitiveRoots.A2.Poisson.MissingPart035
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart003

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

theorem zeroFreeAux_rows_integrable_shifted_gaussian_poly (p T : ℝ) (hp : 1 < p) :
    Integrable (fun t : ℝ => Real.exp (-((T + t) ^ 2)) * (1 + |t|) ^ (-p)) := by
  have hgauss0 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num : 0 < (1 : ℝ)))
  have hgauss : Integrable (fun t : ℝ => Real.exp (-((T + t) ^ 2))) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) T).integrable_comp_of_integrable hgauss0
    simpa [Function.comp_def] using h
  refine Integrable.mono' hgauss ?_ ?_
  · fun_prop
  · filter_upwards with t
    have hpoly : (1 + |t|) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg t])
        (by linarith [hp])
    have hleft0 : 0 ≤ Real.exp (-((T + t) ^ 2)) * (1 + |t|) ^ (-p) := by
      positivity
    have hpoint : Real.exp (-((T + t) ^ 2)) * (1 + |t|) ^ (-p) ≤
        Real.exp (-((T + t) ^ 2)) := by
      calc
        _ ≤ Real.exp (-((T + t) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ = _ := by ring
    have hright0 : 0 ≤ Real.exp (-((T + t) ^ 2)) := (Real.exp_pos _).le
    have hnormLeft :
        ‖Real.exp (-((T + t) ^ 2)) * (1 + |t|) ^ (-p)‖ =
          Real.exp (-((T + t) ^ 2)) * (1 + |t|) ^ (-p) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hleft0]
    have hnormRight : ‖Real.exp (-((T + t) ^ 2))‖ =
        Real.exp (-((T + t) ^ 2)) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hright0]
    simpa only [hnormLeft, hnormRight] using hpoint

theorem zeroFreeAux_rows_vertical_norm_le_integral (σ : ℝ) (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : Integrable g) (hg0 : ∀ t, 0 ≤ g t)
    (hbound : ∀ t : ℝ, ‖f (σ + t * Complex.I)‖ ≤ g t) :
    ‖vertical σ f‖ ≤ ∫ t : ℝ, g t := by
  unfold vertical
  have hint := norm_integral_le_of_norm_le hg (ae_of_all _ hbound)
  have hden : 1 ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_gt_three]
  have hcoef : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden
    simpa using h
  calc
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, f (σ + t * Complex.I)‖ =
        ‖(1 / (2 * Real.pi) : ℂ)‖ *
          ‖∫ t : ℝ, f (σ + t * Complex.I)‖ := norm_mul _ _
    _ ≤ 1 * ∫ t : ℝ, g t := mul_le_mul hcoef hint (norm_nonneg _) (by norm_num)
    _ = ∫ t : ℝ, g t := one_mul _

theorem zeroFreeAux_rows_LS_trivial_differentiableOn (HA : HeckeAnalysis F)
    (S : SData F CE condη) :
    DifferentiableOn ℂ (HA.LS S (1 : HeckeChar F)) {s | 1 < s.re} := by
  have hcomplete : DifferentiableOn ℂ (HA.L (1 : HeckeChar F)) {s | 1 < s.re} := by
    apply (HA.2.2.2.1).mono
    intro s hs
    simp only [Set.mem_setOf_eq] at hs ⊢
    intro heq
    have hRe := congrArg Complex.re heq
    simp at hRe
    linarith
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
  exact hcomplete.mul hfactor.differentiableOn

theorem zeroFreeAux_rows_rowKernel_differentiableOn_z (hEuler : EulerHypotheses R η)
    (Z : ℝ) (hZ : 0 < Z) (u : U.U) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    DifferentiableOn ℂ (fun z => rowKernel R sd W η U HA HC u Z ξ w z)
      {z | 2 ≤ z.re ∧ z.re ≤ 350000} := by
  let strip : Set ℂ := {z | 2 ≤ z.re ∧ z.re ≤ 350000}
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
  have hXexp : Differentiable ℂ (fun z : ℂ => (1 / 2 : ℂ) - z) :=
    (differentiable_const _).sub differentiable_id
  have hX : Differentiable ℂ (fun z : ℂ => ((Z ^ a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)) := by
    intro z
    exact (hXexp z).const_cpow (Or.inl hXbase)
  have hZexp : Differentiable ℂ (fun z : ℂ => ξ + z - 1) := by fun_prop
  have hZpow : Differentiable ℂ (fun z : ℂ => (Z : ℂ) ^ (ξ + z - 1)) := by
    intro z
    exact (hZexp z).const_cpow (Or.inl hZbase)
  have hY : Differentiable ℂ (fun z : ℂ => ((Z ^ b : ℝ) : ℂ) ^ (w - 1)) :=
    differentiable_const _
  have hGauss : Differentiable ℂ (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) := by
    fun_prop
  have hW : Differentiable ℂ (fun z : ℂ => weightW1hat W w) := differentiable_const _
  have hMellin : DifferentiableOn ℂ
      (fun z => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z) strip := by
    unfold mellinWeight
    exact (((((hX.differentiableOn.mul hZpow.differentiableOn).mul
      hY.differentiableOn).mul hGauss.differentiableOn).mul hMstrip).mul
      hW.differentiableOn)
  have hqbase : (U.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (U.q_pos u))
  have hqpow : Differentiable ℂ (fun z : ℂ => (U.q u : ℂ) ^ (-z)) := by
    intro z
    exact (differentiable_id.neg z).const_cpow (Or.inl hqbase)
  have hLz : DifferentiableOn ℂ (fun z : ℂ => HA.LS S 1 (6 * z)) strip := by
    apply (zeroFreeAux_rows_LS_trivial_differentiableOn HA S).comp
      ((show Differentiable ℂ (fun z : ℂ => 6 * z) by fun_prop).differentiableOn)
    intro z hz
    change 1 < (6 * z).re
    have hre : (6 * z).re = 6 * z.re := by simp
    rw [hre]
    nlinarith [hz.1]
  have hHCprod := po_H_product R η U HC hEuler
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
    refine ⟨?_, ?_, ?_⟩
    · rw [hξ]
      norm_num
    · rw [hw]
      norm_num
    · linarith [hz.1]
  have hHC : DifferentiableOn ℂ (fun z => HC.H u ![ξ, w, z]) strip := by
    have h := (hHCprod.2.1 u).comp hpmap.differentiableOn hMaps
    exact h
  have hK : DifferentiableOn ℂ (fun z : ℂ => HA.LS S (U.kummer u) w) strip := by
    fun_prop
  have hInv : DifferentiableOn ℂ
      (fun z : ℂ => (HA.LS S (rowTwist η U u) ξ)⁻¹) strip := by fun_prop
  change DifferentiableOn ℂ (fun z =>
      mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
        HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ, w, z] *
          (HA.LS S (rowTwist η U u) ξ)⁻¹) strip
  exact (((((hMellin.mul hqpow.differentiableOn).mul hLz).mul hK).mul hHC).mul hInv)

theorem zeroFreeAux_rows_far_kernel_control (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A0 C0 Cconv : ℝ, 1 < A0 ∧ 0 < C0 ∧ 0 < Cconv ∧
      (∀ T : ℝ, ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) *
        (1 + |v|) ^ (-A0) ≤ Cconv * (1 + |T|) ^ (-2 : ℝ)) ∧
      ∀ Z, 2 ≤ Z → ∀ u ξ w z,
      ξ.re = 4 → w.re = 4 → 2 ≤ z.re → z.re ≤ 350000 →
      ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
        C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) * (U.q u) ^ ε *
          Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
  obtain ⟨A0, Cconv, hA0, hCconv, hconv⟩ :=
    zf_height_convolution (2 : ℝ) (by norm_num)
  obtain ⟨Cht, hCht, hheight⟩ := zf_height_decay R sd W
    4 4 4 4 2 350000 A0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith)
  have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
  obtain ⟨CH, hCH, hCHbound⟩ := hHP.2.2.2 ε hε
  let KLS : ℝ := zeroFreeAux_rows_absNorm_majorant (F := F) * 2 ^ S.Sf.card
  let Cinv : ℝ := (NumberField.dedekindZeta F 4).re * 2 ^ S.Sf.card
  let Cbase : ℝ := Cht * KLS * KLS * CH * Cinv
  let C0 : ℝ := Cbase + 1
  have hKLS : 0 ≤ KLS := by
    dsimp [KLS]
    exact mul_nonneg (zeroFreeAux_rows_absNorm_majorant_nonneg (F := F)) (by positivity)
  have hCinv : 0 ≤ Cinv := by
    have hu1 : IsOfFinOrder (U.omega U.one) := U.omega_finiteOrder U.one
    obtain ⟨f, hf⟩ := U.omega_primitive U.one
    have htw : rowTwist η U U.one = U.omega U.one := by
      simpa [rowTwist] using (U.omega_induces_twist U.one).symm
    have hfin : IsOfFinOrder (rowTwist η U U.one) := by rw [htw]; exact hu1
    have hprim : IsPrimitiveConductor (rowTwist η U U.one) f := by rw [htw]; exact hf
    have hinv := (zeroFreeAux_rows_LS_inverse_bound HA S (rowTwist η U U.one) hfin f hprim
      (s := (4 : ℂ)) (by norm_num)).2
    have hnonneg : 0 ≤ (NumberField.dedekindZeta F 4).re := by
      have hnorm : 0 ≤ ‖(HA.LS S (rowTwist η U U.one) (4 : ℂ))⁻¹‖ := norm_nonneg _
      have hval : ‖(HA.LS S (rowTwist η U U.one) (4 : ℂ))⁻¹‖ ≤
          (NumberField.dedekindZeta F 4).re * 2 ^ S.Sf.card := by simpa using hinv
      have hpow : 0 < (2 : ℝ) ^ S.Sf.card := by positivity
      by_contra hnot
      have hzeta : (NumberField.dedekindZeta F 4).re < 0 := lt_of_not_ge hnot
      have hprod : (NumberField.dedekindZeta F 4).re * 2 ^ S.Sf.card < 0 :=
        mul_neg_of_neg_of_pos hzeta hpow
      linarith
    dsimp [Cinv]
    positivity
  have hCbase : 0 ≤ Cbase := by dsimp [Cbase]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; linarith
  refine ⟨A0, C0, Cconv, hA0, hC0, hCconv, hconv, ?_⟩
  intro Z hZ u ξ w z hξ hw hzlo hzhi
  obtain ⟨f, hf⟩ := U.omega_primitive u
  have htw : rowTwist η U u = U.omega u := by
    simpa [rowTwist] using (U.omega_induces_twist u).symm
  have htwFin : IsOfFinOrder (rowTwist η U u) := by rw [htw]; exact U.omega_finiteOrder u
  have htwPrim : IsPrimitiveConductor (rowTwist η U u) f := by rw [htw]; exact hf
  obtain ⟨_, hrecip⟩ := zeroFreeAux_rows_LS_inverse_bound HA S (rowTwist η U u) htwFin f htwPrim
    (by rw [hξ]; norm_num)
  have hrecip' : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ Cinv := by
    simpa [Cinv, hξ] using hrecip
  have hKummer : IsOfFinOrder (U.kummer u) := zeroFreeAux_rows_kummer_finiteOrder R η U hEuler u
  have hKumL : ‖HA.LS S (U.kummer u) w‖ ≤ KLS :=
    zeroFreeAux_rows_LS_norm_bound HA S (U.kummer u) hKummer (by rw [hw]; norm_num)
  have hOne : IsOfFinOrder (1 : HeckeChar F) := by simp
  have hZetaL : ‖HA.LS S 1 (6 * z)‖ ≤ KLS :=
    zeroFreeAux_rows_LS_norm_bound HA S 1 hOne (by
      have hmul : (6 * z).re = 6 * z.re := by simp
      rw [hmul]
      nlinarith [hzlo])
  have hp : eulerNeighborhood ![ξ, w, z] := by
    left
    change (998 / 1000 - 1 / 100000 < ξ.re ∧
      3 / 1000 - 1 / 100000 < w.re ∧ 4 / 10 - 1 / 100000 < z.re)
    refine ⟨by rw [hξ]; norm_num, by rw [hw]; norm_num, by linarith [hzlo]⟩
  have hHCval : ‖HC.H u ![ξ, w, z]‖ ≤ CH * (U.q u) ^ ε := hCHbound u ![ξ, w, z] hp
  have hHt := hheight ξ w z (by simpa [hξ]) (by simpa [hξ])
    (by simpa [hw]) (by simpa [hw]) hzlo hzhi
  have hqpos := U.q_pos u
  have hqpow : 0 ≤ (U.q u) ^ (-z.re) := Real.rpow_nonneg hqpos.le _
  have hqε : 0 ≤ (U.q u) ^ ε := Real.rpow_nonneg hqpos.le _
  have hZpos : 0 < Z := by linarith
  have hZpow : 0 ≤ Z ^ Estar ξ.re w.re z.re := Real.rpow_nonneg hZpos.le _
  have hGauss : 0 ≤ Real.exp (-((ξ.im + z.im) ^ 2)) := (Real.exp_pos _).le
  have hPz : 0 ≤ (1 + |z.im|) ^ (-A0) := by positivity
  have hPw : 0 ≤ (1 + |w.im|) ^ (-A0) := by positivity
  rw [zeroFreeAux_rows_rowKernel_norm_eq R sd W η U HA HC Z hZpos u ξ w z]
  calc
    _ ≤ Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
        (Cht * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) *
        KLS * KLS * (CH * (U.q u) ^ ε) * Cinv := by
          gcongr
    _ = Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
        (U.q u) ^ ε * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
          dsimp [Cbase]
          ring
    _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
        (U.q u) ^ ε * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
          have hRest : 0 ≤ Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
              (U.q u) ^ ε * Real.exp (-((ξ.im + z.im) ^ 2)) *
                (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by positivity
          have hCbasele : Cbase ≤ C0 := by dsimp [C0]; linarith
          calc
            _ = Cbase * (Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
                (U.q u) ^ ε * Real.exp (-((ξ.im + z.im) ^ 2)) *
                  (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) := by ring
            _ ≤ C0 * (Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
                (U.q u) ^ ε * Real.exp (-((ξ.im + z.im) ^ 2)) *
                  (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0)) :=
              mul_le_mul_of_nonneg_right hCbasele hRest
            _ = _ := by ring


end ZeroFree

end ArtinPrimitiveRoots.A2
