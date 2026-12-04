import ArtinPrimitiveRoots.A2.ZeroFree.MissingEulerFactors
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart026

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
def zeroFreeAux_omittedEulerFactorsInverseConstant : ℝ :=
  (∏ v ∈ S.Sf,
    (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + δ1))))⁻¹

theorem zeroFreeAux_omittedEulerFactors_inv_bound (χ : HeckeChar F) (hχ : IsOfFinOrder χ) :
    0 < zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) ∧ ∀ s : ℂ, 1 + δ1 ≤ s.re →
      (∏ v ∈ S.Sf, (1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0 ∧
        ‖(∏ v ∈ S.Sf, (1 - χ.primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ ≤
            zeroFreeAux_omittedEulerFactorsInverseConstant (S := S) := by
  let β : ℝ := 1 + δ1
  let d : FinPlace F → ℝ := fun v =>
    1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-β)
  let C : ℝ := zeroFreeAux_omittedEulerFactorsInverseConstant (S := S)
  have hd (v : FinPlace F) (hv : v ∈ S.Sf) : 0 < d v := by
    dsimp [d]
    have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hβ : 0 < β := by dsimp [β, δ1]; norm_num
    have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    linarith
  have hprodPos : 0 < ∏ v ∈ S.Sf, d v := Finset.prod_pos fun v hv => hd v hv
  refine ⟨?_, ?_⟩
  · dsimp [C, zeroFreeAux_omittedEulerFactorsInverseConstant, d, β]
    exact inv_pos.mpr hprodPos
  intro s hs
  have hden (v : FinPlace F) (hv : v ∈ S.Sf) :
      d v ≤ ‖1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
    let q : ℝ := Ideal.absNorm v.asIdeal
    have hq : 1 ≤ q := by
      dsimp [q]
      exact_mod_cast (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
        q ^ (-s.re) := by
      dsimp [q]
      exact Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) _
    have hpowle : q ^ (-s.re) ≤ q ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hq (by dsimp [β]; linarith)
    have hz : ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤
        q ^ (-β) := by
      calc
        _ = ‖χ.primeValue v‖ * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (zeroFreeAux_primeValue_norm_le_one χ hχ v) (norm_nonneg _)
        _ ≤ 1 * q ^ (-β) := mul_le_mul_of_nonneg_left (by rw [hpow]; exact hpowle) (by norm_num)
        _ = q ^ (-β) := one_mul _
    have htriangle : 1 ≤ ‖1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ +
          ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
      calc
        1 = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) +
            χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    dsimp [d, q]
    linarith
  have hprodLower : (∏ v ∈ S.Sf, d v) ≤
      ‖∏ v ∈ S.Sf, (1 - χ.primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by
    calc
      _ ≤ ∏ v ∈ S.Sf, ‖1 - χ.primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
            apply Finset.prod_le_prod₀
            · intro v hv
              exact (hd v hv).le
            · intro v hv
              exact hden v hv
      _ = ‖∏ v ∈ S.Sf, (1 - χ.primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ := by rw [norm_prod]
  have hnormPos : 0 < ‖∏ v ∈ S.Sf,
      (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))‖ :=
    lt_of_lt_of_le hprodPos hprodLower
  have hbound : ‖(∏ v ∈ S.Sf,
      (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹‖ ≤ C := by
    rw [norm_inv]
    dsimp [C]
    exact (inv_le_inv₀ hnormPos hprodPos).2 hprodLower
  constructor
  · exact norm_pos_iff.mp hnormPos
  · simpa [C, zeroFreeAux_omittedEulerFactorsInverseConstant, d, β] using hbound

theorem zeroFreeAux_kummer_incomplete_convexity_bound (hEuler : EulerHypotheses R η) :
    ∃ A_F : ℝ, 0 < A_F ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ u, u ≠ U.one → ∀ w : ℂ,
        3 / 1000 ≤ w.re → w.re ≤ 4 →
          ‖HA.LS S (U.kummer u) w‖ ≤ C * (U.q u) ^ (1 / 2 + ε) *
            (2 + |w.im|) ^ A_F := by
  haveI : IsTotallyComplex F := D.isTotallyComplex
  obtain ⟨A_F, hAF, hconv⟩ := zf_convexity (F := F)
  refine ⟨A_F, hAF, ?_⟩
  intro ε hε
  obtain ⟨Cconv, hCconv, hconvε⟩ := hconv ε hε
  obtain ⟨Ck, hCk, hmod⟩ := U.kummer_twist_conductor_bound hEuler.1 hEuler.2.1
  let e : ℝ := 1 / 2 + ε
  let CS : ℝ := 2 ^ S.Sf.card
  let C : ℝ := Cconv * Ck ^ e * CS + 1
  refine ⟨C, by positivity, ?_⟩
  intro u hu w hwlo hwhi
  have hk : IsOfFinOrder (U.kummer u) :=
    zeroFreeAux_kummer_finiteOrder (η := η) (U := U) (u := u) hEuler.1
  have hknon : U.kummer u ≠ 1 := by
    intro h
    exact hu ((U.kummer_principal_iff u).mp h)
  obtain ⟨m, hm0, hmdvd, hmbound⟩ := (hmod u).1
  obtain ⟨f, hprim, hfnorm⟩ :=
    zeroFreeAux_exists_minimal_conductor (U.kummer u) m hm0 hmdvd
  have hfnormReal : (Ideal.absNorm f : ℝ) ≤ Ck * U.q u := by
    calc
      (Ideal.absNorm f : ℝ) ≤ Ideal.absNorm m := by exact_mod_cast hfnorm
      _ ≤ Ck * U.q u := hmbound
  let Lk : HeckeLContinuation (U.kummer u) :=
    (HA.2.2.1 (U.kummer u) hk hknon).choose
  have hLk : Lk.value = HA.L (U.kummer u) :=
    (HA.2.2.1 (U.kummer u) hk hknon).choose_spec
  have hconvK := hconvε (U.kummer u) hk hknon f hprim Lk.value
    ⟨Lk.differentiable, Lk.agrees⟩
  have hLbound : ‖HA.L (U.kummer u) w‖ ≤
      Cconv * (Ideal.absNorm f : ℝ) ^ e * (2 + |w.im|) ^ A_F := by
    rw [← hLk]
    exact hconvK.1 w hwlo hwhi
  have hfactor := zeroFreeAux_omittedEulerFactors_norm_le (S := S) (χ := U.kummer u) hk w
    (by linarith : 0 < w.re)
  have hnormLS : ‖HA.LS S (U.kummer u) w‖ =
      ‖HA.L (U.kummer u) w‖ *
        ‖∏ v ∈ S.Sf, (1 - (U.kummer u).primeValue v *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))‖ := by
    change ‖HA.L (U.kummer u) w *
      ∏ v ∈ S.Sf, (1 - (U.kummer u).primeValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))‖ = _
    rw [norm_mul]
  have hnormfPow : (Ideal.absNorm f : ℝ) ^ e ≤ (Ck * U.q u) ^ e := by
    apply Real.rpow_le_rpow (by positivity) hfnormReal
    dsimp [e]
    positivity
  have hsplit : (Ck * U.q u) ^ e = Ck ^ e * (U.q u) ^ e :=
    Real.mul_rpow (le_of_lt hCk) (le_of_lt (U.q_pos u))
  have hqpow : 0 ≤ (U.q u) ^ e := Real.rpow_nonneg (U.q_pos u).le e
  have hheight : 0 ≤ (2 + |w.im|) ^ A_F := by positivity
  calc
    ‖HA.LS S (U.kummer u) w‖ =
        ‖HA.L (U.kummer u) w‖ *
          ‖∏ v ∈ S.Sf, (1 - (U.kummer u).primeValue v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))‖ := hnormLS
    _ ≤ (Cconv * (Ideal.absNorm f : ℝ) ^ e * (2 + |w.im|) ^ A_F) * CS := by
      exact mul_le_mul hLbound hfactor (norm_nonneg _) (by positivity)
    _ ≤ (Cconv * (Ck * U.q u) ^ e * (2 + |w.im|) ^ A_F) * CS := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hnormfPow (le_of_lt hCconv)
        · exact hheight
      · positivity
    _ = (Cconv * Ck ^ e * CS) * (U.q u) ^ e * (2 + |w.im|) ^ A_F := by
      rw [hsplit]
      ring
    _ ≤ C * (U.q u) ^ e * (2 + |w.im|) ^ A_F := by
      dsimp [C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hqpow) hheight


end ZeroFree

end ArtinPrimitiveRoots.A2
