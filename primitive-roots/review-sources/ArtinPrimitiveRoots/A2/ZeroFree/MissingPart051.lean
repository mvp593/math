import ArtinPrimitiveRoots.A2.ZeroFree.MissingEulerFactors
import ArtinPrimitiveRoots.A2.ZeroFree.MissingDensityData
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart050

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

section DensityCoherence
variable {D : FieldData F} {S : SData F CE condη} (η : HeckeChar F)
  (fd : FrequencyData S D η) (HA : HeckeAnalysis F)

section A2DeletionProofs
open ClassFieldTheory
open scoped nonZeroDivisors
theorem zeroFreeAux_a2del_omittedFactors_nonzero
    (S : SData F CE condη) (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    {s : ℂ} (hs : 0 < s.re) : omittedFactors (S := S) χ s ≠ 0 := by
  classical
  unfold omittedFactors
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  apply sub_ne_zero.mpr
  intro heq
  have hterm : χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := heq.symm
  have htermNorm :
      ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by
    rw [hterm]
    norm_num
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
    exact Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) _
  have hsmall : ‖χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hpow]
    calc
      ‖χ.primeValue v‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (zeroFreeAux_primeValue_norm_le_one χ hχ v) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
  exact (ne_of_lt hsmall) htermNorm

/-- Analytic producer obligation for `IncompleteDictionary`; continuation and deletion uniqueness
are not consequences of aggregate `HeckeAnalysis` fields alone (`prop:euler-product`, 05:407–433;
`prop:zero-density`, 06:165–185). -/
theorem incompleteDictionary_exists : Nonempty (IncompleteDictionary η fd HA) := by
  classical
  let inc : ∀ u : fd.U, fd.omega u ≠ 1 →
      IncompleteHeckeLContinuation S (η * (fd.kummer u)⁻¹) := by
    intro u h
    let χ : HeckeChar F := rowTwist η fd u
    have hω : fd.omega u = χ := by
      dsimp [χ, rowTwist]
      exact fd.omega_induces_twist u
    have hχ : IsOfFinOrder χ := by
      rw [← hω]
      exact fd.omega_finiteOrder u
    let C := completeFromAnalysis η fd HA u h
    have hC : C.value = HA.L χ := by
      calc
        C.value = HA.L (fd.omega u) := completeFromAnalysis_eq η fd HA u h
        _ = HA.L χ := by rw [hω]
    have hLdiff : Differentiable ℂ (HA.L χ) := by
      rw [← hC]
      exact C.differentiable
    have hFactorDiff : Differentiable ℂ (omittedFactors (S := S) χ) := by
      change Differentiable ℂ (fun s =>
        ∏ v ∈ S.Sf, (1 - χ.primeValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      exact zeroFreeAux_omittedEulerFactors_differentiable (S := S) χ
    have hLSdiff : Differentiable ℂ (HA.LS S χ) := by
      have hmul : Differentiable ℂ
          (fun s => HA.L χ s * omittedFactors (S := S) χ s) := hLdiff.mul hFactorDiff
      have heq : HA.LS S χ =
          (fun s => HA.L χ s * omittedFactors (S := S) χ s) := by
        funext s
        rfl
      rw [heq]
      exact hmul
    let f : Ideal (𝓞 F) := Classical.choose (fd.omega_primitive u)
    have hf : IsPrimitiveConductor (fd.omega u) f :=
      Classical.choose_spec (fd.omega_primitive u)
    have hfχ : IsPrimitiveConductor χ f := by
      rw [← hω]
      exact hf
    refine ⟨HA.LS S χ, hLSdiff.differentiableOn, ?_⟩
    intro s hs
    exact zeroFreeAux_a2del_LS_eq_incompleteHeckeLSeries S HA χ hχ f hfχ hs
  refine ⟨{
    complete := completeFromAnalysis η fd HA
    complete_eq := completeFromAnalysis_eq η fd HA
    incomplete := inc
    incomplete_eq := ?_
    factors_nonzero := ?_
  }⟩
  · intro u h s hs
    simp [inc, rowTwist]
  · intro χ hχ s hs
    exact zeroFreeAux_a2del_omittedFactors_nonzero S χ hχ hs

end A2DeletionProofs
end DensityCoherence

end ArtinPrimitiveRoots.A2
