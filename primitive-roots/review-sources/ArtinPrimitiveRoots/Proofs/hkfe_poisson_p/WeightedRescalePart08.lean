import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart07

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_traceDual_one :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]

theorem weightedRescaleAux_hk_dualPoint_trace_integer [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})
    (x : 𝓞 K) (hx : x ∈ J) :
    Algebra.trace ℚ K
      ((y.1 - (T.a : K) * (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) *
        algebraMap (𝓞 K) K x) ∈ Set.range (algebraMap ℤ ℚ) := by
  classical
  let Junit : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let Dunit : NumberFieldFractionalIdealGroup K := hkDifferentUnit K
  let z : K := y.1 - (T.a : K) * (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1
  have hz : z ∈ (((Dunit * Junit)⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) := (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).2.1
  have hxJ : algebraMap (𝓞 K) K x ∈ (Junit : FractionalIdeal (𝓞 K)⁰ K) := by
    change algebraMap (𝓞 K) K x ∈ (J : FractionalIdeal (𝓞 K)⁰ K)
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hx
  have hzFrac : z ∈ ((Dunit * Junit : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [← DedekindResidue.val_unit_inv (K := K) (I := Dunit * Junit)]
    exact hz
  have hmul : z * algebraMap (𝓞 K) K x ∈
      (((Dunit * Junit)⁻¹ * Junit : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := Dunit * Junit),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul hzFrac hxJ
  have hcancel : (Dunit * Junit)⁻¹ * Junit = Dunit⁻¹ := by
    simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  rw [congrArg Units.val hcancel] at hmul
  have hDdual : ((Dunit⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ
        (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [DedekindResidue.val_unit_inv (K := K) (I := Dunit), weightedRescaleAux_hk_traceDual_one]
    simp [Dunit, hkDifferentUnit, idealUnit]
  have hdual : z * algebraMap (𝓞 K) K x ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hDdual]
    change z * algebraMap (𝓞 K) K x ∈
      ((Dunit⁻¹ : NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K)
    exact hmul
  have hone : (1 : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by simp
  have htraceForm :=
    (FractionalIdeal.mem_dual (show (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 by simp)).mp
      hdual (1 : K) hone
  rw [Algebra.traceForm_apply] at htraceForm
  simpa using htraceForm

theorem weightedRescaleAux_hk_dualPoint_phase [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})
    (x : 𝓞 K) (hx : x ∈ J) :
    (Real.fourierChar
      (⟪embeddingCoords K (algebraMap (𝓞 K) K x),
        (weightedRescaleAux_hk_dualPointToVector m J hJ
          (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1) y :
            EuclideanSpace ℝ (index K))⟫) : ℂ) =
      T.additive
        (Ideal.Quotient.mk (modulusIdeal m) x *
          Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) := by
  classical
  let u : 𝓞 K := (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1
  have hInt := weightedRescaleAux_hk_dualPoint_trace_integer m J hJ T y x hx
  obtain ⟨n, hn⟩ := Set.mem_range.mp hInt
  have htraceSplit : Algebra.trace ℚ K (y.1 * (algebraMap (𝓞 K) K x)) =
      Algebra.trace ℚ K ((T.a : K) * ((algebraMap (𝓞 K) K x) * (u : K))) +
        algebraMap ℤ ℚ n := by
    calc
      Algebra.trace ℚ K (y.1 * (algebraMap (𝓞 K) K x)) =
          Algebra.trace ℚ K
            ((T.a : K) * ((algebraMap (𝓞 K) K x) * (u : K))) +
            Algebra.trace ℚ K
              ((y.1 - (T.a : K) * (u : K)) * (algebraMap (𝓞 K) K x)) := by
                rw [← map_add (Algebra.trace ℚ K)]
                congr 1
                ring_nf
      _ = _ := by rw [hn]
  have htraceReal :
      ((Algebra.trace ℚ K (y.1 * (algebraMap (𝓞 K) K x)) : ℚ) : ℝ) =
        ((Algebra.trace ℚ K
          ((T.a : K) * ((algebraMap (𝓞 K) K x) * (u : K))) : ℚ) : ℝ) + (n : ℝ) := by
    exact_mod_cast htraceSplit
  have hcharInt : Real.fourierChar (n : ℝ) = 1 := by
    rw [Real.fourierChar_apply']
    convert Circle.exp_int_mul_two_pi n using 1 <;> ring
  have hchar :
      Real.fourierChar ((Algebra.trace ℚ K (y.1 * (algebraMap (𝓞 K) K x)) : ℚ) : ℝ) =
        Real.fourierChar ((Algebra.trace ℚ K
          ((T.a : K) * ((algebraMap (𝓞 K) K x) * (u : K))) : ℚ) : ℝ) := by
    rw [htraceReal, AddChar.map_add_eq_mul, hcharInt, mul_one]
  have hinner :
      ⟪embeddingCoords K (algebraMap (𝓞 K) K x),
        (weightedRescaleAux_hk_dualPointToVector m J hJ
          (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1) y :
            EuclideanSpace ℝ (index K))⟫ =
        ((Algebra.trace ℚ K (y.1 * (algebraMap (𝓞 K) K x)) : ℚ) : ℝ) := by
    change ⟪embeddingCoords K (algebraMap (𝓞 K) K x),
        (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
          (embeddingCoords K y.1)⟫ = _
    rw [real_inner_comm]
    exact DedekindResidue.inner_diagScale_embeddingCoords K
      (algebraMap (𝓞 K) K x) y.1
  calc
    (Real.fourierChar
      (⟪embeddingCoords K (algebraMap (𝓞 K) K x),
        (weightedRescaleAux_hk_dualPointToVector m J hJ
          (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1) y :
            EuclideanSpace ℝ (index K))⟫) : ℂ) =
        (Real.fourierChar ((Algebra.trace ℚ K
          (y.1 * (algebraMap (𝓞 K) K x)) : ℚ) : ℝ) : ℂ) := by rw [hinner]
    _ = (Real.fourierChar ((Algebra.trace ℚ K
          ((T.a : K) * ((algebraMap (𝓞 K) K x) * (u : K))) : ℚ) : ℝ) : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ)) hchar
    _ = T.additive (Ideal.Quotient.mk (modulusIdeal m) (x * u)) :=
      (T.trace_value (x * u)).symm
    _ = T.additive
        (Ideal.Quotient.mk (modulusIdeal m) x *
          Ideal.Quotient.mk (modulusIdeal m) u) := by rw [map_mul]

theorem weightedRescaleAux_hk_finite_gauss_shift {m : RayClassModulus K}
    {ψ : RayClassGroup m →* ℂˣ}
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m) (u : HKResidueRing m) :
    ∑ r : HKResidueRing m, χ.character r * T.additive (r * u) =
      χ.character⁻¹ u * hkGaussSum χ T := by
  classical
  have h := OAI.SevenEighths.FiniteFourier.primitive_gaussSum_mulShift
    χ.character χ.primitive T.additive u
  simpa [gaussSum, AddChar.mulShift_apply, hkGaussSum, mul_comm] using h

theorem weightedRescaleAux_hk_pointIdealUnit_of_mem
    (I : NumberFieldFractionalIdealGroup K) (x : K)
    (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) (hx0 : x ≠ 0) :
    ∃ hE : hkIntegralPart
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
          ((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹)) ≠ ⊥,
      idealUnit (hkIntegralPart
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
          ((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹))) hE =
        toPrincipalIdeal (𝓞 K) K (Units.mk0 x hx0) * I⁻¹ := by
  classical
  let F : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
      ((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
  let E : Ideal (𝓞 K) := hkIntegralPart F
  have hEcoe : (E : FractionalIdeal (𝓞 K)⁰ K) = F := by
    simpa [E, F] using hk_point_ideal_integral I hx
  have hspan0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0
  have hIinv0 : ((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ≠ 0 := by
    rw [← DedekindResidue.val_unit_inv (K := K) (I := I)]
    exact Units.ne_zero (I⁻¹)
  have hF0 : F ≠ 0 := mul_ne_zero hspan0 hIinv0
  have hE0 : E ≠ ⊥ := by
    intro hbot
    have hzero : (E : FractionalIdeal (𝓞 K)⁰ K) = 0 := by simp [hbot]
    rw [hEcoe] at hzero
    exact hF0 hzero
  have hEunit : idealUnit E hE0 =
      toPrincipalIdeal (𝓞 K) K (Units.mk0 x hx0) * I⁻¹ := by
    apply Units.ext
    simpa [E, F, idealUnit, coe_toPrincipalIdeal,
      DedekindResidue.val_unit_inv] using hEcoe
  exact ⟨hE0, hEunit⟩

set_option maxHeartbeats 4000000 in
theorem weightedRescaleAux_hk_dualPoint_frequencyLift_ne_zero [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})
    (hy0 : y.1 ≠ 0) :
    (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1 ≠ 0 := by
  let hfreq := weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y
  have hd0 : (weightedRescaleAux_hk_dualPoint_denominator m J hJ T : K) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne
      (weightedRescaleAux_hk_dualPoint_denominator_spec m J hJ T).2.1
  have hydiv : y.1 / (T.a : K) ≠ 0 := div_ne_zero hy0 (Units.ne_zero T.a)
  intro hu0
  have hval := hfreq.2.2
  rw [hu0] at hval
  have hprod : (weightedRescaleAux_hk_dualPoint_denominator m J hJ T : K) *
      (y.1 / (T.a : K)) = 0 := by simpa using hval.symm
  exact (mul_ne_zero hd0 hydiv) hprod


end ArtinPrimitiveRoots.Hecke

end
