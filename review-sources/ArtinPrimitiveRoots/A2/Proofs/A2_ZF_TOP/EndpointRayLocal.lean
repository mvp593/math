import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.EndpointAssemblyData
import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.SelfDualMeasure
import ArtinPrimitiveRoots.A1.AddCharExists
import ArtinPrimitiveRoots.Hecke.Dictionary
import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability
import ArtinPrimitiveRoots.A2.Proofs.QS_ANALYTIC.RNDict
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup

set_option autoImplicit false
set_option maxHeartbeats 800000

open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory
open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A2 ArtinPrimitiveRoots.Hecke
open ArtinPrimitiveRoots.A1.Theta
open scoped Classical nonZeroDivisors
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_zf_top

noncomputable def enlargedModulus
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) :
    RayClassModulus (CyclotomicField n ℚ) := {
  finitePart := Finsupp.onFinset d.S.Sf
    (fun v => if v ∈ d.S.Sf then m.finitePart v + 1 else 0) (by
      intro v hv
      by_contra hnot
      simp [hnot] at hv)
  infinitePart := m.infinitePart
}

theorem enlargedModulus_support
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) :
    (enlargedModulus d).finitePart.support = d.S.Sf := by
  classical
  ext v
  simp [enlargedModulus, Finsupp.support_onFinset]

theorem modulus_le_enlarged
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) : m ≤ enlargedModulus d := by
  refine ⟨?_, fun v hv => hv⟩
  intro v
  by_cases hv : v ∈ d.S.Sf
  · simp [enlargedModulus, hv]
  · have hnot : v ∉ m.finitePart.support := by
      intro h
      exact hv (d.modulusSupport_subset h)
    have hzero : m.finitePart v = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [enlargedModulus, hv, hzero]

def rayLocalIntegralValue_local
    {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (y : (v.adicCompletionIntegers F).units) :
    v.adicCompletionIntegers F :=
  ((v.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers F)ˣ).1

theorem rayLocalHigherUnitMap_eq_one_iff_local
    {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (k : ℕ) (y : (v.adicCompletionIntegers F).units) :
    ClassFieldTheory.rayLocalHigherUnitMap v k y = 1 ↔
      rayLocalIntegralValue_local v y - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ k := by
  let I := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ k
  change Units.map (Ideal.Quotient.mk I).toMonoidHom
      ((v.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType y) = 1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk I (rayLocalIntegralValue_local v y) =
      Ideal.Quotient.mk I 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I)
    (rayLocalIntegralValue_local v y) (1 : v.adicCompletionIntegers F)

theorem rayLocalHigherUnitGroup_antitone_local
    {F : Type} [Field F] [NumberField F] (v : FinPlace F)
    {k l : ℕ} (hkl : k ≤ l) :
    ClassFieldTheory.rayLocalHigherUnitGroup v l ≤
      ClassFieldTheory.rayLocalHigherUnitGroup v k := by
  intro x hx
  change x ∈ Subgroup.map (v.adicCompletionIntegers F).units.subtype
    (ClassFieldTheory.rayLocalHigherUnitMap v l).ker at hx
  change x ∈ Subgroup.map (v.adicCompletionIntegers F).units.subtype
    (ClassFieldTheory.rayLocalHigherUnitMap v k).ker
  rw [Subgroup.mem_map] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, ?_, rfl⟩
  change ClassFieldTheory.rayLocalHigherUnitMap v l y = 1 at hy
  change ClassFieldTheory.rayLocalHigherUnitMap v k y = 1
  rw [rayLocalHigherUnitMap_eq_one_iff_local] at hy ⊢
  exact Ideal.pow_le_pow_right hkl hy

theorem rayCongruent_le_local
    {F : Type} [Field F] [NumberField F]
    {m n : RayClassModulus F} (hmn : m ≤ n) {x : Fˣ}
    (hx : ClassFieldTheory.IsRayCongruent n x) :
    ClassFieldTheory.IsRayCongruent m x := by
  constructor
  · intro v hv
    have hvn : v ∈ n.finitePart.support := by
      apply Finsupp.mem_support_iff.mpr
      have hpos : 0 < m.finitePart v :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos (hmn.1 v))
    exact rayLocalHigherUnitGroup_antitone_local v (hmn.1 v) (hx.1 v hvn)
  · intro v hv
    exact hx.2 v (hmn.2 hv)

theorem rayPrincipalIdeals_antitone_local
    {F : Type} [Field F] [NumberField F]
    {m n : RayClassModulus F} (hmn : m ≤ n) :
    rayPrincipalIdealSubgroup n ≤ rayPrincipalIdealSubgroup m := by
  apply Subgroup.closure_mono
  rintro I ⟨x, hx, hIx⟩
  exact ⟨x, rayCongruent_le_local hmn hx, hIx⟩

noncomputable def rayClassProjection_local
    {F : Type} [Field F] [NumberField F]
    {m n : RayClassModulus F} (hmn : m ≤ n) : RayClassGroup n →* RayClassGroup m := by
  let hI : rayClassPrimeToIdeals n ≤ rayClassPrimeToIdeals m := by
    intro I hI v hv
    exact hI v (Finsupp.support_mono hmn.1 hv)
  letI : (rayPrincipalIdealSubgroupInPrimeTo m).Normal :=
    Subgroup.normal_of_isMulCommutative _
  refine QuotientGroup.map (rayPrincipalIdealSubgroupInPrimeTo n)
    (rayPrincipalIdealSubgroupInPrimeTo m) (Subgroup.inclusion hI) ?_
  intro I hI'
  change (I : NumberFieldFractionalIdealGroup F) ∈ rayPrincipalIdealSubgroup n at hI'
  change (I : NumberFieldFractionalIdealGroup F) ∈ rayPrincipalIdealSubgroup m
  exact rayPrincipalIdeals_antitone_local hmn hI'

noncomputable def liftedRayChar
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) :
    RayClassGroup (enlargedModulus d) →* ℂˣ :=
  η.comp (rayClassProjection_local (modulus_le_enlarged d))

noncomputable def finiteRayFactor
    {n : ℕ} [NeZero n] {h12 : 12 ∣ n}
    {m : RayClassModulus (CyclotomicField n ℚ)}
    {η : RayClassGroup m →* ℂˣ}
    (d : EndpointAssemblyData n h12 m η) (s : ℂ) : ℂ :=
  ∏ v ∈ d.S.Sf \ m.finitePart.support,
    (1 - d.χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))

theorem heckeChar_value_norm_one
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) (x : IdeleClassGroup (𝓞 F) F) :
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨k, hk, hpow⟩ := (isOfFinOrder_iff_pow_eq_one.mp hχ)
  have hpowx : (χ x : ℂˣ) ^ k = 1 := by
    have h := congrArg (fun f : HeckeChar F => f x) hpow
    simpa using h
  have hpowC : ((χ x : ℂˣ) : ℂ) ^ k = 1 := by
    have h := congrArg (fun z : ℂˣ => (z : ℂ)) hpowx
    change ((χ x : ℂˣ) ^ k : ℂ) = 1 at h
    simpa only [Units.val_pow_eq_pow_val] using h
  exact Complex.norm_eq_one_of_pow_eq_one hpowC (Nat.ne_of_gt hk)

theorem heckeChar_primeValue_norm_le_one
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) (v : FinPlace F) : ‖χ.primeValue v‖ ≤ 1 := by
  classical
  unfold HeckeChar.primeValue
  split_ifs with hu
  · have h := heckeChar_value_norm_one χ hχ
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) )
    exact le_of_eq (by simpa [HeckeChar.loc] using h)
  · simp

theorem norm_multiset_map_prod_le_one
    {α : Type*} (s : Multiset α) (f : α → ℂ)
    (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _)
        (ih fun x hx => hf x (Multiset.mem_cons_of_mem hx))

theorem heckeChar_idealValue_norm_le_one
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) (I : Ideal (𝓞 F)) : ‖χ.idealValue I‖ ≤ 1 := by
  unfold HeckeChar.idealValue
  apply norm_multiset_map_prod_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using heckeChar_primeValue_norm_le_one χ hχ ⟨P, h.1, h.2⟩
  · simp [h]

theorem heckeChar_idealValue_prime
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (v : FinPlace F) :
    χ.idealValue v.asIdeal = χ.primeValue v := by
  classical
  have hvIr : Irreducible v.asIdeal :=
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  unfold HeckeChar.idealValue
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hvIr]
  simp [normalize_eq, v.isPrime, v.ne_bot]

theorem heckeChar_idealValue_mul
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    χ.idealValue (I * J) = χ.idealValue I * χ.idealValue J := by
  classical
  simp only [HeckeChar.idealValue,
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.map_add, Multiset.prod_add]

theorem heckeChar_idealValue_primePow
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (v : FinPlace F) (k : ℕ) :
  χ.idealValue (v.asIdeal ^ k) = χ.primeValue v ^ k := by
  induction k with
  | zero =>
      rw [pow_zero]
      change χ.idealValue (1 : Ideal (𝓞 F)) = 1
      unfold HeckeChar.idealValue
      rw [UniqueFactorizationMonoid.normalizedFactors_one]
      rfl
  | succ k ih =>
      rw [pow_succ, heckeChar_idealValue_mul χ _ _ (pow_ne_zero _ v.ne_bot) v.ne_bot,
        ih, heckeChar_idealValue_prime, pow_succ]

noncomputable def heckeIdealWeight
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    Hecke.EulerProduct.IdealArithmeticFunction F :=
  fun I => χ.idealValue (I : Ideal (𝓞 F))

theorem heckeIdealWeight_isMultiplicative
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
  (heckeIdealWeight χ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change χ.idealValue (1 : Ideal (𝓞 F)) = 1
    unfold HeckeChar.idealValue
    rw [UniqueFactorizationMonoid.normalizedFactors_one]
    rfl
  · intro I J hIJ
    change χ.idealValue ((I : Ideal (𝓞 F)) * (J : Ideal (𝓞 F))) = _
    exact heckeChar_idealValue_mul χ _ _ (nonZeroDivisors.coe_ne_zero I)
      (nonZeroDivisors.coe_ne_zero J)

theorem heckeIdealWeight_summable
    {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) {s : ℂ} (hs : 1 < s.re) :
    Summable (Hecke.EulerProduct.idealTerm (heckeIdealWeight χ) s) := by
  let f := heckeIdealWeight χ
  have hbase : Summable (fun I : (Ideal (𝓞 F))⁰ =>
      Hecke.idealNormRpowTerm s.re (I : Ideal (𝓞 F))) := by
    have h := (Hecke.summable_idealNormRpow (K := F) hs).comp_injective
      (i := fun I : (Ideal (𝓞 F))⁰ => (I : Ideal (𝓞 F))) Subtype.val_injective
    convert h using 1
    funext I
    rfl
  have hnorm : Summable (fun I : (Ideal (𝓞 F))⁰ =>
      ‖Hecke.EulerProduct.idealTerm f s I‖) := by
    refine Summable.of_nonneg_of_le (by intro I; positivity) ?_ hbase
    intro I
    rw [Hecke.EulerProduct.norm_idealTerm]
    have hNpos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    have hNne : Ideal.absNorm (I : Ideal (𝓞 F)) ≠ 0 :=
      (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
    have hcoeff := heckeChar_idealValue_norm_le_one χ hχ (I : Ideal (𝓞 F))
    calc
      _ ≤ 1 / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ s.re := by
        exact div_le_div_of_nonneg_right hcoeff (by positivity)
      _ = Hecke.idealNormRpowTerm s.re (I : Ideal (𝓞 F)) := by
        simp [Hecke.idealNormRpowTerm, hNne, Real.rpow_neg (le_of_lt hNpos)]
  exact Summable.of_norm hnorm

theorem heckeCoprime_iff_isPrimeTo
    {F : Type} [Field F] [NumberField F]
    (m : RayClassModulus F) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    Hecke.IsCoprimeTo m I ↔ Ideal.IsPrimeTo I (m.finitePart.support : Set (FinPlace F)) := by
  have hcount (v : FinPlace F) :
      FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 ↔
        ¬ v.asIdeal ∣ I := by
    have hcount' :
        ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) = 0 ↔
          ¬ v.asIdeal ∣ I := by
      simpa using not_congr (Associates.count_ne_zero_iff_dvd hI v.irreducible)
    simpa [FractionalIdeal.count_coe F v hI] using hcount'
  constructor
  · rintro ⟨hI', hp⟩
    have hp' : ∀ v, v ∈ m.finitePart.support →
        FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
      intro v hv
      simpa [Hecke.idealUnit] using hp v hv
    rw [Ideal.isPrimeTo_iff]
    refine ⟨hI, ?_⟩
    intro v hv hdiv
    exact (hcount v).mp (hp' v hv) hdiv
  · intro hp
    refine ⟨hI, ?_⟩
    change ∀ v, v ∈ m.finitePart.support →
      FractionalIdeal.count F v
        ((Hecke.idealUnit I hI : NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
    intro v hv
    apply (hcount v).mpr
    exact (Ideal.isPrimeTo_iff.mp hp).2 v hv


end ArtinPrimitiveRoots.Proofs.a2_zf_top
