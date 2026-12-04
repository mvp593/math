import ArtinPrimitiveRoots.Hecke.Dictionary
import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart047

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

theorem zeroFreeAux_a2del_heckeCoprime_iff_isPrimeTo
    (m : RayClassModulus F) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ArtinPrimitiveRoots.Hecke.IsCoprimeTo m I ↔
      Ideal.IsPrimeTo I (m.finitePart.support : Set (FinPlace F)) := by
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
      simpa [ArtinPrimitiveRoots.Hecke.idealUnit] using hp v hv
    rw [Ideal.isPrimeTo_iff]
    refine ⟨hI, ?_⟩
    intro v hv hdiv
    exact (hcount v).mp (hp' v hv) hdiv
  · intro hp
    refine ⟨hI, ?_⟩
    change ∀ v, v ∈ m.finitePart.support →
      FractionalIdeal.count F v
        ((ArtinPrimitiveRoots.Hecke.idealUnit I hI : NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
    intro v hv
    apply (hcount v).mpr
    exact (Ideal.isPrimeTo_iff.mp hp).2 v hv

theorem zeroFreeAux_a2del_unramified_of_conductorDvd
    (χ : HeckeChar F) (f : Ideal (𝓞 F)) (hχ : χ.ConductorDvd f)
    (v : FinPlace F) (hexp : A1.idealExp v f = 0) : χ.UnramifiedAt v := by
  exact qsa_unramifiedAt_of_conductorDvd χ f hχ v hexp

theorem zeroFreeAux_a2del_modulusSupport_divides
    (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∈ m.finitePart.support) :
    v.asIdeal ∣ ArtinPrimitiveRoots.Dictionary.modulusIdeal m := by
  have hpos : 0 < m.finitePart v :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hpow : ArtinPrimitiveRoots.Dictionary.modulusIdeal m ≤
      v.asIdeal ^ m.finitePart v := by
    change (∏ w ∈ m.finitePart.support, w.asIdeal ^ m.finitePart w) ≤ _
    exact (Ideal.prod_le_inf (s := m.finitePart.support)
      (f := fun w => w.asIdeal ^ m.finitePart w)).trans (Finset.inf_le hv)
  exact Ideal.dvd_iff_le.mpr
    (hpow.trans (Ideal.pow_le_self (Nat.ne_of_gt hpos)))

noncomputable def zeroFreeAux_a2del_modulusEnlarge
    (S : SData F CE condη) (m : RayClassModulus F) : RayClassModulus F :=
  let eS := Finsupp.onFinset S.Sf (fun v => if v ∈ S.Sf then 1 else 0)
    (by
      intro v hv
      by_contra hnot
      simp [hnot] at hv)
  ⟨m.finitePart ⊔ eS, m.infinitePart⟩

theorem zeroFreeAux_a2del_modulusEnlarge_support
    (S : SData F CE condη) (m : RayClassModulus F) :
    (zeroFreeAux_a2del_modulusEnlarge S m).finitePart.support = m.finitePart.support ∪ S.Sf := by
  classical
  ext v
  simp [zeroFreeAux_a2del_modulusEnlarge, Finsupp.support_sup, Finsupp.mem_support_iff,
    Finsupp.onFinset_apply]

def zeroFreeAux_a2del_rayLocalIntegralValue
    (v : FinPlace F) (y : (v.adicCompletionIntegers F).units) :
    v.adicCompletionIntegers F :=
  ((v.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers F)ˣ).1

theorem zeroFreeAux_a2del_rayLocalHigherUnitMap_eq_one_iff_local
    (v : FinPlace F) (k : ℕ) (y : (v.adicCompletionIntegers F).units) :
    ClassFieldTheory.rayLocalHigherUnitMap v k y = 1 ↔
      zeroFreeAux_a2del_rayLocalIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ k := by
  let I := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ k
  change Units.map (Ideal.Quotient.mk I).toMonoidHom
      ((v.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType y) = 1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk I (zeroFreeAux_a2del_rayLocalIntegralValue v y) =
      Ideal.Quotient.mk I 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _

theorem zeroFreeAux_a2del_rayLocalHigherUnitGroup_antitone
    (v : FinPlace F) {k l : ℕ} (hkl : k ≤ l) :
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
  rw [zeroFreeAux_a2del_rayLocalHigherUnitMap_eq_one_iff_local v l y] at hy
  rw [zeroFreeAux_a2del_rayLocalHigherUnitMap_eq_one_iff_local v k y]
  exact Ideal.pow_le_pow_right hkl hy

theorem zeroFreeAux_a2del_rayCongruent_le
    {m n : RayClassModulus F} (hmn : m ≤ n) {x : Fˣ}
    (hx : ClassFieldTheory.IsRayCongruent n x) : ClassFieldTheory.IsRayCongruent m x := by
  constructor
  · intro v hv
    have hvn : v ∈ n.finitePart.support := by
      apply Finsupp.mem_support_iff.mpr
      have hpos : 0 < m.finitePart v :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos (hmn.1 v))
    exact zeroFreeAux_a2del_rayLocalHigherUnitGroup_antitone v (hmn.1 v) (hx.1 v hvn)
  · intro v hv
    exact hx.2 v (hmn.2 hv)

theorem zeroFreeAux_a2del_rayPrincipalIdeals_antitone
    {m n : RayClassModulus F} (hmn : m ≤ n) :
    ClassFieldTheory.rayPrincipalIdealSubgroup n ≤
      ClassFieldTheory.rayPrincipalIdealSubgroup m := by
  apply Subgroup.closure_mono
  rintro I ⟨x, hx, hIx⟩
  exact ⟨x, zeroFreeAux_a2del_rayCongruent_le hmn hx, hIx⟩

noncomputable def zeroFreeAux_a2del_rayClassProjection
    {m n : RayClassModulus F} (hmn : m ≤ n) :
    RayClassGroup n →* RayClassGroup m := by
  let hI : ClassFieldTheory.rayClassPrimeToIdeals n ≤
      ClassFieldTheory.rayClassPrimeToIdeals m := by
    intro I hI v hv
    exact hI v (Finsupp.support_mono hmn.1 hv)
  letI : (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo m).Normal :=
    Subgroup.normal_of_isMulCommutative _
  refine QuotientGroup.map (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo n)
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo m) (Subgroup.inclusion hI) ?_
  intro I hI'
  change (I : NumberFieldFractionalIdealGroup F) ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup n at hI'
  change (I : NumberFieldFractionalIdealGroup F) ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup m
  exact zeroFreeAux_a2del_rayPrincipalIdeals_antitone hmn hI'

theorem zeroFreeAux_a2del_primeCoprimeTo
    (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) :
    ArtinPrimitiveRoots.Hecke.IsCoprimeTo m v.asIdeal := by
  refine ⟨v.ne_bot, ?_⟩
  change ∀ w, w ∈ m.finitePart.support →
    FractionalIdeal.count F w
      ((ArtinPrimitiveRoots.Hecke.idealUnit v.asIdeal v.ne_bot :
        NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
  intro w hw
  have hwv : w ≠ v := by
    intro h
    exact hv (h ▸ hw)
  simpa [ArtinPrimitiveRoots.Hecke.idealUnit] using
    (FractionalIdeal.count_maximal_coprime F w (Ne.symm hwv))

theorem zeroFreeAux_a2del_liftedChar_prime_eq
    {m n : RayClassModulus F} (hmn : m ≤ n)
    (ψ : RayClassGroup m →* ℂˣ) (v : FinPlace F)
    (hv : v ∉ n.finitePart.support) :
    ArtinPrimitiveRoots.Hecke.charValue
        (ψ.comp (zeroFreeAux_a2del_rayClassProjection hmn)) v.asIdeal =
      ArtinPrimitiveRoots.Hecke.charValue ψ v.asIdeal := by
  classical
  have hvM : v ∉ m.finitePart.support := by
    intro h
    exact hv (Finsupp.support_mono hmn.1 h)
  have hcopM := zeroFreeAux_a2del_primeCoprimeTo m v hvM
  have hcopN := zeroFreeAux_a2del_primeCoprimeTo n v hv
  have hproj : zeroFreeAux_a2del_rayClassProjection hmn
      (ArtinPrimitiveRoots.Hecke.rayClass n v.asIdeal hcopN) =
        ArtinPrimitiveRoots.Hecke.rayClass m v.asIdeal hcopM := by
    simp [zeroFreeAux_a2del_rayClassProjection, ArtinPrimitiveRoots.Hecke.rayClass, hcopN]
    rfl
  simp only [ArtinPrimitiveRoots.Hecke.charValue, dif_pos hcopN, dif_pos hcopM,
    MonoidHom.comp_apply]
  rw [hproj]


end A2DeletionProofs
end DensityCoherence

end ArtinPrimitiveRoots.A2
