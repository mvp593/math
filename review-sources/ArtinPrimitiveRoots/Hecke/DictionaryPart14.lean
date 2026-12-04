import ArtinPrimitiveRoots.Hecke.DictionaryPart13

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

theorem heckeDictionaryAux_d2IdealIdelHom_prime (v : FinPlace F) :
    heckeDictionaryAux_d2IdealIdelHom (idealUnit v.asIdeal v.ne_bot) = heckeDictionaryAux_d2LocalUniformizerIdele v := by
  classical
  let I : NumberFieldFractionalIdealGroup F := idealUnit v.asIdeal v.ne_bot
  have hcoe : (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    simp [I, idealUnit]
  have hself : heckeDictionaryAux_d2IdealExponent I v = 1 := by
    rw [heckeDictionaryAux_d2IdealExponent, hcoe, FractionalIdeal.count_self]
  have hother (w : FinPlace F) (hw : w ≠ v) : heckeDictionaryAux_d2IdealExponent I w = 0 := by
    rw [heckeDictionaryAux_d2IdealExponent, hcoe]
    exact FractionalIdeal.count_maximal_coprime F w hw.symm
  have hprod : (∏ᶠ w : FinPlace F,
      heckeDictionaryAux_d2LocalUniformizerIdele w ^ heckeDictionaryAux_d2IdealExponent I w) = heckeDictionaryAux_d2LocalUniformizerIdele v := by
    calc
      (∏ᶠ w : FinPlace F, heckeDictionaryAux_d2LocalUniformizerIdele w ^ heckeDictionaryAux_d2IdealExponent I w) =
          heckeDictionaryAux_d2LocalUniformizerIdele v ^ heckeDictionaryAux_d2IdealExponent I v :=
        finprod_eq_single _ v (fun w hw => by rw [hother w hw]; simp)
      _ = heckeDictionaryAux_d2LocalUniformizerIdele v := by rw [hself]; simp
  change (∏ᶠ w : FinPlace F, heckeDictionaryAux_d2LocalUniformizerIdele w ^ heckeDictionaryAux_d2IdealExponent I w) = _
  exact hprod

open Classical in
/-- **DICT-2.** A finite-order idelic character with conductor dividing `𝔫 ≠ 0` is a character
of `Cl_𝔪(F)` for the modulus `𝔪` with finite part `𝔫` and all real places (for totally complex `F`
there are none), with the same prime values off `𝔫`.
Consumers: A2 `zf:row-conductor-family`, `zf:convexity`, `zf:small-rows`,
`zf:intermediate-rows` (numerator `L^S(w, χ_•(u))` from A1 `kummer_exists`), `prop:zero-density`
(`ω_u = η κ_u⁻¹`). -/
theorem exists_rayClass_of_heckeChar (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (n : Ideal (𝓞 F))
    (hn : n ≠ ⊥) (hc : χ.ConductorDvd n) :
    ∃ (m : RayClassModulus F) (ψ : RayClassGroup m →* ℂˣ),
      modulusIdeal m = n ∧ m.infinitePart = Finset.univ ∧
      ∀ v : FinPlace F, v ∉ m.finitePart.support → charValue ψ v.asIdeal = χ.primeValue v := by
  classical
  let m : RayClassModulus F := heckeDictionaryAux_rayModulusFromIdeal n hn
  have hmIdeal : modulusIdeal m = n := heckeDictionaryAux_modulusIdeal_rayModulusFromIdeal n hn
  have hmInf : m.infinitePart = Finset.univ := rfl
  have hcM : χ.ConductorDvd (modulusIdeal m) := by rw [hmIdeal]; exact hc
  have hglobal : rayPrincipalIdealSubgroup m ≤ (heckeDictionaryAux_d2IdealHeckeHom χ).ker := by
    rw [rayPrincipalIdealSubgroup, Subgroup.closure_le]
    rintro I ⟨x, hx, rfl⟩
    exact (MonoidHom.mem_ker).mpr
      (heckeDictionaryAux_d2IdealHeckeHom_one_of_ray χ hχ m hmInf hcM x hx)
  have hker : rayPrincipalIdealSubgroupInPrimeTo m ≤ (heckeDictionaryAux_d2RayIdealHeckeHom χ).ker := by
    intro P hP
    have hP' : (P : NumberFieldFractionalIdealGroup F) ∈ rayPrincipalIdealSubgroup m := by
      change (P : NumberFieldFractionalIdealGroup F) ∈ rayPrincipalIdealSubgroup m at hP
      exact hP
    have hval := MonoidHom.mem_ker.mp (hglobal hP')
    exact (MonoidHom.mem_ker).mpr (by simpa [heckeDictionaryAux_d2RayIdealHeckeHom] using hval)
  let ψ : RayClassGroup m →* ℂˣ :=
    QuotientGroup.lift (rayPrincipalIdealSubgroupInPrimeTo m)
      (heckeDictionaryAux_d2RayIdealHeckeHom χ) hker
  have hcop (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
      IsCoprimeTo m v.asIdeal := by
    refine ⟨v.ne_bot, ?_⟩
    intro w hw
    have hwv : w ≠ v := by
      intro hEq
      exact hv (hEq ▸ hw)
    simpa [idealUnit] using
      (FractionalIdeal.count_maximal_coprime F w hwv.symm)
  have hprimeRep (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
      heckeDictionaryAux_d2IdealHeckeHom χ (idealUnit v.asIdeal v.ne_bot) =
        χ.loc v (toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
          (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v))) := by
    change χ (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
      (heckeDictionaryAux_d2IdealIdelHom (idealUnit v.asIdeal v.ne_bot))) = _
    rw [heckeDictionaryAux_d2IdealIdelHom_prime]
    rfl
  have hUnramified (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
      χ.UnramifiedAt v := by
    intro u hu huinv
    have hval : Valued.v (u : v.adicCompletion F) = 1 :=
      heckeDictionaryAux_d2_local_unit_valued_eq_one v u hu huinv
    have hbound : Valued.v ((u : v.adicCompletion F) - 1) ≤ 1 := by
      calc
        Valued.v ((u : v.adicCompletion F) - 1) ≤
            max (Valued.v (u : v.adicCompletion F)) (Valued.v (1 : v.adicCompletion F)) :=
              Valuation.map_sub _ _ _
        _ ≤ 1 := by rw [hval]; simp
    have hexp : A1.idealExp v (modulusIdeal m) = 0 := by
      rw [idealExp_modulusIdeal]
      exact Finsupp.notMem_support_iff.mp hv
    exact hcM v u hu huinv (by simpa [hexp] using hbound)
  refine ⟨m, ψ, hmIdeal, hmInf, ?_⟩
  intro v hv
  let P : rayClassPrimeToIdeals m :=
    ⟨idealUnit v.asIdeal v.ne_bot, (hcop v hv).2⟩
  let π : (v.adicCompletion F)ˣ :=
    toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
      (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v))
  have hclass : rayClass m v.asIdeal (hcop v hv) = QuotientGroup.mk P := rfl
  have hψ : ψ (QuotientGroup.mk P) = χ.loc v π := by
    calc
      ψ (QuotientGroup.mk P) = heckeDictionaryAux_d2RayIdealHeckeHom χ P := by
        simp [ψ, heckeDictionaryAux_d2RayIdealHeckeHom]
      _ = heckeDictionaryAux_d2IdealHeckeHom χ (idealUnit v.asIdeal v.ne_bot) := rfl
      _ = χ.loc v π := by simpa [π] using hprimeRep v hv
  have hcharValue : charValue ψ v.asIdeal =
      ((ψ (rayClass m v.asIdeal (hcop v hv)) : ℂˣ) : ℂ) := by
    simp [charValue, hcop v hv]
  calc
    charValue ψ v.asIdeal =
        ((ψ (rayClass m v.asIdeal (hcop v hv)) : ℂˣ) : ℂ) := hcharValue
    _ = ((χ.loc v π : ℂˣ) : ℂ) := by
          exact congrArg (fun z : ℂˣ => (z : ℂ)) (by simpa [hclass] using hψ)
    _ = χ.primeValue v := by
      simp [HeckeChar.primeValue, hUnramified v hv, π]


end ArtinPrimitiveRoots.Dictionary
