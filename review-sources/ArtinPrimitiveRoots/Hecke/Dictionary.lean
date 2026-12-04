import ArtinPrimitiveRoots.Hecke.DictionaryPart18

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

/-- **DICT-P.** Every ray-class character is induced by a primitive one, at a modulus of norm
`conductorNorm η`.  Consumers: A2 `prop:zero-density` (the detector runs on the primitive
`L_F(s, ω_u)`), `lem:conductor-sieve` (family of distinct primitive characters with
`N𝔣 ≤ C₀U`; primitivity gives a primitive residue character and `|τ| = √N𝔮`). -/
theorem exists_primitive {m : RayClassModulus F} (η : RayClassGroup m →* ℂˣ) :
    ∃ (f : RayClassModulus F) (η' : RayClassGroup f →* ℂˣ),
      f ≤ m ∧ modulusNorm f = conductorNorm η ∧
      (∀ v : FinPlace F, v ∉ m.finitePart.support →
        charValue η v.asIdeal = charValue η' v.asIdeal) ∧
      ∀ n : RayClassModulus F, FactorsThrough η' n → n = f := by
  classical
  let normSet : Set ℕ :=
    {N | ∃ n : RayClassModulus F, FactorsThrough η n ∧ modulusNorm n = N}
  have hnormSet : normSet.Nonempty := by
    exact ⟨modulusNorm m, m, factorsThrough_self η, rfl⟩
  have hnormMem : conductorNorm η ∈ normSet := by
    simpa [conductorNorm, normSet] using Nat.sInf_mem hnormSet
  obtain ⟨f₀, hf₀, hf₀norm⟩ := hnormMem
  let weightSet : Set ℕ :=
    {w | ∃ n : RayClassModulus F, FactorsThrough η n ∧
      modulusNorm n = conductorNorm η ∧ heckeDictionaryAux_rayModulusWeight n = w}
  have hweightSet : weightSet.Nonempty := by
    exact ⟨heckeDictionaryAux_rayModulusWeight f₀, f₀, hf₀, hf₀norm, rfl⟩
  have hweightMem := Nat.sInf_mem hweightSet
  obtain ⟨f, hf, hfnorm, hfweight⟩ := hweightMem
  obtain ⟨η', hηeq⟩ := exists_rayClassChar_of_factorsThrough hf.1 η hf
  have hcop (q : FinPlace F) (hq : q ∉ m.finitePart.support) :
      IsCoprimeTo m q.asIdeal := by
    refine ⟨q.ne_bot, ?_⟩
    intro w hw
    exact (primeToRayIdeal m q hq).property w hw
  have hcopF (q : FinPlace F) (hq : q ∉ m.finitePart.support) :
      IsCoprimeTo f q.asIdeal := by
    have hqF : q ∉ f.finitePart.support := by
      intro hq'
      exact hq (Finsupp.support_mono hf.1.1 hq')
    refine ⟨q.ne_bot, ?_⟩
    intro w hw
    exact (primeToRayIdeal f q hqF).property w hw
  have hprimeClass (q : FinPlace F) (hq : q ∉ m.finitePart.support) :
      η (rayClass m q.asIdeal (hcop q hq)) =
        η' (rayClass f q.asIdeal (hcopF q hq)) := by
    let Pm := primeToRayIdeal m q hq
    have hqF : q ∉ f.finitePart.support := by
      intro hq'
      exact hq (Finsupp.support_mono hf.1.1 hq')
    let Pf := primeToRayIdeal f q hqF
    have hclassM : rayClass m q.asIdeal (hcop q hq) = QuotientGroup.mk Pm := rfl
    have hclassF : rayClass f q.asIdeal (hcopF q hq) = QuotientGroup.mk Pf := rfl
    have hmap : rayClassMap hf.1 (QuotientGroup.mk Pm) = QuotientGroup.mk Pf := by
      rw [rayClassMap_apply_mk]
      congr 1
    have hηprime := DFunLike.congr_fun hηeq (QuotientGroup.mk Pm)
    simpa [MonoidHom.comp_apply, hclassM, hclassF, hmap] using hηprime
  refine ⟨f, η', hf.1, hfnorm, ?_, ?_⟩
  · intro q hq
    have hvalue := hprimeClass q hq
    simp only [charValue, dif_pos (hcop q hq), dif_pos (hcopF q hq)]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hvalue
  · intro n hn
    have hηFactorsN : FactorsThrough η n := by
      refine ⟨⟨le_trans hn.1.1 hf.1.1, Finset.Subset.trans hn.1.2 hf.1.2⟩, ?_⟩
      intro x hx hI
      have hIF : toPrincipalIdeal (𝓞 F) F x ∈ rayClassPrimeToIdeals f := by
        intro q hq
        exact hI q (Finsupp.support_mono hf.1.1 hq)
      let Pm : rayClassPrimeToIdeals m := ⟨toPrincipalIdeal (𝓞 F) F x, hI⟩
      let Pf : rayClassPrimeToIdeals f := ⟨toPrincipalIdeal (𝓞 F) F x, hIF⟩
      have hmap : rayClassMap hf.1 (QuotientGroup.mk Pm) = QuotientGroup.mk Pf := by
        rw [rayClassMap_apply_mk]
        congr 1
      have hηprime := DFunLike.congr_fun hηeq (QuotientGroup.mk Pm)
      have hηvalue : η (QuotientGroup.mk Pm) = η' (QuotientGroup.mk Pf) := by
        calc
          η (QuotientGroup.mk Pm) =
              η' (rayClassMap hf.1 (QuotientGroup.mk Pm)) := by
            simpa [MonoidHom.comp_apply] using hηprime
          _ = η' (QuotientGroup.mk Pf) := congrArg η' hmap
      change η (QuotientGroup.mk Pm) = 1
      rw [hηvalue]
      exact hn.2 x hx hIF
    have hnormLower : conductorNorm η ≤ modulusNorm n :=
      Nat.sInf_le ⟨n, hηFactorsN, rfl⟩
    have hnormUpper : modulusNorm n ≤ modulusNorm f := heckeDictionaryAux_modulusNorm_mono hn.1
    have hnormEq : modulusNorm n = conductorNorm η := by
      rw [hfnorm] at hnormUpper
      exact le_antisymm hnormUpper hnormLower
    have hnWeight : heckeDictionaryAux_rayModulusWeight n ∈ weightSet :=
      ⟨n, hηFactorsN, hnormEq, rfl⟩
    have hweightLower : heckeDictionaryAux_rayModulusWeight f ≤ heckeDictionaryAux_rayModulusWeight n := by
      rw [hfweight]
      exact Nat.sInf_le hnWeight
    by_contra hne
    have hweightStrict := heckeDictionaryAux_rayModulusWeight_strict_mono hn.1 hne
    omega

/-- A primitive inducer of a nontrivial character is nontrivial. -/
theorem primitive_inducer_ne_one {m f : RayClassModulus F}
    (hfm : f ≤ m) (η : RayClassGroup m →* ℂˣ) (ψ : RayClassGroup f →* ℂˣ)
    (hη : η ≠ 1)
    (hprime : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      charValue η v.asIdeal = charValue ψ v.asIdeal) : ψ ≠ 1 := by
  intro hψ
  have hcopM (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
      IsCoprimeTo m v.asIdeal := by
    refine ⟨v.ne_bot, ?_⟩
    intro w hw
    exact (primeToRayIdeal m v hv).property w hw
  have hcopF (v : FinPlace F) (hv : v ∉ m.finitePart.support) :
      IsCoprimeTo f v.asIdeal := by
    have hvF : v ∉ f.finitePart.support := by
      intro hvF
      exact hv (Finsupp.support_mono hfm.1 hvF)
    refine ⟨v.ne_bot, ?_⟩
    intro w hw
    exact (primeToRayIdeal f v hvF).property w hw
  have hchar : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      charValue η v.asIdeal = charValue (1 : RayClassGroup m →* ℂˣ) v.asIdeal := by
    intro v hv
    have hval := hprime v hv
    rw [hψ] at hval
    simpa [charValue, hcopM v hv, hcopF v hv] using hval
  have hηone : η = (1 : RayClassGroup m →* ℂˣ) :=
    rayClassChar_eq_of_charValue η 1 m.finitePart.support hchar
  exact hη hηone


end ArtinPrimitiveRoots.Dictionary
