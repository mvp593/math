import ArtinPrimitiveRoots.Hecke.DictionaryPart8

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

theorem normalizedFactor_not_mem_support {m : RayClassModulus F}
    {I : Ideal (𝓞 F)} (hI : IsCoprimeTo m I) {P : Ideal (𝓞 F)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    ∃ v : FinPlace F, v.asIdeal = P ∧ v ∉ m.finitePart.support := by
  rcases hI with ⟨hI0, hcop⟩
  have hP' := (Ideal.mem_normalizedFactors_iff hI0).1 hP
  have hP0 : P ≠ ⊥ := by
    intro hzero
    apply hI0
    exact le_antisymm (hzero ▸ hP'.2) bot_le
  let v : FinPlace F := ⟨P, hP'.1, hP0⟩
  refine ⟨v, rfl, ?_⟩
  intro hv
  have hcountI : FractionalIdeal.count F v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
    simpa [idealUnit] using hcop v hv
  rw [FractionalIdeal.count_coe F v hI0,
    Ideal.count_associates_factors_eq hI0 v.isPrime v.ne_bot] at hcountI
  have hcountZero : Multiset.count v.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
    exact_mod_cast hcountI
  have hcountpos : 0 < Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) :=
    Multiset.count_pos.mpr hP
  have hcountpos' : 0 < Multiset.count v.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors I) := by
    simpa [v] using hcountpos
  omega

theorem charValue_eq_zero_of_mem_support {m : RayClassModulus F}
    (η : RayClassGroup m →* ℂˣ) {v : FinPlace F}
    (hv : v ∈ m.finitePart.support) : charValue η v.asIdeal = 0 := by
  classical
  have hnot : ¬ IsCoprimeTo m v.asIdeal := by
    rintro ⟨hI0, hcop⟩
    have hcount : FractionalIdeal.count F v
        (idealUnit v.asIdeal hI0 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 :=
      hcop v hv
    have hcount' : FractionalIdeal.count F v
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 1 :=
      FractionalIdeal.count_self F v
    have : (0 : ℤ) = 1 := by simpa [idealUnit] using hcount.symm.trans hcount'
    omega
  simp [charValue, hnot]

/-- Ideal values agree on ideals prime to `𝔪` (multiplicativity on both sides).
Consumer: A1 `Bm` / A2 `lem:reflection-theta-representation` (`ϑ(𝔄)` with `ϑ` built from `χ`). -/
theorem idealValue_eq_charValue {m : RayClassModulus F} (η : RayClassGroup m →* ℂˣ)
    (χ : HeckeChar F) (hχ : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v = charValue η v.asIdeal)
    (I : Ideal (𝓞 F)) (hI : IsCoprimeTo m I) : χ.idealValue I = charValue η I := by
  classical
  rcases hI with ⟨hI0, hcop⟩
  let fs := UniqueFactorizationMonoid.normalizedFactors I
  have hfactor (P : Ideal (𝓞 F)) (hP : P ∈ fs) :
      (if h : P.IsPrime ∧ P ≠ ⊥ then χ.primeValue ⟨P, h.1, h.2⟩ else 1) =
        charValue η P := by
    have hP' := (Ideal.mem_normalizedFactors_iff hI0).1 hP
    obtain ⟨v, hvP, hv⟩ := normalizedFactor_not_mem_support ⟨hI0, hcop⟩ hP
    have hP0 : P ≠ ⊥ := by rw [← hvP]; exact v.ne_bot
    have hval := (hχ v hv).2
    have hpair : P.IsPrime ∧ P ≠ ⊥ := ⟨hP'.1, hP0⟩
    rw [dif_pos hpair]
    have hv' : (⟨P, hpair.1, hpair.2⟩ : FinPlace F) = v :=
      HeightOneSpectrum.ext hvP.symm
    rw [hv']
    simpa [hvP] using hval
  have hcharTop : charValue η (⊤ : Ideal (𝓞 F)) = 1 := by
    classical
    have htop : IsCoprimeTo m (⊤ : Ideal (𝓞 F)) := by
      refine ⟨by simp, ?_⟩
      intro v hv
      simpa [idealUnit] using FractionalIdeal.count_one F v
    have hunitTop : idealUnit (⊤ : Ideal (𝓞 F)) htop.1 = 1 := by
      apply Units.ext
      simp [idealUnit]
    have hclassTop : rayClass m ⊤ htop = 1 := by
      have hsub : (⟨idealUnit ⊤ htop.1, htop.2⟩ : rayClassPrimeToIdeals m) = 1 := by
        apply Subtype.ext
        exact hunitTop
      simp [rayClass, hsub]
    simp [charValue, htop, hclassTop]
  have hprodChar (s : Multiset (Ideal (𝓞 F))) :
      (s.map (charValue η)).prod = charValue η s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp [hcharTop]
    | cons P s ih => simp [Hecke.charValue_mul, ih]
  calc
    χ.idealValue I = (fs.map fun P =>
        if h : P.IsPrime ∧ P ≠ ⊥ then χ.primeValue ⟨P, h.1, h.2⟩ else 1).prod := rfl
    _ = (fs.map (charValue η)).prod := by
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun P hP => hfactor P hP)
    _ = charValue η fs.prod := hprodChar fs
    _ = charValue η I := by rw [Ideal.prod_normalizedFactors_eq_self hI0]

open Classical in
/-- The partial L-series as an Euler product in A1's prime values (from
`Hecke.LSeriesRay_eulerProduct`).  Consumer: every place where the paper writes `L^S(·, χ)`
(A2 `prop:euler-product`, `zf:principal-row`, `prop:zero-density`). -/
theorem LSeriesRay_hasProd_primeValue {m : RayClassModulus F} (η : RayClassGroup m →* ℂˣ)
    (χ : HeckeChar F) (hχ : ∀ v : FinPlace F, v ∉ m.finitePart.support →
      χ.UnramifiedAt v ∧ χ.primeValue v = charValue η v.asIdeal) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace F => if v ∈ m.finitePart.support then (1 : ℂ) else
      (1 - χ.primeValue v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹)
      (LSeriesRay η s) := by
  have heuler := Hecke.LSeriesRay_eulerProduct η hs
  apply heuler.congr_fun
  intro v
  by_cases hv : v ∈ m.finitePart.support
  · simp [hv, charValue_eq_zero_of_mem_support η hv]
  · simp [hv, (hχ v hv).2]

theorem heckeDictionaryAux_heckeLoc_eq_of_primeValue (χ χ' : HeckeChar F) (v : FinPlace F)
    (hχ : χ.UnramifiedAt v) (hχ' : χ'.UnramifiedAt v)
    (hprime : χ.primeValue v = χ'.primeValue v) (u : (v.adicCompletion F)ˣ) :
    χ.loc v u = χ'.loc v u := by
  classical
  let π : (v.adicCompletion F)ˣ :=
    toLoc v (Units.mk0 (unif v) (unif_ne_zero v))
  have hπ : χ.loc v π = χ'.loc v π := by
    apply Units.ext
    simpa [HeckeChar.primeValue, hχ, hχ', π] using hprime
  have hunif : v.valuation F (unif v) = WithZero.exp (-1 : ℤ) := by
    simpa [unif] using (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    calc
      Valued.v (π : v.adicCompletion F) =
          Valued.v (algebraMap F (v.adicCompletion F) (unif v)) := by
            simp [π, toLoc]
      _ = v.valuation F (unif v) := v.valuedAdicCompletion_eq_valuation' (unif v)
      _ = WithZero.exp (-1 : ℤ) := hunif
  have hval : Valued.v (u : v.adicCompletion F) ≠ 0 := by simpa using u.ne_zero
  let k : ℤ := -WithZero.log (Valued.v (u : v.adicCompletion F))
  have hpow : Valued.v ((π ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      Valued.v (u : v.adicCompletion F) := by
    calc
      Valued.v ((π ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
          Valued.v (π : v.adicCompletion F) ^ k := by simp
      _ = WithZero.exp (-k) := by
        rw [hπval]
        simpa [k] using (WithZero.exp_zsmul k (-1 : ℤ)).symm
      _ = Valued.v (u : v.adicCompletion F) := by
        simp [k, WithZero.exp_log hval]
  let u₀ : (v.adicCompletion F)ˣ := u * (π ^ k)⁻¹
  have hu₀val : Valued.v (u₀ : v.adicCompletion F) = 1 := by
    dsimp [u₀]
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hpow]
    exact mul_inv_cancel₀ hval
  have hu₀int : (u₀ : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hu₀val.le
  have hu₀invint : ((u₀⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      Units.val_inv_eq_inv_val, map_inv₀, hu₀val]
    simp
  have hχ₀ := hχ u₀ hu₀int hu₀invint
  have hχ'₀ := hχ' u₀ hu₀int hu₀invint
  have hπpow : χ.loc v (π ^ k) = χ'.loc v (π ^ k) := by
    simpa only [map_zpow] using congrArg (fun z : ℂˣ => z ^ k) hπ
  have hdecomp : u₀ * π ^ k = u := by
    dsimp [u₀]
    group
  calc
    χ.loc v u = χ.loc v (u₀ * π ^ k) := congrArg (χ.loc v) hdecomp.symm
    _ = χ.loc v u₀ * χ.loc v (π ^ k) := map_mul _ _ _
    _ = 1 * χ'.loc v (π ^ k) := by rw [hχ₀, hπpow]
    _ = χ'.loc v u₀ * χ'.loc v (π ^ k) := by rw [hχ'₀]
    _ = χ'.loc v (u₀ * π ^ k) := (map_mul _ _ _).symm
    _ = χ'.loc v u := congrArg (χ'.loc v) hdecomp


end ArtinPrimitiveRoots.Dictionary
