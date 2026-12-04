import ArtinPrimitiveRoots.A2.Reflection.NodesPart009


/-!
# Section 4: row replacement, moving twists, S-characters, and the finite mask
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
/-- **rf:moving-twist** (04-reflection.tex:37-49).  The zeroth-power convention is A1's masked
`chiPow`, so a shared prime makes both sides vanish. -/
theorem rf_moving_twist
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd)
    (r : ReflectionRow S) (J : Ideal (𝓞 F)) (hJ : S.IsExterior J)
    (a : Fˣ) (ha : S.IsGen (a : F) J ∧ Bd.Allowed a) :
    ArtinPrimitiveRoots.A1.chiIdealPow D J (rowElement S r : F) 1 =
    ArtinPrimitiveRoots.A1.chiIdealPow D J ((rowEpsilon S bc r : Fˣ) : F) 1 *
        (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F,
          if P.asIdeal ∣ r.ideal.1 then
            ArtinPrimitiveRoots.A1.chiPow D P (a : F) (rowPrimeExponent S r P)
          else 1) := by
  classical
  let I := r.ideal.1
  let ε := rowEpsilon S bc r
  let b := bc.gen r.ideal
  have hI : S.IsExterior I := r.ideal.2
  have hI0 : I ≠ ⊥ := r.ideal.2.1
  have hεgen : rowElement S r = ε * b :=
    Classical.choose_spec (exists_rowUnit S bc r)
  have hb : S.IsGen (b : F) I ∧ Bd.Allowed b := bc.gen_spec r.ideal
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hxy (P : ArtinPrimitiveRoots.A1.FinPlace F) (hPJ : P.asIdeal ∣ J) :
      P.valuation F ((ε : Fˣ) : F) ≤ 1 ∧ P.valuation F (b : F) ≤ 1 := by
    have hP : P ∉ S.Sf := by
      intro hP
      exact hJ.2 P hP (Ideal.dvd_iff_le.mp hPJ)
    refine ⟨?_, ?_⟩
    · simpa [ε.property P hP]
    · have hval := reflectionNodeAux_rf_gen_valuation S I b hb.1 P hP
      have hle :
          WithZero.exp (-(ArtinPrimitiveRoots.A1.idealExp P I : ℤ)) ≤ 1 := by
        rw [← WithZero.exp_zero]
        have hn : (0 : ℤ) ≤ (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) :=
          by exact_mod_cast (Nat.zero_le (ArtinPrimitiveRoots.A1.idealExp P I))
        exact WithZero.exp_le_exp.mpr (neg_nonpos.mpr hn)
      simpa [hval] using hle
  have hfactorBase :=
    SB.ideal_element_mul J hJ ((ε : Fˣ) : F) (b : F) 1 hxy
  have hfactor :
      ArtinPrimitiveRoots.A1.chiIdealPow D J (rowElement S r : F) 1 =
        ArtinPrimitiveRoots.A1.chiIdealPow D J ((ε : Fˣ) : F) 1 *
          ArtinPrimitiveRoots.A1.chiIdealPow D J (b : F) 1 := by
    rw [hεgen]
    exact hfactorBase
  by_cases hcop : IsCoprime I J
  · have hrecip := reflectionNodeAux_rf_ideal_symbol_reciprocity D S H Bd I J hI hJ a b ha hb hcop
    have hrowProduct :
        (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F,
          if P.asIdeal ∣ I then
            ArtinPrimitiveRoots.A1.chiPow D P (a : F) (rowPrimeExponent S r P)
          else 1) = ArtinPrimitiveRoots.A1.chiIdealPow D I (a : F) 1 := by
      rw [reflectionNodeAux_rf_chiIdealPow_finprod D I hI0 (a : F) 1]
      apply finprod_congr
      intro P
      by_cases hdiv : P.asIdeal ∣ I
      · have hP : P ∉ S.Sf := by
          intro hP
          exact hI.2 P hP (Ideal.dvd_iff_le.mp hdiv)
        have hnotJ : ¬P.asIdeal ∣ J := by
          intro hdivJ
          exact P.irreducible.not_isUnit (hcop.isUnit_of_dvd' hdiv hdivJ)
        have hresA := reflectionNodeAux_rf_residue_ne_zero_of_gen_not_dvd D S SB J a ha.1 P hP hnotJ
        have hexpRow : rowPrimeExponent S r P =
            (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) % 6 := by
          unfold rowPrimeExponent rowExponentModSix
          rw [FractionalIdeal.count_coe F P hI0]
          rfl
        rw [if_pos hdiv, if_pos hdiv, hexpRow]
        simp only [one_mul]
        exact reflectionNodeAux_rf_chiPow_mod_six D S SB P (a : F)
          (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) hresA
      · simp [hdiv]
    calc
      ArtinPrimitiveRoots.A1.chiIdealPow D J (rowElement S r : F) 1 =
          ArtinPrimitiveRoots.A1.chiIdealPow D J ((ε : Fˣ) : F) 1 *
            ArtinPrimitiveRoots.A1.chiIdealPow D J (b : F) 1 := hfactor
      _ = ArtinPrimitiveRoots.A1.chiIdealPow D J ((ε : Fˣ) : F) 1 *
            ArtinPrimitiveRoots.A1.chiIdealPow D I (a : F) 1 := by rw [hrecip]
      _ = ArtinPrimitiveRoots.A1.chiIdealPow D J ((ε : Fˣ) : F) 1 *
            (∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F,
              if P.asIdeal ∣ I then
                ArtinPrimitiveRoots.A1.chiPow D P (a : F) (rowPrimeExponent S r P)
              else 1) := by rw [← hrowProduct]
  · have hnotcop_sup : I ⊔ J ≠ ⊤ := by
      intro htop
      exact hcop (Ideal.isCoprime_iff_sup_eq.mpr htop)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) hnotcop_sup
    have hMbot : M ≠ ⊥ := by
      intro hbot
      apply hI.1
      apply le_antisymm
      · exact (le_trans le_sup_left hle).trans_eq hbot
      · exact bot_le
    let P : ArtinPrimitiveRoots.A1.FinPlace F := ⟨M, hM.isPrime, hMbot⟩
    have hPI : P.asIdeal ∣ I := Ideal.dvd_iff_le.mpr (le_trans le_sup_left hle)
    have hPJ : P.asIdeal ∣ J := Ideal.dvd_iff_le.mpr (le_trans le_sup_right hle)
    have hP : P ∉ S.Sf := by
      intro hP
      exact hI.2 P hP (Ideal.dvd_iff_le.mp hPI)
    have hrowgen : S.IsGen (rowElement S r : F) I := by
      simpa [rowElement] using r.generates
    have hresRow := reflectionNodeAux_rf_residue_zero_of_gen D S SB I (rowElement S r) hrowgen P hP hPI
    have hresB := reflectionNodeAux_rf_residue_zero_of_gen D S SB I b hb.1 P hP hPI
    have hresA := reflectionNodeAux_rf_residue_zero_of_gen D S SB J a ha.1 P hP hPJ
    have hzeroB := reflectionNodeAux_rf_chiIdealPow_zero_of_prime D J hJ.1 P hPJ (b : F) hresB 1
    have hzeroL : ArtinPrimitiveRoots.A1.chiIdealPow D J (rowElement S r : F) 1 = 0 := by
      rw [hfactor, hzeroB]
      simp
    have hzeroR := reflectionNodeAux_rf_twistProduct_zero D I hI0 (a : F)
      (fun Q => rowPrimeExponent S r Q) P hPI hresA
    rw [hzeroL, hzeroR]
    simp

/-- **def:rf-S-character** (04-reflection.tex:51-65): `λ_ε(y)=H_S(ε,y)⁻¹`. -/
def lambdaEpsilon (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (ε : S.US) (y : S.FSˣ) : ℂ :=
  D.σ0 (((S.HS H (S.diagU ε) y)⁻¹ : Fˣ) : F)

/-- **def:rf-S-character** (04-reflection.tex:56-65): `L_υ=L_S·λ_ε` for the chosen representative
of the class `υ`. -/
def rfSCharacter (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (ϑ : ArtinPrimitiveRoots.A1.HeckeChar F) (ε : S.US) (y : S.FSˣ) : ℂ :=
  S.LS ϑ y * lambdaEpsilon D S H ε y

/-- **rf:S-character-identity** (04-reflection.tex:58-65). Includes the allowed-generator
identity, triviality on `U_S`, and dependence only on the class modulo `U_S^6`. Corrected per
sol-gate-a2 to require the combined character to be unramified outside `S`. -/
theorem rf_S_character_identity
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (A : ArtinPrimitiveRoots.A1.AddCharData F)
    (Λ G η : ArtinPrimitiveRoots.A1.HeckeChar F)
    (hΛG : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      ∀ p : Fˣ, S.IsGen (p : F) v.asIdeal → Bd.Allowed p →
        ArtinPrimitiveRoots.A1.gamma D S A 1 v.asIdeal p *
          ArtinPrimitiveRoots.A1.gamma D S A 2 v.asIdeal p =
            -(Λ.primeValue v * G.primeValue v))
    (ε : S.US)
    (houtside : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      (ArtinPrimitiveRoots.A1.vartheta Λ G η).UnramifiedAt v) :
    (∀ (J : Ideal (𝓞 F)) (hJ : S.IsExterior J) (a : Fˣ),
      S.IsGen (a : F) J → Bd.Allowed a →
      rfSCharacter D S H (ArtinPrimitiveRoots.A1.vartheta Λ G η) ε (S.diagU a) =
        (ArtinPrimitiveRoots.A1.vartheta Λ G η).idealValue J *
          ArtinPrimitiveRoots.A1.chiIdealPow D J ((ε : Fˣ) : F) 1) ∧
    (∀ γ : S.US, lambdaEpsilon D S H ε (S.diagU γ) = 1) ∧
    (∀ ε' : S.US, unitSixClass S ε' = unitSixClass S ε →
      ∀ y : S.FSˣ, lambdaEpsilon D S H ε' y = lambdaEpsilon D S H ε y) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro J hJ a hgen hallowed
    change S.LS (ArtinPrimitiveRoots.A1.vartheta Λ G η) (S.diagU a) *
        D.σ0 (((S.HS H (S.diagU ε) (S.diagU a))⁻¹ : Fˣ) : F) = _
    have hLS := ArtinPrimitiveRoots.A2.rf_heckeChar_idealValue_eq_LS_of_gen
      D S (ArtinPrimitiveRoots.A1.vartheta Λ G η) houtside J a hgen
    rw [hLS]
    have hsymbol := ArtinPrimitiveRoots.A1.unit_symbol D S H Bd J hJ a ε
      ⟨hgen, hallowed⟩ ε.property
    rw [← hsymbol]
  · intro γ
    have hrepr (u : S.US) (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
        ∃ n : 𝓞 F, ∃ d : v.asIdeal.primeCompl,
          ((u : Fˣ) : F) * algebraMap (𝓞 F) F (d : 𝓞 F) = algebraMap (𝓞 F) F n ∧
            n ∉ v.asIdeal := by
      have huval : v.valuation F ((u : Fˣ) : F) = 1 := u.property v hv
      obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer ((u : Fˣ) : F)
        (le_of_eq huval)
      have hdval : v.valuation F (algebraMap (𝓞 F) F (d : 𝓞 F)) = 1 := by
        rw [v.valuation_eq_one_iff_notMem]
        exact d.2
      have hnval : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
        rw [← hnd, map_mul, huval, hdval, one_mul]
      exact ⟨n, d, hnd, (v.valuation_eq_one_iff_notMem).mp hnval⟩
    have hcountInt (v : ArtinPrimitiveRoots.A1.FinPlace F) (m : 𝓞 F) (hm : m ≠ 0)
        (hmval : v.valuation F (algebraMap (𝓞 F) F m) = 1) :
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
            (algebraMap (𝓞 F) F m)) = 0 := by
      have hnot : m ∉ v.asIdeal := (v.valuation_eq_one_iff_notMem).mp hmval
      have hJ : Ideal.span {m} ≠ ⊥ := by
        intro h
        exact hm (Ideal.span_singleton_eq_bot.mp h)
      have hfac : (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {m})).factors = 0 := by
        by_contra hne
        have hdvd : v.asIdeal ∣ Ideal.span {m} :=
          (Associates.count_ne_zero_iff_dvd hJ v.irreducible).mp hne
        exact hnot ((Ideal.dvd_span_singleton).mp hdvd)
      rw [← FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.count_coe F v hJ]
      exact_mod_cast hfac
    have hcount (u : S.US) (v : ArtinPrimitiveRoots.A1.FinPlace F)
        (hv : v ∉ S.Sf) :
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
            ((u : Fˣ) : F)) = 0 := by
      obtain ⟨n, d, hnd, hnnot⟩ := hrepr u v hv
      have hdm : (d : 𝓞 F) ≠ 0 := by
        intro hd
        exact d.2 (by simpa [hd] using (Ideal.zero_mem v.asIdeal))
      have hmapd : algebraMap (𝓞 F) F (d : 𝓞 F) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (𝓞 F) F)
          (IsFractionRing.injective (𝓞 F) F)).mpr hdm
      have hnm : n ≠ 0 := by
        intro hn
        rw [hn, map_zero] at hnd
        exact (mul_ne_zero (Units.ne_zero (u : Fˣ)) hmapd) hnd
      have hdval : v.valuation F (algebraMap (𝓞 F) F (d : 𝓞 F)) = 1 := by
        rw [v.valuation_eq_one_iff_notMem]
        exact d.2
      have hnval : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
        rw [← hnd, map_mul, u.property v hv, hdval, one_mul]
      have hcntd := hcountInt v d hdm hdval
      have hcntn := hcountInt v n hnm hnval
      have hspan :
          FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((u : Fˣ) : F) *
              FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
                (algebraMap (𝓞 F) F (d : 𝓞 F)) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
              (algebraMap (𝓞 F) F n) := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, hnd]
      have hcounts := congrArg (FractionalIdeal.count F v) hspan
      have hsu :
          FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((u : Fˣ) : F) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr
          (Units.ne_zero (u : Fˣ))
      have hsd :
          FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
            (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr hmapd
      rw [FractionalIdeal.count_mul F v hsu hsd,
        hcntd, hcntn, add_zero] at hcounts
      exact hcounts
    have hres (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
        ArtinPrimitiveRoots.A1.residue v ((ε : Fˣ) : F) ≠ 0 := by
      obtain ⟨n, d, hnd, hnnot⟩ := hrepr ε v hv
      have huval : v.valuation F ((ε : Fˣ) : F) = 1 := ε.property v hv
      let h : ∃ ab : 𝓞 F × 𝓞 F, ab.2 ∉ v.asIdeal ∧
          ((ε : Fˣ) : F) * algebraMap (𝓞 F) F ab.2 = algebraMap (𝓞 F) F ab.1 :=
        ⟨(n, d), d.2, hnd⟩
      letI : v.asIdeal.IsMaximal := v.isMaximal
      letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      unfold ArtinPrimitiveRoots.A1.residue
      rw [dif_pos h]
      have hdval : v.valuation F (algebraMap (𝓞 F) F h.choose.2) = 1 := by
        rw [v.valuation_eq_one_iff_notMem]
        exact h.choose_spec.1
      have hnval : v.valuation F (algebraMap (𝓞 F) F h.choose.1) = 1 := by
        rw [← h.choose_spec.2, map_mul, huval, hdval, one_mul]
      have hnum : Ideal.Quotient.mk v.asIdeal h.choose.1 ≠ 0 := by
        intro hq
        exact ((v.valuation_eq_one_iff_notMem).mp hnval)
          (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      have hden : Ideal.Quotient.mk v.asIdeal h.choose.2 ≠ 0 := by
        intro hq
        exact h.choose_spec.1 (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      exact mul_ne_zero hnum (inv_ne_zero hden)
    have houtside (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
        H.hilb v (ArtinPrimitiveRoots.A1.toLoc v (ε : Fˣ))
          (ArtinPrimitiveRoots.A1.toLoc v (γ : Fˣ)) = 1 := by
      have h6 : (6 : 𝓞 F) ∉ v.asIdeal := by
        intro h
        exact hv (S.over6 v h)
      have ht := H.tame v h6 (ε : Fˣ) (γ : Fˣ) (hres v hv)
      apply Subtype.ext
      simpa [hcount γ v hv] using ht
    let f : ArtinPrimitiveRoots.A1.FinPlace F → rootsOfUnity 6 F := fun v =>
      H.hilb v (ArtinPrimitiveRoots.A1.toLoc v (ε : Fˣ))
        (ArtinPrimitiveRoots.A1.toLoc v (γ : Fˣ))
    have hsupp : Function.mulSupport f ⊆ S.Sf := by
      intro v hv
      change f v ≠ 1 at hv
      by_contra hvS
      exact hv (by simpa [f] using houtside v hvS)
    have hcomp (v : S.Sf) (a : Fˣ) :
        S.compU v (S.diagU a) = ArtinPrimitiveRoots.A1.toLoc v.1 a := by
      ext
      rfl
    have hprodS : (∏ᶠ v : ArtinPrimitiveRoots.A1.FinPlace F, f v) =
        S.HS H (S.diagU ε) (S.diagU γ) := by
      calc
        (∏ᶠ v : ArtinPrimitiveRoots.A1.FinPlace F, f v) = ∏ v ∈ S.Sf, f v :=
          finprod_eq_prod_of_mulSupport_subset f hsupp
        _ = ∏ v ∈ S.Sf.attach, f v := (Finset.prod_attach S.Sf f).symm
        _ = S.HS H (S.diagU ε) (S.diagU γ) := by
          unfold ArtinPrimitiveRoots.A1.SData.HS
          simp [f, hcomp]
    have hglobal := H.product_formula (ε : Fˣ) (γ : Fˣ)
    have hHS : S.HS H (S.diagU ε) (S.diagU γ) = 1 := by
      rw [← hprodS]
      exact hglobal.2
    simp [lambdaEpsilon, hHS]
  · intro ε' hclass y
    have hmem : ε' / ε ∈ Gamma S := by
      exact (QuotientGroup.eq_iff_div_mem).mp (by simpa [unitSixClass] using hclass)
    obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp hmem
    have hu' : u ^ 6 = ε' / ε := by
      simpa [sixthPowerOnUS] using hu
    have heps : ε' = ε * u ^ 6 := by
      calc
        ε' = ε * (ε' / ε) := (mul_div_cancel ε ε').symm
        _ = ε * u ^ 6 := by rw [← hu']
    have hmulHS (x z : S.FSˣ) :
        S.HS H (x * z) y = S.HS H x y * S.HS H z y := by
      unfold ArtinPrimitiveRoots.A1.SData.HS
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      exact H.mul_left v.1 (S.compU v x) (S.compU v z) (S.compU v y)
    have hsixHS (x : S.FSˣ) : S.HS H (x ^ 6) y = 1 := by
      unfold ArtinPrimitiveRoots.A1.SData.HS
      apply Finset.prod_eq_one
      intro v hv
      exact H.sixth_power v.1 (S.compU v (x ^ 6)) (S.compU v y)
        ⟨S.compU v x, by simp [ArtinPrimitiveRoots.A1.SData.compU]⟩
    have hdiag : S.diagU ((ε * u ^ 6 : S.US) : Fˣ) =
        S.diagU (ε : Fˣ) * (S.diagU (u : Fˣ)) ^ 6 := by
      change S.diagU ((ε : Fˣ) * (u : Fˣ) ^ 6) =
        S.diagU (ε : Fˣ) * (S.diagU (u : Fˣ)) ^ 6
      rw [map_mul, map_pow]
    have hhs : S.HS H (S.diagU ε') y = S.HS H (S.diagU ε) y := by
      rw [heps, hdiag, hmulHS, hsixHS, mul_one]
    simp [lambdaEpsilon, hhs]



end ArtinPrimitiveRoots.A2
