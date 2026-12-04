import ArtinPrimitiveRoots.A2.Reflection.NodesPart001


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
lemma reflectionNodeAux_rf_qs_isGen_mem_R {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    {I : Ideal (𝓞 F)} {c : F} (hc : S.IsGen c I) : c ∈ S.R := by
  change ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
    HeightOneSpectrum.valuation F v c ≤ 1
  intro v hv
  have hcount : 0 ≤ FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
    rw [hc.2.2 v hv]
    exact FractionalIdeal.count_coe_nonneg F v I
  have hlog : WithZero.log (HeightOneSpectrum.valuation F v c) ≤ 0 := by
    rw [reflectionNodeAux_rf_qs_count_spanSingleton_log v c hc.2.1] at hcount
    linarith
  simpa using WithZero.le_exp_of_log_le hlog

lemma reflectionNodeAux_rf_qs_idealExp_ne_zero_iff_dvd (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) :
    ArtinPrimitiveRoots.A1.idealExp v J ≠ 0 ↔ v.asIdeal ∣ J := by
  have hJ0 : J ≠ 0 := by simpa [Ideal.zero_eq_bot] using hJ
  exact Associates.count_ne_zero_iff_dvd hJ0 v.irreducible

set_option maxHeartbeats 800000 in
lemma reflectionNodeAux_rf_qs_integral_generator_valid (D : ArtinPrimitiveRoots.A1.FieldData F)
    {S : ArtinPrimitiveRoots.A1.SData F CE condη} (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)
    (c : Fˣ) (hc : S.IsGen (c : F) I.1) (b a : 𝓞 F) (hb : b ≠ 0)
    (hresB : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      ArtinPrimitiveRoots.A1.residue v (b : F) ≠ 0)
    (ha : (a : F) = (c : F) * (b : F) ^ 2) :
    ArtinPrimitiveRoots.A2.IsExteriorGenerator S.Sf (reflectionNodeAux_rf_qs_support I) a := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hbF : (b : F) ≠ 0 := by
    intro h
    apply hb
    apply (IsFractionRing.injective (𝓞 F) F)
    simpa [map_zero] using h
  have ha0 : a ≠ 0 := by
    intro hz
    have hzero : (c : F) * (b : F) ^ 2 = 0 := by rw [← ha, hz]; simp
    exact (mul_ne_zero c.ne_zero (pow_ne_zero 2 hbF)) hzero
  have hspanA0 : (Ideal.span {a} : Ideal (𝓞 F)) ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha0
  have hspanB0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hbF
  have hspanC0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (c : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr c.ne_zero
  have hspanA : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (c : F) *
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) ^ 2 := by
    rw [ha, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.spanSingleton_pow]
  have hCountA (v : ArtinPrimitiveRoots.A1.FinPlace F) :
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) =
        FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (c : F)) +
          2 * FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) := by
    rw [hspanA, FractionalIdeal.count_mul F v hspanC0
      (pow_ne_zero 2 hspanB0), FractionalIdeal.count_pow]
    ring
  have hcountBzero (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
      FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) = 0 := by
    have hbnot : b ∉ v.asIdeal := by
      intro hbv
      have hzero : ArtinPrimitiveRoots.A1.residue v (b : F) = 0 := by
        rw [SB.residue_algebraMap]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hbv
      exact (hresB v hv) hzero
    have hbval : HeightOneSpectrum.valuation F v (b : F) = 1 :=
      (v.valuation_eq_one_iff_notMem (K := F) (r := b)).2 hbnot
    rw [reflectionNodeAux_rf_qs_count_spanSingleton_log v (b : F) hbF]
    simp [hbval]
  have hcountGen (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
      FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (c : F)) =
        FractionalIdeal.count F v (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    hc.2.2 v hv
  have hCountAeqI (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
      FractionalIdeal.count F v (Ideal.span {a} : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        FractionalIdeal.count F v (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, hCountA v,
      hcountBzero v hv, hcountGen v hv]
    ring
  have hI0 : I.1 ≠ ⊥ := reflectionNodeAux_rf_qs_ext_ne_bot I
  have hcountAexp (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
      ArtinPrimitiveRoots.A1.idealExp v (Ideal.span {a}) =
        ArtinPrimitiveRoots.A1.idealExp v I.1 := by
    have hcast := hCountAeqI v hv
    rw [FractionalIdeal.count_coe F v hspanA0,
      FractionalIdeal.count_coe F v hI0] at hcast
    exact_mod_cast hcast
  have hnodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp I.2.2
  have hcountIle (v : ArtinPrimitiveRoots.A1.FinPlace F) :
      ArtinPrimitiveRoots.A1.idealExp v I.1 ≤ 1 := by
    dsimp [ArtinPrimitiveRoots.A1.idealExp]
    rw [Ideal.count_associates_factors_eq hI0 v.isPrime v.ne_bot]
    exact (Multiset.nodup_iff_count_le_one.mp hnodup) v.asIdeal
  have hTmem (v : ArtinPrimitiveRoots.A1.FinPlace F) :
      v ∈ reflectionNodeAux_rf_qs_support I ↔ v.asIdeal ∣ I.1 := reflectionNodeAux_rf_qs_support_mem I v
  refine ⟨ha0, ?_⟩
  intro v hv
  have hcountNeA (hvS : v ∉ S.Sf) :
      ArtinPrimitiveRoots.A1.idealExp v (Ideal.span {a}) ≠ 0 ↔
        v.asIdeal ∣ Ideal.span {a} :=
    reflectionNodeAux_rf_qs_idealExp_ne_zero_iff_dvd v (Ideal.span {a}) hspanA0
  have hcountNeI (hvS : v ∉ S.Sf) :
      ArtinPrimitiveRoots.A1.idealExp v I.1 ≠ 0 ↔ v.asIdeal ∣ I.1 :=
    reflectionNodeAux_rf_qs_idealExp_ne_zero_iff_dvd v I.1 hI0
  have hmemSpan : a ∈ v.asIdeal ↔ v.asIdeal ∣ Ideal.span {a} := by
    constructor
    · intro haV
      apply Ideal.dvd_iff_le.mpr
      apply Ideal.span_le.mpr
      intro x hx
      have hx' : x = a := Set.mem_singleton_iff.mp hx
      rw [hx']
      exact haV
    · intro hdv
      exact (Ideal.dvd_iff_le.mp hdv) (Ideal.subset_span (Set.mem_singleton a))
  have hmemSupport : a ∈ v.asIdeal ↔ v ∈ reflectionNodeAux_rf_qs_support I := by
    rw [hmemSpan, ← hcountNeA hv, hcountAexp v hv, hcountNeI hv]
    exact (hTmem v).symm
  have hnotSq : a ∉ v.asIdeal ^ 2 := by
    intro haSq
    have hdiv : v.asIdeal ^ 2 ∣ Ideal.span {a} := by
      apply Ideal.dvd_iff_le.mpr
      apply Ideal.span_le.mpr
      intro x hx
      have hx' : x = a := Set.mem_singleton_iff.mp hx
      rw [hx']
      exact haSq
    have hdivA : Associates.mk v.asIdeal ^ 2 ∣ Associates.mk (Ideal.span {a}) :=
      Associates.mk_dvd_mk.mpr hdiv
    have hcountA2 : 2 ≤ ArtinPrimitiveRoots.A1.idealExp v (Ideal.span {a}) := by
      dsimp [ArtinPrimitiveRoots.A1.idealExp]
      exact (Associates.prime_pow_dvd_iff_le
        (Associates.mk_ne_zero.mpr hspanA0) v.associates_irreducible).1 hdivA
    have hcountI2 : 2 ≤ ArtinPrimitiveRoots.A1.idealExp v I.1 := by
      rw [← hcountAexp v hv]
      exact hcountA2
    have hIle := hcountIle v
    have hfalse : 2 ≤ (1 : ℕ) := le_trans hcountI2 hIle
    omega
  exact ⟨hmemSupport, hnotSq⟩

noncomputable def reflectionNodeAux_rf_qs_residueUnitCard (v : ArtinPrimitiveRoots.A1.FinPlace F) : ℕ := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  exact Fintype.card ((𝓞 F ⧸ v.asIdeal)ˣ)

lemma reflectionNodeAux_rf_qs_residueUnitCard_pos (v : ArtinPrimitiveRoots.A1.FinPlace F) :
    0 < reflectionNodeAux_rf_qs_residueUnitCard v := by
  unfold reflectionNodeAux_rf_qs_residueUnitCard
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  exact Fintype.card_pos_iff.mpr ⟨1⟩

lemma reflectionNodeAux_rf_qs_powered_residue_one (D : ArtinPrimitiveRoots.A1.FieldData F)
    {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (T : Finset (ArtinPrimitiveRoots.A1.FinPlace F))
    (b : 𝓞 F) (hb : ∀ v ∈ T, ArtinPrimitiveRoots.A1.residue v (b : F) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ T, ArtinPrimitiveRoots.A1.residue v ((b ^ n : 𝓞 F) : F) = 1 := by
  classical
  let n : ℕ := ∏ v ∈ T, reflectionNodeAux_rf_qs_residueUnitCard v
  have hn : 0 < n := by
    dsimp [n]
    apply Finset.prod_pos
    intro v hv
    exact reflectionNodeAux_rf_qs_residueUnitCard_pos v
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hres (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∈ T) :
      ArtinPrimitiveRoots.A1.residue v ((b ^ n : 𝓞 F) : F) = 1 := by
    letI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    letI : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
    have hcardEq : Fintype.card ((𝓞 F ⧸ v.asIdeal)ˣ) = reflectionNodeAux_rf_qs_residueUnitCard v := by
      rfl
    have hcardDvd : Fintype.card ((𝓞 F ⧸ v.asIdeal)ˣ) ∣ n := by
      dsimp [n]
      exact Finset.dvd_prod_of_mem (fun w => reflectionNodeAux_rf_qs_residueUnitCard w) hv
    have hbres : ArtinPrimitiveRoots.A1.residue v (b : F) ≠ 0 := hb v hv
    let u : (𝓞 F ⧸ v.asIdeal)ˣ := Units.mk0 (ArtinPrimitiveRoots.A1.residue v (b : F)) hbres
    have huval : (u : 𝓞 F ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal b := by
      simpa [u] using (SB.residue_algebraMap v b)
    have hucard : u ^ Fintype.card ((𝓞 F ⧸ v.asIdeal)ˣ) = 1 :=
      pow_card_eq_one (x := u)
    obtain ⟨k, hk⟩ := hcardDvd
    have hun : u ^ n = 1 := by
      rw [hk, pow_mul, hucard, one_pow]
    calc
      ArtinPrimitiveRoots.A1.residue v ((b ^ n : 𝓞 F) : F) =
          Ideal.Quotient.mk v.asIdeal (b ^ n) := SB.residue_algebraMap v (b ^ n)
      _ = (Ideal.Quotient.mk v.asIdeal b) ^ n := by simp
      _ = (u ^ n : 𝓞 F ⧸ v.asIdeal) := by rw [← huval]
      _ = 1 := congrArg (fun x : (𝓞 F ⧸ v.asIdeal)ˣ => (x : 𝓞 F ⧸ v.asIdeal)) hun
  exact ⟨n, hn, hres⟩



end ArtinPrimitiveRoots.A2
