import ArtinPrimitiveRoots.A2.Reflection.NodesPart007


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
theorem reflectionNodeAux_rf_chiPow_pow_nat
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (x : F) (e : ℤ)
    (n : ℕ) (hn : 0 < n) :
    ArtinPrimitiveRoots.A1.chiPow D P x e ^ n =
      ArtinPrimitiveRoots.A1.chiPow D P x (e * (n : ℤ)) := by
  by_cases hx : ArtinPrimitiveRoots.A1.residue P x = 0
  · simp [ArtinPrimitiveRoots.A1.chiPow, hx, hn.ne']
  · simp only [ArtinPrimitiveRoots.A1.chiPow, if_neg hx]
    rw [← zpow_natCast, ← zpow_mul]

theorem reflectionNodeAux_rf_chiIdealPow_finprod
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (x : F) (e : ℤ) :
    ArtinPrimitiveRoots.A1.chiIdealPow D I x e =
      ∏ᶠ P : ArtinPrimitiveRoots.A1.FinPlace F,
        if P.asIdeal ∣ I then
          ArtinPrimitiveRoots.A1.chiPow D P x
            (e * (ArtinPrimitiveRoots.A1.idealExp P I : ℤ))
        else 1 := by
  classical
  have hI0 : I ≠ 0 := by simpa only [Ideal.zero_eq_bot] using hI
  unfold ArtinPrimitiveRoots.A1.chiIdealPow
  rw [Multiset.prod_map_eq_finprod]
  rw [← finprod_emb_domain'
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (R := 𝓞 F))
    (fun P : ArtinPrimitiveRoots.A1.FinPlace F =>
      if P.asIdeal ∣ I then
        ArtinPrimitiveRoots.A1.chiPow D P x
          (e * (ArtinPrimitiveRoots.A1.idealExp P I : ℤ))
      else 1)]
  apply finprod_congr
  intro Q
  by_cases hQ : Q.IsPrime ∧ Q ≠ ⊥
  · let P : ArtinPrimitiveRoots.A1.FinPlace F := ⟨Q, hQ.1, hQ.2⟩
    have hmem : Q ∈ Set.range
        (fun v : ArtinPrimitiveRoots.A1.FinPlace F => v.asIdeal) := ⟨P, rfl⟩
    rw [dif_pos hQ, dif_pos hmem]
    have hchoose : Classical.choose hmem = P :=
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (Classical.choose_spec hmem)
    rw [hchoose]
    by_cases hdiv : P.asIdeal ∣ I
    · rw [if_pos hdiv]
      have hcount :
          (UniqueFactorizationMonoid.normalizedFactors I).count Q =
            ArtinPrimitiveRoots.A1.idealExp P I := by
        unfold ArtinPrimitiveRoots.A1.idealExp
        exact (Ideal.count_associates_factors_eq hI0 hQ.1 hQ.2).symm
      rw [hcount]
      apply reflectionNodeAux_rf_chiPow_pow_nat
      have hmemNorm : Q ∈ UniqueFactorizationMonoid.normalizedFactors I :=
        (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI0).2
          ⟨Ideal.prime_of_isPrime hQ.2 hQ.1, hdiv⟩
      rw [← hcount]
      exact Multiset.count_pos.mpr hmemNorm
    · rw [if_neg hdiv]
      have hcount : (UniqueFactorizationMonoid.normalizedFactors I).count Q = 0 := by
        apply Multiset.count_eq_zero.mpr
        intro hmemNorm
        exact hdiv (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmemNorm)
      simp [hcount]
  · have hnot : Q ∉ Set.range
        (fun v : ArtinPrimitiveRoots.A1.FinPlace F => v.asIdeal) := by
      rintro ⟨P, rfl⟩
      exact hQ ⟨P.isPrime, P.ne_bot⟩
    simp only [dif_neg hQ, one_pow, dif_neg hnot]

theorem reflectionNodeAux_rf_gen_count
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (I : Ideal (𝓞 F)) (a : Fˣ) (ha : S.IsGen (a : F) I)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hP : P ∉ S.Sf) :
    FractionalIdeal.count F P
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) =
      (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) := by
  have hI0 : I ≠ ⊥ := ha.1.1
  rw [ha.2.2 P hP, FractionalIdeal.count_coe F P hI0]
  rfl

theorem reflectionNodeAux_rf_gen_valuation
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (I : Ideal (𝓞 F)) (a : Fˣ) (ha : S.IsGen (a : F) I)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hP : P ∉ S.Sf) :
    P.valuation F (a : F) =
      WithZero.exp (-(ArtinPrimitiveRoots.A1.idealExp P I : ℤ)) := by
  have hcount := reflectionNodeAux_rf_gen_count S I a ha P hP
  have hlog := ArtinPrimitiveRoots.A2.qs_nq0_count_spanSingleton_eq_neg_log_valuation
    P (a : F) a.ne_zero
  rw [hcount] at hlog
  have hLog : WithZero.log (P.valuation F (a : F)) =
      -(ArtinPrimitiveRoots.A1.idealExp P I : ℤ) := by
    linarith
  have hval0 : P.valuation F (a : F) ≠ 0 :=
    (Valuation.ne_zero_iff (P.valuation F)).mpr a.ne_zero
  calc
    P.valuation F (a : F) = WithZero.exp (WithZero.log (P.valuation F (a : F))) :=
      (WithZero.exp_log hval0).symm
    _ = WithZero.exp (-(ArtinPrimitiveRoots.A1.idealExp P I : ℤ)) := by rw [hLog]

theorem reflectionNodeAux_rf_idealExp_eq_zero_iff
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) :
    ArtinPrimitiveRoots.A1.idealExp P I = 0 ↔ ¬P.asIdeal ∣ I := by
  unfold ArtinPrimitiveRoots.A1.idealExp
  constructor
  · intro h hdiv
    exact ((Associates.count_ne_zero_iff_dvd hI P.irreducible).mpr hdiv) h
  · intro h
    by_contra hne
    exact h ((Associates.count_ne_zero_iff_dvd hI P.irreducible).mp hne)

theorem reflectionNodeAux_rf_residue_zero_of_gen
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (SB : ArtinPrimitiveRoots.A2.SymbolBridge D S)
    (I : Ideal (𝓞 F)) (x : Fˣ) (hx : S.IsGen (x : F) I)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hP : P ∉ S.Sf)
    (hdiv : P.asIdeal ∣ I) :
    ArtinPrimitiveRoots.A1.residue P (x : F) = 0 := by
  have hI0 : I ≠ ⊥ := hx.1.1
  have hexpNe : ArtinPrimitiveRoots.A1.idealExp P I ≠ 0 := by
    intro hz
    exact ((reflectionNodeAux_rf_idealExp_eq_zero_iff I hI0 P).mp hz) hdiv
  have hExpPos : 0 < ArtinPrimitiveRoots.A1.idealExp P I := Nat.pos_of_ne_zero hexpNe
  have hval := reflectionNodeAux_rf_gen_valuation S I x hx P hP
  have hlt : P.valuation F (x : F) < 1 := by
    rw [hval]
    calc
      WithZero.exp (-(ArtinPrimitiveRoots.A1.idealExp P I : ℤ)) <
          WithZero.exp (0 : ℤ) :=
        WithZero.exp_lt_exp.mpr (by
          have hExpPosZ : (0 : ℤ) < (ArtinPrimitiveRoots.A1.idealExp P I : ℤ) := by
            exact_mod_cast hExpPos
          exact neg_lt_zero.mpr hExpPosZ)
      _ = 1 := WithZero.exp_zero
  by_contra hres
  have hvalone := (SB.residue_ne_zero P (x : F) hlt.le).mp hres
  exact (ne_of_lt hlt) hvalone

theorem reflectionNodeAux_rf_residue_ne_zero_of_gen_not_dvd
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (SB : ArtinPrimitiveRoots.A2.SymbolBridge D S)
    (I : Ideal (𝓞 F)) (x : Fˣ) (hx : S.IsGen (x : F) I)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hP : P ∉ S.Sf)
    (hnot : ¬P.asIdeal ∣ I) :
    ArtinPrimitiveRoots.A1.residue P (x : F) ≠ 0 := by
  have hexp : ArtinPrimitiveRoots.A1.idealExp P I = 0 :=
    (reflectionNodeAux_rf_idealExp_eq_zero_iff I hx.1.1 P).2 hnot
  have hval : P.valuation F (x : F) = 1 := by
    simpa [hexp] using reflectionNodeAux_rf_gen_valuation S I x hx P hP
  exact (SB.residue_ne_zero P (x : F) hval.le).2 hval

theorem reflectionNodeAux_rf_chiIdealPow_zero_of_prime
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hdiv : P.asIdeal ∣ I)
    (x : F) (hx : ArtinPrimitiveRoots.A1.residue P x = 0) (e : ℤ) :
    ArtinPrimitiveRoots.A1.chiIdealPow D I x e = 0 := by
  classical
  unfold ArtinPrimitiveRoots.A1.chiIdealPow
  apply Multiset.prod_eq_zero
  have hmem : P.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors I :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).2 ⟨P.prime, hdiv⟩
  have hzero :
      (if h : P.asIdeal.IsPrime ∧ P.asIdeal ≠ ⊥ then
        ArtinPrimitiveRoots.A1.chiPow D ⟨P.asIdeal, h.1, h.2⟩ x e else 1) = 0 := by
    rw [dif_pos ⟨P.isPrime, P.ne_bot⟩]
    simp [ArtinPrimitiveRoots.A1.chiPow, hx]
  exact Multiset.mem_map.mpr ⟨P.asIdeal, hmem, hzero⟩

theorem reflectionNodeAux_rf_twistProduct_zero
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (x : F) (e : ArtinPrimitiveRoots.A1.FinPlace F → ℤ)
    (P : ArtinPrimitiveRoots.A1.FinPlace F) (hdiv : P.asIdeal ∣ I)
    (hx : ArtinPrimitiveRoots.A1.residue P x = 0) :
    (∏ᶠ Q : ArtinPrimitiveRoots.A1.FinPlace F,
      if Q.asIdeal ∣ I then ArtinPrimitiveRoots.A1.chiPow D Q x (e Q) else 1) = 0 := by
  classical
  let f : ArtinPrimitiveRoots.A1.FinPlace F → ℂ := fun Q =>
    if Q.asIdeal ∣ I then ArtinPrimitiveRoots.A1.chiPow D Q x (e Q) else 1
  have hsupp : Function.mulSupport f ⊆ {Q | Q.asIdeal ∣ I} := by
    intro Q hQ
    change f Q ≠ 1 at hQ
    by_cases hdivQ : Q.asIdeal ∣ I
    · exact hdivQ
    · simp [f, hdivQ] at hQ
  rw [finprod_eq_prod_of_mulSupport_subset_of_finite f hsupp (Ideal.finite_factors hI)]
  apply Finset.prod_eq_zero ((Ideal.finite_factors hI).mem_toFinset.mpr hdiv)
  simp [f, hdiv, ArtinPrimitiveRoots.A1.chiPow, hx]



end ArtinPrimitiveRoots.A2
