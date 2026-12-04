import ArtinPrimitiveRoots.A2.Defs
import ArtinPrimitiveRoots.A2.QuadraticSieveBasics
import ArtinPrimitiveRoots.A2.Proofs.«A2-BRIDGES».SYMBOL
import ArtinPrimitiveRoots.A1.AddChar
import ArtinPrimitiveRoots.A1.SLattice
import ArtinPrimitiveRoots.Hecke.Elementary
import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart001
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_ARITH.LocalHecke
import ArtinPrimitiveRoots.A2.Proofs.«A2-BRIDGES».SYMBOL
import ArtinPrimitiveRoots.A2.Proofs.«A2-BRIDGES».FINITE_CHAR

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

lemma reflectionNodeAux_rf_qs_ext_ne_bot {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) : I.1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using I.2.1.1

noncomputable def reflectionNodeAux_rf_qs_support {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) : Finset (ArtinPrimitiveRoots.A1.FinPlace F) :=
  (Ideal.finite_factors (reflectionNodeAux_rf_qs_ext_ne_bot I)).toFinset

lemma reflectionNodeAux_rf_qs_support_mem {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (v : ArtinPrimitiveRoots.A1.FinPlace F) :
    v ∈ reflectionNodeAux_rf_qs_support I ↔ v.asIdeal ∣ I.1 := by
  simp [reflectionNodeAux_rf_qs_support, reflectionNodeAux_rf_qs_ext_ne_bot]

lemma reflectionNodeAux_rf_qs_support_disjoint {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) :
    Disjoint (reflectionNodeAux_rf_qs_support I) S.Sf := by
  apply Finset.disjoint_left.mpr
  intro v hvI hvS
  have hdiv : v.asIdeal ∣ I.1 := (reflectionNodeAux_rf_qs_support_mem I v).mp hvI
  have hle : I.1 ≤ v.asIdeal := (Ideal.dvd_iff_le).mp hdiv
  exact (I.2.1.2 v hvS) hle

lemma reflectionNodeAux_rf_qs_support_normalizedFactors {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) :
    (UniqueFactorizationMonoid.normalizedFactors I.1).toFinset =
      (reflectionNodeAux_rf_qs_support I).image (fun v : ArtinPrimitiveRoots.A1.FinPlace F => v.asIdeal) := by
  classical
  have hI : I.1 ≠ ⊥ := reflectionNodeAux_rf_qs_ext_ne_bot I
  ext P
  constructor
  · intro hPfin
    have hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I.1 :=
      Multiset.mem_toFinset.mp hPfin
    have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hfactor := (Ideal.mem_normalizedFactors_iff hI).mp hP
    let v : ArtinPrimitiveRoots.A1.FinPlace F := ⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    have hvdiv : v.asIdeal ∣ I.1 := by
      apply Ideal.dvd_iff_le.mpr
      simpa [v] using hfactor.2
    exact Finset.mem_image.mpr ⟨v, (reflectionNodeAux_rf_qs_support_mem I v).2 hvdiv, rfl⟩
  · intro hPfin
    have hPfin' : ∃ v, v ∈ reflectionNodeAux_rf_qs_support I ∧ v.asIdeal = P := by
      simpa only [Finset.mem_image] using hPfin
    rcases hPfin' with ⟨v, hv, hEq⟩
    subst P
    apply Multiset.mem_toFinset.mpr
    apply (Ideal.mem_normalizedFactors_iff hI).2
    constructor
    · exact v.isPrime
    · exact (Ideal.dvd_iff_le).mp ((reflectionNodeAux_rf_qs_support_mem I v).mp hv)

lemma reflectionNodeAux_rf_qs_support_factorization {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) :
    (∏ v ∈ reflectionNodeAux_rf_qs_support I, v.asIdeal) = I.1 := by
  classical
  have hI : I.1 ≠ ⊥ := reflectionNodeAux_rf_qs_ext_ne_bot I
  let nf := UniqueFactorizationMonoid.normalizedFactors I.1
  let T := reflectionNodeAux_rf_qs_support I
  have hnodup : nf.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI).mp I.2.2
  have hcount (P : Ideal (𝓞 F)) (hP : P ∈ nf.toFinset) : nf.count P = 1 := by
    have hpos : 0 < nf.count P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
    have hle := (Multiset.nodup_iff_count_le_one.mp hnodup) P
    omega
  have hprodNF : nf.prod = ∏ P ∈ nf.toFinset, P := by
    rw [Finset.prod_multiset_count]
    apply Finset.prod_congr rfl
    intro P hP
    rw [hcount P hP, pow_one]
  have hinj : Set.InjOn (fun v : ArtinPrimitiveRoots.A1.FinPlace F => v.asIdeal)
      (T : Set (ArtinPrimitiveRoots.A1.FinPlace F)) := by
    intro v hv w hw h
    exact HeightOneSpectrum.ext h
  have hprodImage :
      (∏ P ∈ nf.toFinset, P) = ∏ v ∈ T, v.asIdeal := by
    rw [reflectionNodeAux_rf_qs_support_normalizedFactors I]
    exact Finset.prod_image hinj
  calc
    (∏ v ∈ T, v.asIdeal) = nf.prod := by rw [hprodNF, ← hprodImage]
    _ = I.1 := Ideal.prod_normalizedFactors_eq_self hI

lemma reflectionNodeAux_rf_qs_support_norm {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) :
    (normT (reflectionNodeAux_rf_qs_support I) : ℝ) = idealNorm I.1 := by
  have hprod := reflectionNodeAux_rf_qs_support_factorization I
  have hnorm : normT (reflectionNodeAux_rf_qs_support I) = Ideal.absNorm I.1 := by
    calc
      normT (reflectionNodeAux_rf_qs_support I) = Ideal.absNorm (∏ v ∈ reflectionNodeAux_rf_qs_support I, v.asIdeal) := by
        simp [normT, map_prod]
      _ = Ideal.absNorm I.1 := by rw [hprod]
  simpa [idealNorm] using congrArg (fun n : ℕ => (n : ℝ)) hnorm

lemma reflectionNodeAux_rf_chiIdealPow_support (D : ArtinPrimitiveRoots.A1.FieldData F)
    {S : ArtinPrimitiveRoots.A1.SData F CE condη}
    (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S) (x : F) (j : ℤ) :
    ArtinPrimitiveRoots.A1.chiIdealPow D I.1 x j =
      ∏ v ∈ reflectionNodeAux_rf_qs_support I, ArtinPrimitiveRoots.A1.chiPow D v x j := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors I.1
  let T := reflectionNodeAux_rf_qs_support I
  have hI : I.1 ≠ ⊥ := reflectionNodeAux_rf_qs_ext_ne_bot I
  have hnodup : nf.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI).mp I.2.2
  have hcount (P : Ideal (𝓞 F)) (hP : P ∈ nf.toFinset) : nf.count P = 1 := by
    have hpos : 0 < nf.count P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
    have hle := (Multiset.nodup_iff_count_le_one.mp hnodup) P
    omega
  let f : Ideal (𝓞 F) → ℂ := fun P =>
    if h : P.IsPrime ∧ P ≠ ⊥ then ArtinPrimitiveRoots.A1.chiPow D ⟨P, h.1, h.2⟩ x j else 1
  have hprodMultiset : (nf.map f).prod = ∏ P ∈ nf.toFinset, f P := by
    rw [Finset.prod_multiset_map_count]
    apply Finset.prod_congr rfl
    intro P hP
    rw [hcount P hP, pow_one]
  have hinj : Set.InjOn (fun v : ArtinPrimitiveRoots.A1.FinPlace F => v.asIdeal)
      (T : Set (ArtinPrimitiveRoots.A1.FinPlace F)) := by
    intro v hv w hw h
    exact HeightOneSpectrum.ext h
  calc
    ArtinPrimitiveRoots.A1.chiIdealPow D I.1 x j = (nf.map f).prod := by
      simp [ArtinPrimitiveRoots.A1.chiIdealPow, nf, f]
    _ = ∏ P ∈ nf.toFinset, f P := hprodMultiset
    _ = ∏ v ∈ T, f v.asIdeal := by
      rw [reflectionNodeAux_rf_qs_support_normalizedFactors I]
      exact Finset.prod_image hinj
    _ = ∏ v ∈ T, ArtinPrimitiveRoots.A1.chiPow D v x j := by
      apply Finset.prod_congr rfl
      intro v hv
      have hprime : v.asIdeal.IsPrime := v.isPrime
      have hne : v.asIdeal ≠ ⊥ := v.ne_bot
      simp [f, hprime, hne]

lemma reflectionNodeAux_rf_qs_count_spanSingleton_div (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

lemma reflectionNodeAux_rf_qs_count_spanSingleton_int (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (a : 𝓞 F) (ha : a ≠ 0) :
    FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (algebraMap (𝓞 F) F a)) =
        -WithZero.log (v.intValuation a) := by
  have hspan : (Ideal.span {a} : Ideal (𝓞 F)) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hspan,
    v.intValuation_if_neg ha, WithZero.log_exp]
  ring

lemma reflectionNodeAux_rf_qs_count_spanSingleton_log (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z = v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    reflectionNodeAux_rf_qs_count_spanSingleton_div v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    reflectionNodeAux_rf_qs_count_spanSingleton_int v n hn,
    reflectionNodeAux_rf_qs_count_spanSingleton_int v (d : 𝓞 F) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : 𝓞 F) hd)]
  ring



end ArtinPrimitiveRoots.A2
