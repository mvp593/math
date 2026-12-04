import ArtinPrimitiveRoots.Hecke.DictionaryPart15

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

theorem heckeDictionaryAux_exists_rayCongruent_generator_with_prime_valuation
    {m : RayClassModulus F} (T : Finset (FinPlace F)) (v : FinPlace F)
    (hvT : v ∈ T) (hvM : v ∉ m.finitePart.support) :
    ∃ (a : 𝓞 F) (ha0 : a ≠ 0) (x : Fˣ),
    x = Units.mk0 (algebraMap (𝓞 F) F a)
        (fun hmap => ha0 ((IsFractionRing.injective (𝓞 F) F) (by simpa using hmap))) ∧
        IsRayCongruent m x ∧
        (∀ q ∈ m.finitePart.support, a ∉ q.asIdeal) ∧
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {a})) = 1 ∧
        ∀ w ∈ T, w ≠ v → Multiset.count w.asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) = 0 := by
  classical
  let U := T ∪ m.finitePart.support
  let e (q : FinPlace F) : ℕ :=
    if q = v then 2 else if q ∈ m.finitePart.support then m.finitePart q else 1
  have hvU : v ∈ U := Finset.mem_union_left _ hvT
  have hlt : v.asIdeal ^ 2 < v.asIdeal := by
    simpa using Ideal.pow_succ_lt_pow v.ne_bot 1
  obtain ⟨r, hrV, hrV2⟩ := SetLike.exists_of_lt hlt
  obtain ⟨x₀, hx₀⟩ := exists_forall_sub_mem_ideal
      (s := U) (fun q : FinPlace F => q.asIdeal) e
      (by intro q hq; exact q.prime)
      (by
        intro q hq q' hq' hne hideal
        exact hne (HeightOneSpectrum.ext hideal))
      (fun q => if q.1 = v then r else 1)
  have hx₀q (q : FinPlace F) (hq : q ∈ U) :
      x₀ - (if q = v then r else 1) ∈ q.asIdeal ^ e q := by
    simpa using hx₀ q hq
  have hx₀v : x₀ - r ∈ v.asIdeal ^ 2 := by
    simpa [e] using hx₀q v hvU
  let z (q : FinPlace F) : 𝓞 F :=
    Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot
      (pow_ne_zero (e q) q.ne_bot))
  have hz (q : FinPlace F) : z q ∈ q.asIdeal ^ e q ∧ z q ≠ 0 :=
    Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot
      (pow_ne_zero (e q) q.ne_bot))
  let y : 𝓞 F := ∏ q ∈ U, z q
  have hy0 : y ≠ 0 := by
    dsimp [y]
    exact Finset.prod_ne_zero_iff.mpr fun q hq => (hz q).2
  have hyq (q : FinPlace F) (hq : q ∈ U) : y ∈ q.asIdeal ^ e q := by
    dsimp [y]
    rw [← Finset.mul_prod_erase U z hq]
    simpa [mul_comm] using
      (Ideal.mul_mem_left (q.asIdeal ^ e q) (∏ q' ∈ U.erase q, z q') (hz q).1)
  have hyq2 (q : FinPlace F) (hq : q ∈ U) : y ^ 2 ∈ q.asIdeal ^ e q := by
    rw [pow_two]
    exact Ideal.mul_mem_left (q.asIdeal ^ e q) y (hyq q hq)
  let ratio (w : ClassFieldTheory.RayClassRealPlace F) : ℝ :=
    -(w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F x₀)) /
      w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F (y ^ 2))
  let B : ℝ := ∑ w ∈ m.infinitePart, max 0 (ratio w)
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let a : 𝓞 F := x₀ + (N : 𝓞 F) * y ^ 2
  have haCongr (q : FinPlace F) (hq : q ∈ U) :
      a - (if q = v then r else 1) ∈ q.asIdeal ^ e q := by
    have h1 := hx₀q q hq
    have h2 : (N : 𝓞 F) * y ^ 2 ∈ q.asIdeal ^ e q :=
      Ideal.mul_mem_left (q.asIdeal ^ e q) (N : 𝓞 F) (hyq2 q hq)
    have hEq : a - (if q = v then r else 1) =
        (x₀ - (if q = v then r else 1)) + (N : 𝓞 F) * y ^ 2 := by
      dsimp [a]
      ring
    rw [hEq]
    exact Ideal.add_mem _ h1 h2
  have haUnit (q : FinPlace F) (hq : q ∈ U) (hqv : q ≠ v) : a ∉ q.asIdeal := by
    have he : 0 < e q := by
      dsimp [e]
      split_ifs with hqeq hqM
      · exact False.elim (hqv hqeq)
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqM)
      · omega
    have hsub' : a - 1 ∈ q.asIdeal ^ e q := by
      simpa only [if_neg hqv] using haCongr q hq
    have hsub : a - 1 ∈ q.asIdeal :=
      Ideal.pow_le_self (I := q.asIdeal) (Nat.ne_zero_of_lt he) hsub'
    intro haq
    have hone : (1 : 𝓞 F) ∈ q.asIdeal := by
      have hmem := Ideal.sub_mem (I := q.asIdeal) haq hsub
      simpa [sub_sub_cancel] using hmem
    exact q.isPrime.one_notMem hone
  have haNotV2 : a ∉ v.asIdeal ^ 2 := by
    intro hav2
    have hdiff : a - r ∈ v.asIdeal ^ 2 := by
      simpa [e] using haCongr v hvU
    have : r ∈ v.asIdeal ^ 2 := by
      have hdiff := Ideal.sub_mem (v.asIdeal ^ 2) hav2 hdiff
      simpa [sub_sub_cancel] using hdiff
    exact hrV2 this
  have haV : a ∈ v.asIdeal := by
    have hdiff : a - r ∈ v.asIdeal ^ 2 := by
      simpa [e] using haCongr v hvU
    have hdiff' : a - r ∈ v.asIdeal :=
      Ideal.pow_le_self (I := v.asIdeal) (by decide) hdiff
    have hmem := Ideal.add_mem v.asIdeal hdiff' hrV
    have hEq : a = (a - r) + r := by ring
    rw [hEq]
    exact hmem
  have ha0 : a ≠ 0 := by
    intro hz
    apply haNotV2
    simpa [hz] using (Ideal.zero_mem (v.asIdeal ^ 2))
  let x : Fˣ := Units.mk0 (algebraMap (𝓞 F) F a)
    (fun hmap => ha0 ((IsFractionRing.injective (𝓞 F) F) (by simpa using hmap)))
  have hpositive (w : ClassFieldTheory.RayClassRealPlace F) (hw : w ∈ m.infinitePart) :
      0 < w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F a) := by
    have hyF0 : algebraMap (𝓞 F) F y ≠ 0 := by
      intro hmap
      exact hy0 ((IsFractionRing.injective (𝓞 F) F) (by simpa using hmap))
    have hyEmb0 : w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F y) ≠ 0 :=
      (map_ne_zero (w.1.embedding_of_isReal w.2)
        (a := algebraMap (𝓞 F) F y)).2 hyF0
    have hd : 0 < w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F (y ^ 2)) := by
      simpa [map_pow] using sq_pos_of_ne_zero hyEmb0
    have hratio : ratio w < N := by
      have hle : ratio w ≤ B := by
        dsimp [B]
        exact (le_max_right 0 (ratio w)).trans
          (Finset.single_le_sum (fun w' _ => le_max_left 0 (ratio w')) hw)
      exact hle.trans_lt hN
    have hmul := (div_lt_iff₀ hd).mp hratio
    dsimp [a]
    have hEval : w.1.embedding_of_isReal w.2
        (algebraMap (𝓞 F) F (x₀ + (N : 𝓞 F) * y ^ 2)) =
        w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F x₀) +
          (N : ℝ) * w.1.embedding_of_isReal w.2 (algebraMap (𝓞 F) F (y ^ 2)) := by
      simp [map_add, map_mul]
    rw [hEval]
    linarith
  have hRay : IsRayCongruent m x := by
    constructor
    · intro q hq
      have hqU : q ∈ U := Finset.mem_union_right _ hq
      have hqv : q ≠ v := by
        intro heq
        exact hvM (heq ▸ hq)
      have heq : e q = m.finitePart q := by
        dsimp [e]
        rw [if_neg hqv, if_pos hq]
      have hqcong : a - 1 ∈ q.asIdeal ^ (m.finitePart q) := by
        have htmp := haCongr q hqU
        rw [heq] at htmp
        simpa only [if_neg hqv] using htmp
      exact localUnit_mem_rayLocalHigherUnitGroup_of_congruent
        q (m.finitePart q) a x rfl (haUnit q hqU hqv) hqcong
    · intro w hw
      exact hpositive w hw
  have hnotMod : ∀ q ∈ m.finitePart.support, a ∉ q.asIdeal := by
    intro q hq
    have hqU : q ∈ U := Finset.mem_union_right _ hq
    have hqv : q ≠ v := by
      intro heq
      exact hvM (heq ▸ hq)
    exact haUnit q hqU hqv
  have hspan0 : Ideal.span {a} ≠ ⊥ := by
    intro hbot
    apply ha0
    exact Ideal.span_singleton_eq_bot.mp hbot
  have hcountV : Multiset.count v.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) = 1 := by
    apply Ideal.count_normalizedFactors_eq (n := 1)
    · simpa using (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haV))
    · intro hle
      exact haNotV2 (hle (Ideal.subset_span (by simp)))
  have hcountOther (q : FinPlace F) (hq : q ∈ T) (hqv : q ≠ v) :
      Multiset.count q.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hmem
    have hfac := (Ideal.mem_normalizedFactors_iff hspan0).1 hmem
    have haq : a ∈ q.asIdeal := hfac.2 (Ideal.subset_span (by simp))
    exact haUnit q (Finset.mem_union_left _ hq) hqv haq
  exact ⟨a, ha0, x, ⟨rfl, ⟨hRay, ⟨hnotMod, ⟨hcountV, hcountOther⟩⟩⟩⟩⟩


end ArtinPrimitiveRoots.Dictionary
