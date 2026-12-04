import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart002

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

namespace Proofs.A2Z1
open Filter Topology
open scoped BigOperators Classical
open UniqueFactorizationMonoid

variable {F : Type} [Field F] [NumberField F]

def zeroFreeNodeAux_divisorFinset (I : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) (Ideal.absNorm I)).toFinset.filter
    (fun J => J ∣ I)

def zeroFreeNodeAux_divisorSupport (I : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (normalizedFactors I).toFinset

def zeroFreeNodeAux_divisorCount (I : Ideal (𝓞 F)) : ℕ :=
  Set.ncard {J : Ideal (𝓞 F) | J ∣ I}

lemma zeroFreeNodeAux_divisor_ne_bot {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ∣ I) : J ≠ ⊥ := by
  intro hz
  have hd : (0 : Ideal (𝓞 F)) ∣ I := by simpa [hz] using hJ
  rw [zero_dvd_iff] at hd
  exact hI hd

lemma zeroFreeNodeAux_divisors_finset_card (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    zeroFreeNodeAux_divisorCount I = (zeroFreeNodeAux_divisorFinset I).card := by
  have hnormI : 0 < Ideal.absNorm I := by
    apply Nat.pos_iff_ne_zero.mpr
    intro h
    exact hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hfinite : {J : Ideal (𝓞 F) | J ∣ I}.Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) (Ideal.absNorm I)).subset ?_
    intro J hJ
    simp only [Set.mem_setOf_eq]
    exact Nat.le_of_dvd hnormI (map_dvd Ideal.absNorm hJ)
  have hfinset : hfinite.toFinset = zeroFreeNodeAux_divisorFinset I := by
    ext J
    simp only [zeroFreeNodeAux_divisorFinset, Set.Finite.mem_toFinset, Finset.mem_filter,
      Set.mem_ofPred_eq, Set.mem_setOf_eq]
    constructor
    · intro hJ
      exact ⟨Nat.le_of_dvd hnormI (map_dvd Ideal.absNorm hJ), hJ⟩
    · exact And.right
  unfold zeroFreeNodeAux_divisorCount
  rw [Set.ncard_eq_toFinset_card _ hfinite, hfinset]

lemma zeroFreeNodeAux_divisor_card_le_factor_product (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (zeroFreeNodeAux_divisorFinset I).card ≤
      ∏ P ∈ zeroFreeNodeAux_divisorSupport I, ((normalizedFactors I).count P + 1) := by
  change (zeroFreeNodeAux_divisorFinset I).card ≤
    ∏ P ∈ (normalizedFactors I).toFinset, ((normalizedFactors I).count P + 1)
  rw [← Multiset.card_Iic]
  apply Finset.card_le_card_of_injOn normalizedFactors
  · intro J hJ
    change normalizedFactors J ∈ Finset.Iic (normalizedFactors I)
    rw [Finset.mem_Iic]
    exact (dvd_iff_normalizedFactors_le_normalizedFactors
      (zeroFreeNodeAux_divisor_ne_bot hI (Finset.mem_filter.mp hJ).2) hI).mp
        (Finset.mem_filter.mp hJ).2
  · intro J hJ K hK he
    calc
      J = (normalizedFactors J).prod :=
        (Ideal.prod_normalizedFactors_eq_self
          (zeroFreeNodeAux_divisor_ne_bot hI (Finset.mem_filter.mp hJ).2)).symm
      _ = (normalizedFactors K).prod := congrArg Multiset.prod he
      _ = K := Ideal.prod_normalizedFactors_eq_self
        (zeroFreeNodeAux_divisor_ne_bot hI (Finset.mem_filter.mp hK).2)

lemma zeroFreeNodeAux_support_prime {I P : Ideal (𝓞 F)} (hP : P ∈ zeroFreeNodeAux_divisorSupport I) : Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

lemma zeroFreeNodeAux_support_norm_two_le {I P : Ideal (𝓞 F)} (hP : P ∈ zeroFreeNodeAux_divisorSupport I) :
    2 ≤ Ideal.absNorm P := by
  have hp := zeroFreeNodeAux_support_prime hP
  have h0 : Ideal.absNorm P ≠ 0 := by
    intro h
    exact hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm P ≠ 1 := by
    intro h
    have ht := Ideal.absNorm_eq_one_iff.mp h
    apply hp.not_isUnit
    rw [ht]
    simpa only [Ideal.one_eq_top] using (show IsUnit (1 : Ideal (𝓞 F)) from isUnit_one)
  omega

lemma zeroFreeNodeAux_norm_factor_product (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ P ∈ zeroFreeNodeAux_divisorSupport I,
      (Ideal.absNorm P : ℝ) ^ (normalizedFactors I).count P) =
      (Ideal.absNorm I : ℝ) := by
  have he := congrArg (fun J : Ideal (𝓞 F) => (Ideal.absNorm J : ℝ))
    (Ideal.prod_normalizedFactors_eq_self hI)
  rw [Finset.prod_multiset_count] at he
  simpa only [zeroFreeNodeAux_divisorSupport, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] using he

lemma zeroFreeNodeAux_linear_le_geometric (b : ℝ) (hb : 1 < b) (n : ℕ) :
    (n : ℝ) + 1 ≤ (1 + (b - 1)⁻¹) * b ^ n := by
  have hδ : 0 < b - 1 := sub_pos.mpr hb
  have hn := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ b by linarith) n
  have hn' : (n : ℝ) ≤ b ^ n / (b - 1) := by
    apply (le_div_iff₀ hδ).mpr
    linarith
  have h1 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ hb.le
  calc
    (n : ℝ) + 1 ≤ b ^ n / (b - 1) + b ^ n := add_le_add hn' h1
    _ = _ := by ring

/-- The usual small-power bound for the number of ideal divisors over any number field. -/
theorem ideal_divisor_count_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      (Set.ncard {J : Ideal (𝓞 F) | J ∣ I} : ℝ) ≤ C * (Ideal.absNorm I : ℝ) ^ ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  let small : Finset (Ideal (𝓞 F)) :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) N).toFinset
  let b : ℝ := (2 : ℝ) ^ ε
  have hb : 1 < b := by
    dsimp [b]
    exact Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := by
    dsimp [c]
    have hi : 0 ≤ (b - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hb.le)
    linarith
  refine ⟨c ^ small.card, by positivity, ?_⟩
  intro I hI
  let S := zeroFreeNodeAux_divisorSupport I
  let e := fun P : Ideal (𝓞 F) => (normalizedFactors I).count P
  have hfac (P : Ideal (𝓞 F)) (hP : P ∈ S) :
      ((e P + 1 : ℕ) : ℝ) ≤
        (if P ∈ small then c else 1) * ((Ideal.absNorm P : ℝ) ^ ε) ^ e P := by
    have hnorm : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast zeroFreeNodeAux_support_norm_two_le hP
    have hbase : b ≤ (Ideal.absNorm P : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) hnorm hε.le
    by_cases hp : P ∈ small
    · rw [ite_eq_left hp]
      have hlin := zeroFreeNodeAux_linear_le_geometric b hb (e P)
      have hl : ((e P + 1 : ℕ) : ℝ) ≤ c * b ^ e P := by
        simpa only [Nat.cast_add, Nat.cast_one, c] using hlin
      apply hl.trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    · rw [ite_eq_right hp, one_mul]
      have hn : N ≤ Ideal.absNorm P := by
        have : ¬ Ideal.absNorm P ≤ N := fun h => hp (by simpa [small] using h)
        omega
      have hp2 := hN _ hn
      calc
        _ ≤ (2 : ℝ) ^ e P := by
          have hh := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) (e P)
          norm_num at hh ⊢
          linarith
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hp2 _
  have hprod := Finset.prod_le_prod₀
    (fun P (_ : P ∈ S) => (by positivity : 0 ≤ ((e P + 1 : ℕ) : ℝ))) hfac
  have hconst : (∏ P ∈ S, if P ∈ small then c else 1) ≤ c ^ small.card := by
    have he : (∏ P ∈ S, if P ∈ small then c else 1) = c ^ (S ∩ small).card := by simp []
    rw [he]
    exact pow_le_pow_right₀ hc (Finset.card_le_card Finset.inter_subset_right)
  have hpow : (∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ ε) ^ e P) =
      (Ideal.absNorm I : ℝ) ^ ε := by
    calc
      _ = ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ e P) ^ ε := by
        apply Finset.prod_congr rfl
        intro P hP
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [mul_comm]
      _ = (∏ P ∈ S, (Ideal.absNorm P : ℝ) ^ e P) ^ ε :=
        Real.finsetProd_rpow S _ (fun _ _ => by positivity) ε
      _ = _ := by rw [zeroFreeNodeAux_norm_factor_product I hI]
  have hcard : ((zeroFreeNodeAux_divisorFinset I).card : ℝ) ≤
      ∏ P ∈ S, ((e P + 1 : ℕ) : ℝ) := by
    exact_mod_cast zeroFreeNodeAux_divisor_card_le_factor_product I hI
  have hcount : (zeroFreeNodeAux_divisorCount I : ℝ) ≤
      ∏ P ∈ S, ((e P + 1 : ℕ) : ℝ) := by
    rw [zeroFreeNodeAux_divisors_finset_card I hI]
    exact hcard
  have hfinal : (zeroFreeNodeAux_divisorCount I : ℝ) ≤
      c ^ small.card * (Ideal.absNorm I : ℝ) ^ ε := by
    apply hcount.trans
    rw [Finset.prod_mul_distrib, hpow] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  simpa [zeroFreeNodeAux_divisorCount] using hfinal


end Proofs.A2Z1

end ArtinPrimitiveRoots.A2
