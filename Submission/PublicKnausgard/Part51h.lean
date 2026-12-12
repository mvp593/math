/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51g
section Src_Distinct67_WPD_LongDev_SCUBad
noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
namespace SCU
def B1 (d Z m : ℕ) : Prop := ∃ p ∈ d.primeFactors, Z < p ∧ p ∣ m
def B2 (Z m : ℕ) : Prop := ∃ p, p.Prime ∧ 2 ≤ m.factorization p ∧ Z < p ^ m.factorization p
theorem bad_structure {T θ₁ θ' h M : ℝ} {R R' : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (hRR : R ≤ R') (hR' : 1 ≤ R') {d Dm Z m : ℕ} (hd : 1 ≤ d) (hdT : (d : ℝ) ≤ T ^ θ')
    (hZ : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R')) (hθ : θ' ≤ θ₁)
    (hm : 1 ≤ m) (hu : uu T θ₁ a d Dm m ≠ 0) (hQ : Qset d Z m = ∅) : B1 d Z m ∨ B2 Z m := by
  have hT0 : 0 < T := by linarith
  simp only [uu] at hu
  split_ifs at hu with hcop hlow
  rotate_left
  · exact absurd rfl hu
  · exact absurd rfl hu
  have hcard : m.primeFactors.card ≤ R :=
    (Finset.card_le_card (Nat.primeFactors_mono (Dvd.intro_left d rfl)
      (Nat.mul_ne_zero (by omega) (by omega)))).trans (hc.supp _ hu).2.2
  set Z' : ℝ := T ^ ((θ₁ - θ') / R') with hZ'
  have hZ'1 : 1 ≤ Z' := Real.one_le_rpow hT.le (div_nonneg (by linarith) (by positivity))
  have hbig : ∃ p ∈ m.primeFactors, Z' < ((p ^ m.factorization p : ℕ) : ℝ) := by
    by_contra hno
    push Not at hno
    have hprod : (m : ℝ) ≤ Z' ^ m.primeFactors.card := by
      have hm' : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
        push_cast; rfl
      rw [hm', ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => by positivity) hno
    have hpow : Z' ^ m.primeFactors.card ≤ T ^ (θ₁ - θ') := by
      calc Z' ^ m.primeFactors.card ≤ Z' ^ R' := pow_le_pow_right₀ hZ'1 (hcard.trans hRR)
        _ = T ^ (θ₁ - θ') := by
          rw [hZ', ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
          congr 1; field_simp
    have hdm : T ^ θ₁ < (d : ℝ) * m := by push_cast at hlow; exact hlow
    have hlow' : T ^ θ' * T ^ (θ₁ - θ') = T ^ θ₁ := by
      rw [← Real.rpow_add hT0]; ring_nf
    have : (d : ℝ) * m ≤ T ^ θ' * T ^ (θ₁ - θ') :=
      mul_le_mul hdT (hprod.trans hpow) (Nat.cast_nonneg _) (Real.rpow_nonneg hT0.le _)
    linarith
  obtain ⟨p, hp, hpv⟩ := hbig
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv1 : 1 ≤ m.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  have hZp : Z < p ^ m.factorization p := by
    have : (Z : ℝ) < ((p ^ m.factorization p : ℕ) : ℝ) := lt_of_le_of_lt hZ hpv
    exact_mod_cast this
  rcases Nat.lt_or_ge (m.factorization p) 2 with hv | hv
  · have hv' : m.factorization p = 1 := by omega
    rw [hv', pow_one] at hZp
    left
    by_contra hnot
    have hpd : ¬ p ∣ d := fun hpd => hnot ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩, hZp,
      Nat.dvd_of_mem_primeFactors hp⟩
    have : p ∈ Qset d Z m := Finset.mem_filter.mpr ⟨hp, hv', hpd, hZp⟩
    rw [hQ] at this
    exact absurd this (Finset.notMem_empty p)
  · right; exact ⟨p, hpp, hv, hZp⟩
theorem sum_multiples_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => k ∣ m), (1 : ℝ) / m ≤ (1 + Real.log N) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have himg : (Finset.Icc 1 N).filter (fun m => k ∣ m) = (Finset.Icc 1 (N / k)).image (fun i => k * i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at h1; omega
        · exact h
      · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk h1, ?_⟩, dvd_mul_right k i⟩
      have := (Nat.le_div_iff_mul_le hk).mp h2
      rw [mul_comm]; exact this
  rw [himg, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hk hxy)]
  have h1 : ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / ((k * i : ℕ) : ℝ) =
      (1 / k) * ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  rw [h1, div_eq_mul_one_div (1 + Real.log N), mul_comm (1 + Real.log N)]
  refine mul_le_mul_of_nonneg_left ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans ?_) (by positivity)
  have : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / k) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N k)
  linarith
theorem exists_exp {p Z : ℕ} (hp : 2 ≤ p) : ∃ e, 2 ≤ e ∧ Z < p ^ e :=
  ⟨Z + 2, by omega, lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp _ |>.trans' (by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
open Classical in
def ee (p Z : ℕ) : ℕ := if h : 2 ≤ p then Nat.find (exists_exp (Z := Z) h) else 2
theorem ee_spec {p Z : ℕ} (hp : 2 ≤ p) : 2 ≤ ee p Z ∧ Z < p ^ ee p Z := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_spec (exists_exp hp)
theorem ee_le {p Z v : ℕ} (hp : 2 ≤ p) (hv : 2 ≤ v) (hZ : Z < p ^ v) : ee p Z ≤ v := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_min' (exists_exp hp) ⟨hv, hZ⟩
theorem sum_min_le {Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤ 3 / Real.sqrt Z := by
  set K := Nat.sqrt Z
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hs0 : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ0
  have hK : (K : ℝ) ≤ Real.sqrt Z := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hZ0.le]; exact_mod_cast Nat.sqrt_le' Z
  have hK1 : Real.sqrt Z < K + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' Z
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ K)]
  have h1 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      1 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), (1 : ℝ) / Z :=
          Finset.sum_le_sum fun n _ => min_le_right _ _
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ K)).card : ℝ) * (1 / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (1 / Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((Finset.Icc 2 N).filter (fun n => n ≤ K)) ⊆ Finset.Icc 1 K := by
            intro n hn
            have h := Finset.mem_filter.mp hn
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, h.2⟩
          have hc := Finset.card_le_card this
          rw [Nat.card_Icc] at hc
          exact_mod_cast (by omega : ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card ≤ K)
      _ ≤ Real.sqrt Z * (1 / Z) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 1 / Real.sqrt Z := by
          have h := Real.mul_self_sqrt hZ0.le
          calc Real.sqrt Z * (1 / Z) = Real.sqrt Z / (Real.sqrt Z * Real.sqrt Z) := by rw [h]; ring
            _ = 1 / Real.sqrt Z := by field_simp
  have h2 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      2 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ Finset.Ioo K (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum fun n _ => (min_le_left _ _).trans_eq (one_div _)).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity
          intro n hn
          have h := Finset.mem_filter.mp hn
          exact Finset.mem_Ioo.mpr ⟨by omega, by have := (Finset.mem_Icc.mp h.1).2; omega⟩
      _ ≤ 2 / (K + 1) := sum_Ioo_inv_sq_le K (N + 1)
      _ ≤ 2 / Real.sqrt Z := div_le_div_of_nonneg_left (by norm_num) hs0 hK1.le
  calc _ ≤ 1 / Real.sqrt Z + 2 / Real.sqrt Z := add_le_add h1 h2
    _ = 3 / Real.sqrt Z := by ring
open Classical in
theorem bad_sum_le {d Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => B1 d Z m ∨ B2 Z m), (1 : ℝ) / m ≤
      (1 + Real.log N) * (d.primeFactors.card / Z + 3 / Real.sqrt Z) := by
  classical
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hL : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  set F := Finset.Icc 1 N
  set P1 := d.primeFactors.filter (fun p => Z < p)
  set P2 := (Finset.Icc 2 N).filter Nat.Prime
  have hpt : ∀ m ∈ F, (if B1 d Z m ∨ B2 Z m then (1 : ℝ) / m else 0) ≤
      ∑ p ∈ P1, (if p ∣ m then (1 : ℝ) / m else 0) +
        ∑ p ∈ P2, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    have hnn : 0 ≤ (1 : ℝ) / m := by positivity
    split_ifs with hB
    · rcases hB with ⟨p, hp, hZp, hpm⟩ | ⟨p, hpp, hv, hZp⟩
      · have hpP : p ∈ P1 := Finset.mem_filter.mpr ⟨hp, hZp⟩
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hpm])
        have h2 : 0 ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
      · have hpm : p ∣ m := by
          have : m.factorization p ≠ 0 := by omega
          exact Nat.dvd_of_factorization_pos this
        have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpm).trans hmN
        have hpP : p ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩, hpp⟩
        have hdiv : p ^ ee p Z ∣ m := by
          have hle := ee_le hpp.two_le hv hZp
          exact (pow_dvd_pow p hle).trans (Nat.ordProj_dvd m p)
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hdiv])
        have h2 : 0 ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
    · exact add_nonneg (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
        (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := F)]
  have hA : ∑ p ∈ P1, ∑ m ∈ F, (if p ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (d.primeFactors.card / Z) := by
    calc _ ≤ ∑ p ∈ P1, (1 + Real.log N) / Z := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp'.1).one_lt.le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le hp1 N).trans ?_
          exact div_le_div_of_nonneg_left hL hZ0 (by exact_mod_cast hp'.2.le)
      _ = (P1.card : ℝ) * ((1 + Real.log N) / Z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d.primeFactors.card : ℝ) * ((1 + Real.log N) / Z) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (1 + Real.log N) * (d.primeFactors.card / Z) := by ring
  have hB : ∑ p ∈ P2, ∑ m ∈ F, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (3 / Real.sqrt Z) := by
    calc _ ≤ ∑ p ∈ P2, (1 + Real.log N) * min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Finset.mem_filter.mp hp).2
          obtain ⟨he2, heZ⟩ := ee_spec (Z := Z) hpp.two_le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)) N).trans ?_
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hL
          · have : (p : ℝ) ^ 2 ≤ ((p ^ ee p Z : ℕ) : ℝ) := by
              push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) he2
            exact div_le_div_of_nonneg_left (by norm_num) (by have := hpp.pos; positivity) this
          · exact div_le_div_of_nonneg_left (by norm_num) hZ0 (by exact_mod_cast heZ.le)
      _ = (1 + Real.log N) * ∑ p ∈ P2, min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by rw [Finset.mul_sum]
      _ ≤ (1 + Real.log N) * ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => le_min (by positivity) (by positivity)) hL
      _ ≤ (1 + Real.log N) * (3 / Real.sqrt Z) := mul_le_mul_of_nonneg_left (sum_min_le hZ N) hL
  calc _ ≤ (1 + Real.log N) * (d.primeFactors.card / Z) + (1 + Real.log N) * (3 / Real.sqrt Z) :=
        add_le_add hA hB
    _ = _ := by ring
end SCU
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUBad
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
