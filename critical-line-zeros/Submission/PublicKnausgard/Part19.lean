/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part18
section Src_BHB_Red_Lin1Aux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red.Lin1Aux
def divFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}) ≃ {n // n ∈ m.divisors} where
  toFun b := ⟨b.1.1, by
    have h : (b.1.2 + 1) * b.1.1 = m := b.2
    rw [Nat.mem_divisors]
    exact ⟨⟨b.1.2 + 1, h.symm.trans (mul_comm _ _)⟩, hm⟩⟩
  invFun n := ⟨(n.1, m / n.1 - 1), by
    have hn := Nat.mem_divisors.mp n.2
    have hpos : 0 < m / n.1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hn.1)
        (Nat.pos_of_dvd_of_pos hn.1 (Nat.pos_of_ne_zero hm))
    change (m / n.1 - 1 + 1) * n.1 = m
    rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hn.1]⟩
  left_inv b := by
    obtain ⟨⟨n, i⟩, h⟩ := b
    have h : (i + 1) * n = m := h
    have hb1 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h.symm hm
      · exact h0
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change m / n - 1 = i
      subst h
      rw [Nat.mul_div_cancel _ hb1, Nat.add_sub_cancel]
  right_inv n := rfl
theorem tsum_divisors_mul_aux {c W : ℕ → ℂ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖W ((p.2 + 1) * p.1)‖)) :
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) := by
  set f : ℕ × ℕ → ℂ := fun p => c p.1 * W ((p.2 + 1) * p.1) with hf
  have hfs : Summable f := by
    apply Summable.of_norm
    refine hs.congr fun p => ?_
    rw [hf, norm_mul]
  have h1 : ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) = ∑' p : ℕ × ℕ, f p := by
    rw [hfs.tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
  rw [h1]
  have h2 := hfs.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => (p.2 + 1) * p.1)
  rw [← h2.tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm
    rw [Nat.divisors_zero, Finset.sum_empty, zero_mul]
    symm
    convert tsum_zero with b
    have h : (b.1.2 + 1) * b.1.1 = 0 := b.2
    have h0 : b.1.1 = 0 := by
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    rw [hf]
    simp only
    rw [h0, hc0, zero_mul]
  · have h3 : ∀ b : ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}), f b.1 = c b.1.1 * W m := by
      intro b
      have h : (b.1.2 + 1) * b.1.1 = m := b.2
      rw [hf]
      simp only
      rw [h]
    rw [tsum_congr h3, tsum_mul_right]
    congr 1
    rw [← Finset.tsum_subtype m.divisors c]
    exact ((divFiberEquiv m hm).tsum_eq (fun n : {n // n ∈ m.divisors} => c n.1)).symm
theorem rpow_major_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    (1 + t) ^ (-(3 / 2) : ℝ) ≤ t ^ (-(1 + ε)) := by
  calc (1 + t) ^ (-(3 / 2) : ℝ) ≤ (1 + t) ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ t ^ (-(1 + ε)) := Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
theorem tsum_major_j_aux {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ a : ℝ, 0 < a →
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) ∧
    ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ C * a ^ (-(1 + ε)) := by
  have hS : Summable (fun j : ℤ => |(j : ℝ)| ^ (-(1 + ε))) :=
    Real.summable_abs_int_rpow (by linarith)
  refine ⟨∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)), fun a ha => ?_⟩
  have hle : ∀ j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := by
    intro j
    split_ifs with hj
    · positivity
    · have hj' : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      rw [← Real.mul_rpow hj'.le ha.le]
      exact rpow_major_le hε hε' (mul_pos hj' ha)
  have hnn : ∀ j : ℤ, 0 ≤ (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) := by
    intro j
    split_ifs
    · exact le_rfl
    · positivity
  have hS' := hS.mul_right (a ^ (-(1 + ε)))
  have hsum := Summable.of_nonneg_of_le hnn hle hS'
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ ∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := hsum.tsum_le_tsum hle hS'
    _ = (∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε))) * a ^ (-(1 + ε)) := tsum_mul_right
theorem summable_int_inv_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => 1 / (1 + |(j : ℝ)| * a) ^ 2) := by
  obtain ⟨C, hC⟩ := tsum_major_j_aux (ε := 1 / 2) (by norm_num) le_rfl
  have h1 := (hC a ha).1
  have h2 : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun j hj => by
      rw [Finset.mem_singleton] at hj
      rw [if_neg hj])
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h1.add h2)
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg hj, if_neg hj, add_zero]
    have hb : 1 ≤ 1 + |(j : ℝ)| * a := by
      have : 0 ≤ |(j : ℝ)| * a := by positivity
      linarith
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
theorem summable_int_of_decay {G : ℤ → ℂ} {K a : ℝ} (ha : 0 < a)
    (h : ∀ j : ℤ, ‖G j‖ ≤ K / (1 + |(j : ℝ)| * a) ^ 2) : Summable G :=
  Summable.of_norm_bounded ((summable_int_inv_sq ha).mul_left K) (fun j => by
    rw [mul_one_div]
    exact h j)
theorem summable_ite_ne_zero {G : ℤ → ℂ} (h : Summable G) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else G j) := by
  have hn : Summable (fun j : ℤ => ‖G j‖) := h.norm
  refine Summable.of_norm_bounded hn (fun j => ?_)
  by_cases hj : j = 0
  · rw [if_pos hj, norm_zero]
    exact norm_nonneg _
  · rw [if_neg hj]
theorem tsum_int_ne_zero {G : ℤ → ℂ} (h : Summable G) :
    ∑' j : ℤ, (if j = 0 then (0 : ℂ) else G j)
      = ∑' i : ℕ, (G ((i + 1 : ℕ) : ℤ) + G (-((i + 1 : ℕ) : ℤ))) := by
  have h0 := summable_ite_ne_zero h
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℂ, F = fun j : ℤ => if j = 0 then (0 : ℂ) else G j := ⟨_, rfl⟩
  rw [← hF] at h0 ⊢
  have h1 : Summable (fun i : ℕ => F (i : ℤ)) := h0.comp_injective Nat.cast_injective
  have hinj : Function.Injective (fun i : ℕ => -((i : ℤ) + 1)) := fun a b hab => by
    have : -((a : ℤ) + 1) = -((b : ℤ) + 1) := hab
    omega
  have h2 : Summable (fun i : ℕ => F (-((i : ℤ) + 1))) := h0.comp_injective hinj
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  have h3 : Summable (fun i : ℕ => F ((i + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr h1
  have hF0 : F ((0 : ℕ) : ℤ) = 0 := by rw [hF]; simp
  rw [hF0, zero_add, ← h3.tsum_add h2]
  refine tsum_congr fun i => ?_
  have e1 : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have e2 : -((i : ℤ) + 1) ≠ 0 := by omega
  rw [hF]
  simp only [if_neg e1, if_neg e2]
  push_cast
  rfl
theorem norm_wtwo_le (h : ℝ → ℝ) (T x : ℝ) :
    ‖wtwo h T x‖ ≤ |h (-(2 * π * x / T))| + |h (2 * π * x / T)| := by
  unfold wtwo
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
theorem abs_log_div_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    |Real.log ((n : ℝ) / k)| ≤ Real.log n + Real.log k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h2 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  rw [Real.log_div hn0.ne' hk0.ne', abs_le]
  constructor <;> linarith
theorem ofWeight_k (w : Weight) : (Bump.ofWeight w).k = w.k := rfl
theorem ofWeight_kappa (w : Weight) : (Bump.ofWeight w).kappa = w.kappa := rfl
theorem abs_freq_eq {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (j : ℤ) :
    |2 * π * (j : ℝ) * n / (k * T)| = |(j : ℝ)| * (2 * π * n / (k * T)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k * T),
    abs_of_pos Real.pi_pos, abs_two, Nat.abs_cast]
  ring
theorem norm_Lterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) :
    ‖Lterm1 w T k n j‖
      = |Real.log ((n : ℝ) / k) / k| * |w.h (-(2 * π * j * n / (k * T)))| := by
  unfold Lterm1
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
theorem summable_Lterm1 (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Lterm1 w T k n j) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < 2 * π * n / (k * T) := by positivity
  refine summable_int_of_decay (K := |Real.log ((n : ℝ) / k) / k| * C) ha (fun j => ?_)
  rw [norm_Lterm1, mul_div_assoc (|Real.log ((n : ℝ) / k) / k|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := hC (-(2 * π * j * n / (k * T)))
  rwa [abs_neg, abs_freq_eq hT hk] at this
theorem norm_Iterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) :
    ‖Iterm1 w T k n j‖ = 1 / (k : ℝ) * ‖Iex w.k T (Real.log ((n : ℝ) / k))
      ((n : ℝ) / (k * Xtr T)) (2 * π * j * n / (k * T))‖ := by
  unfold Iterm1
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
theorem exp_kappa_le_two (w : Weight) {T : ℝ} (hT : max 1 (w.kappa / Real.log 2) ≤ T) :
    Real.exp (w.kappa / T) ≤ 2 := by
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h2 := (le_max_right _ _).trans hT
  rw [div_le_iff₀ log_two_pos] at h2
  have h3 : w.kappa / T ≤ Real.log 2 := by
    rw [div_le_iff₀ hT0]
    linarith
  calc Real.exp (w.kappa / T) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
    _ = 2 := Real.exp_log (by norm_num)
theorem Xtr_eq {T : ℝ} (hT : 0 < T) : Xtr T = T ^ (1 / 2 : ℝ) * T := by
  unfold Xtr
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hT, Real.rpow_one]
theorem far_decay {T t u : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (htu : t ≤ u) (hTu : T ^ (1 / 2 : ℝ) ≤ u) :
    1 / (1 + u) ^ 4 ≤ T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
  have hu : 0 ≤ u := ht.trans htu
  have hT2 : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
  have h1 : (1 + t) ^ (3 / 2 : ℝ) ≤ (1 + u) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h2 : T ^ (1 / 2 : ℝ) ≤ (1 + u) ^ (5 / 2 : ℝ) := by
    calc T ^ (1 / 2 : ℝ) ≤ 1 + u := by linarith
      _ = (1 + u) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + u) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : (1 + u) ^ 4 = (1 + u) ^ (5 / 2 : ℝ) * (1 + u) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]
    norm_num
  have h4 : 0 < (1 + t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg hT.le, Real.rpow_neg (by linarith), ← mul_inv, one_div]
  apply inv_anti₀ (by positivity)
  rw [h3]
  exact mul_le_mul h2 h1 h4.le (by positivity)
theorem summable_major_j {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC⟩ := tsum_major_j_aux (ε := 1 / 2) (by norm_num) le_rfl
  refine (hC (a / b) (div_pos ha hb)).1.congr fun j => ?_
  rw [mul_div_assoc]
theorem major_j_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℤ) :
    0 ≤ (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) := by
  split_ifs
  · exact le_rfl
  · positivity
theorem tsum_major_j_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a / b) ^ (-(3 / 2) : ℝ)) :=
  tsum_nonneg fun j => major_j_nonneg ha hb j
end BHB.Red.Lin1Aux
end
end Src_BHB_Red_Lin1Aux1
section Src_BHB_Red_Lin1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red
theorem tsum_divisors_mul {c W : ℕ → ℂ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖W ((p.2 + 1) * p.1)‖)) :
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) :=
  Lin1Aux.tsum_divisors_mul_aux hc0 hs
theorem summable_Lin1_double (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : ℕ × ℕ => ‖((Λ p.1 * Real.log ((p.1 : ℝ) / k) : ℝ) : ℂ)‖
      * ‖wtwo w.h T ((((p.2 + 1) * p.1 : ℕ) : ℝ) / k)‖) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set a : ℝ := 2 * π / (k * T) with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := 2 * C * (1 + Real.log k) / a ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hG : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hF
  have hFG := (hF.mul_of_nonneg hG (fun n => by positivity) (fun i => by positivity)).mul_left K
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hFG
  obtain ⟨n, i⟩ := p
  simp only
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero, norm_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hi0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      have : 1 ≤ i + 1 := by omega
      exact_mod_cast this
    have h1 : ‖((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)‖ ≤ (n : ℝ) ^ 2 * (1 + Real.log k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have e1 : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have e2 : |Real.log ((n : ℝ) / k)| ≤ n * (1 + Real.log k) := by
        refine (Lin1Aux.abs_log_div_le hn hk).trans ?_
        have := Real.log_le_self hn0.le
        nlinarith
      calc Λ n * |Real.log ((n : ℝ) / k)| ≤ n * (n * (1 + Real.log k)) :=
            mul_le_mul e1 e2 (abs_nonneg _) hn0.le
        _ = (n : ℝ) ^ 2 * (1 + Real.log k) := by ring
    have hx : 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T = a * (((i + 1 : ℕ) : ℝ) * n) := by
      rw [ha]
      push_cast
      field_simp
    have hpos : 0 < a * (((i + 1 : ℕ) : ℝ) * n) := by positivity
    have hdec : ∀ s : ℝ, |s| = a * (((i + 1 : ℕ) : ℝ) * n) →
        |w.h s| ≤ C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) := by
      intro s hs
      refine (hC s).trans ?_
      rw [hs]
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      calc a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
          ≤ a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4 := by
            have e : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((i + 1 : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_right₀ hi1 (by norm_num)
            gcongr
        _ = (a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by ring
        _ ≤ (1 + a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by
            gcongr
            linarith
    have h2 : ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)‖
        ≤ 2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4)) := by
      refine (Lin1Aux.norm_wtwo_le _ _ _).trans ?_
      have e1 := hdec (-(2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T))
        (by rw [abs_neg, hx, abs_of_pos hpos])
      have e2 := hdec (2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T)
        (by rw [hx, abs_of_pos hpos])
      linarith
    calc ‖((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)‖ * ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)‖
        ≤ ((n : ℝ) ^ 2 * (1 + Real.log k))
          * (2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K * (((n : ℝ) ^ 2)⁻¹ * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [hK]
          field_simp
theorem tsum_Lterm1 (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => if j = 0 then 0 else Lterm1 w T k n j) ∧
    ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ((Real.log ((n : ℝ) / k) / k : ℝ) : ℂ)
        * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k) := by
  have hL := Lin1Aux.summable_Lterm1 w hT hk hn
  refine ⟨Lin1Aux.summable_ite_ne_zero hL, ?_⟩
  rw [Lin1Aux.tsum_int_ne_zero hL, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hx1 : (((i + 1 : ℕ) : ℤ) : ℝ) * n / k = (((i + 1) * n : ℕ) : ℝ) / k := by
    push_cast; ring
  have hx2 : 2 * π * (((i + 1 : ℕ) : ℤ) : ℝ) * n / (k * T)
      = 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T := by
    push_cast; field_simp
  have hx3 : -(((-((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * n / k) = (((i + 1) * n : ℕ) : ℝ) / k := by
    push_cast; ring
  have hx4 : -(2 * π * ((-((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * n / (k * T))
      = 2 * π * ((((i + 1) * n : ℕ) : ℝ) / k) / T := by
    push_cast; field_simp
  unfold Lterm1 wtwo
  rw [hx1, hx2, hx3, hx4]
  ring
theorem Lin1_eq_Lsum1 (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) : Lin1 w.h θ T = Lsum1 w θ T := by
  unfold Lin1 Lsum1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)) 0 = 0 := by
    simp
  have h1 : ∑' m : ℕ, (acoef k m : ℂ) * wtwo w.h T ((m : ℝ) / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ))
      (W := fun m : ℕ => wtwo w.h T ((m : ℝ) / k)) hc0 (summable_Lin1_double w hT hk1)]
    refine tsum_congr fun m => ?_
    unfold acoef
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [(tsum_Lterm1 w hT hk1 hn).2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring
theorem summable_Iterm1 (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Iterm1 w T k n j) := by
  obtain ⟨C, hC⟩ := Iex_decay (Bump.ofWeight w) 2
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have ha : (0 : ℝ) < 2 * π * n / (k * T) := by positivity
  have hx : (0 : ℝ) < (n : ℝ) / (k * Xtr T) := by positivity
  refine Lin1Aux.summable_int_of_decay
    (K := 1 / (k : ℝ) * (C * (|Real.log ((n : ℝ) / k)| + 1))) ha (fun j => ?_)
  rw [Lin1Aux.norm_Iterm1, mul_div_assoc (1 / (k : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := hC T hT (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) (2 * π * j * n / (k * T)) hx
  rwa [Lin1Aux.abs_freq_eq hT0 hk, Lin1Aux.ofWeight_k] at this
theorem Iterm1_eq_zero (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k →
    4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0 := by
  refine ⟨max 1 (w.kappa / Real.log 2), fun T hT k n hk hn j => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hx : 2 * Real.exp ((Bump.ofWeight w).kappa / T) ≤ (n : ℝ) / (k * Xtr T) := by
    rw [Lin1Aux.ofWeight_kappa, le_div_iff₀ (by positivity)]
    have := Lin1Aux.exp_kappa_le_two w hT
    have h4 : 2 * Real.exp (w.kappa / T) * (k * Xtr T) ≤ 4 * (k * Xtr T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h0 := Iex_eq_zero (Bump.ofWeight w) hT0 hx (Real.log ((n : ℝ) / k))
    (2 * π * j * n / (k * T))
  rw [Lin1Aux.ofWeight_k] at h0
  unfold Iterm1
  rw [h0, mul_zero]
theorem norm_Iterm1_zero_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    ‖Iterm1 w T k n 0‖ ≤ C / (k * T) * (|Real.log ((n : ℝ) / k)| + 1) := by
  obtain ⟨C, hC⟩ := Iex_zero (Bump.ofWeight w) (integral_ofWeight w)
  refine ⟨C, 1, fun T hT k n hk hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hx : (0 : ℝ) < (n : ℝ) / (k * Xtr T) := by positivity
  have h0 := hC T hT (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) hx
  rw [Lin1Aux.ofWeight_k] at h0
  have hz : 2 * π * ((0 : ℤ) : ℝ) * n / (k * T) = 0 := by
    rw [Int.cast_zero, mul_zero, zero_mul, zero_div]
  rw [Lin1Aux.norm_Iterm1, hz]
  calc 1 / (k : ℝ) * ‖Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) 0‖
      ≤ 1 / (k : ℝ) * (C * (|Real.log ((n : ℝ) / k)| + 1) / T) :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = C / (k * T) * (|Real.log ((n : ℝ) / k)| + 1) := by
        field_simp
theorem Iterm1_sub_Lterm1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, 1 ≤ k →
    1 ≤ n → ∀ j : ℤ, j ≠ 0 →
    ‖Iterm1 w T k n j - Lterm1 w T k n j‖
      ≤ C / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ)
        * (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := Iex_sub_lin_near (Bump.ofWeight w)
  obtain ⟨C₂, hC₂⟩ := Iex_sub_lin_far (Bump.ofWeight w) 4
  refine ⟨max C₁ 0 + max C₂ 0, max 1 (w.kappa / Real.log 2), fun T hT k n hk hn j hj => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hj1 : 1 ≤ |(j : ℝ)| := by
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
    exact_mod_cast this
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log ((n : ℝ) / k) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) / (k * Xtr T) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * π * j * n / (k * T) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |(j : ℝ)| * n / (k * T) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have hξt : |ξ| = 2 * π * t := by
    rw [hξ, ht, Lin1Aux.abs_freq_eq hT0 hk]
    ring
  have htξ : t ≤ |ξ| := by
    rw [hξt]
    nlinarith [Real.pi_gt_three]
  have hl0 : 0 ≤ |l| + 1 := by positivity
  have hT2 : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
  have ht2 : 0 < (1 + t) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hdiff : Iterm1 w T k n j - Lterm1 w T k n j
      = ((1 / (k : ℝ) : ℝ) : ℂ) * e (-((j : ℝ) * n / k))
        * (Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)) := by
    unfold Iterm1 Lterm1
    rw [w.h_eq (-ξ), hl, hx, hξ]
    push_cast
    ring
  have hnorm : ‖Iterm1 w T k n j - Lterm1 w T k n j‖
      = 1 / k * ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖ := by
    rw [hdiff, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hmain : ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
      ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
    by_cases hnear : x * Real.exp (w.kappa / T) ≤ 1
    · have h := hC₁ T hT1 l x ξ hx0 hnear
      rw [Lin1Aux.ofWeight_k] at h
      have hmono : (1 + |ξ|) ^ (-(3 / 2) : ℝ) ≤ (1 + t) ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      calc ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
          ≤ C₁ * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := h
        _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
              * (1 + t) ^ (-(3 / 2) : ℝ) := by
            have hc : C₁ ≤ max C₁ 0 + max C₂ 0 := by
              have := le_max_left C₁ 0
              have := le_max_right C₂ 0
              linarith
            have hc0 : 0 ≤ max C₁ 0 + max C₂ 0 :=
              add_nonneg (le_max_right _ _) (le_max_right _ _)
            have h5 : 0 ≤ (1 + |ξ|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
            calc C₁ * (|l| + 1) * T ^ (-(1 / 2) : ℝ) * (1 + |ξ|) ^ (-(3 / 2) : ℝ)
                ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
                    * (1 + |ξ|) ^ (-(3 / 2) : ℝ) := by
                  gcongr
              _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
                    * (1 + t) ^ (-(3 / 2) : ℝ) := by
                  gcongr
    · have h := hC₂ T hT1 l x ξ hx0
      rw [Lin1Aux.ofWeight_k] at h
      have hexp := Lin1Aux.exp_kappa_le_two w hT
      have hfar : 1 < x * 2 := by
        have h6 : x * Real.exp (w.kappa / T) ≤ x * 2 := mul_le_mul_of_nonneg_left hexp hx0.le
        linarith [not_le.mp hnear]
      have hnk : (n : ℝ) / (k * T) = x * T ^ (1 / 2 : ℝ) := by
        rw [hx, Lin1Aux.Xtr_eq hT0]
        have := (Real.rpow_pos_of_pos hT0 (1 / 2 : ℝ)).ne'
        field_simp
      have hTξ : T ^ (1 / 2 : ℝ) ≤ |ξ| := by
        have hTh : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
        have h7 : x * T ^ (1 / 2 : ℝ) ≤ t := by
          rw [← hnk, ht, mul_div_assoc]
          exact le_mul_of_one_le_left (by positivity) hj1
        rw [hξt]
        have h8 : T ^ (1 / 2 : ℝ) ≤ 2 * (x * T ^ (1 / 2 : ℝ)) := by nlinarith
        nlinarith [Real.pi_gt_three]
      have hfd := Lin1Aux.far_decay hT0 ht0.le htξ hTξ
      have hc : C₂ ≤ max C₁ 0 + max C₂ 0 := by
        have := le_max_right C₁ 0
        have := le_max_left C₂ 0
        linarith
      have hc0 : 0 ≤ max C₁ 0 + max C₂ 0 :=
        add_nonneg (le_max_right _ _) (le_max_right _ _)
      calc ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
          ≤ C₂ * (|l| + 1) / (1 + |ξ|) ^ 4 := h
        _ = C₂ * (|l| + 1) * (1 / (1 + |ξ|) ^ 4) := by ring
        _ ≤ (max C₁ 0 + max C₂ 0) * (|l| + 1)
              * (T ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) := by
            gcongr
        _ = (max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
              * (1 + t) ^ (-(3 / 2) : ℝ) := by ring
  rw [hnorm, ← hl, ← ht]
  calc 1 / (k : ℝ) * ‖Iex w.k T l x ξ - (l : ℂ) * Zeta23.paperFT w.k ((-ξ : ℝ) : ℂ)‖
      ≤ 1 / (k : ℝ) * ((max C₁ 0 + max C₂ 0) * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + t) ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (max C₁ 0 + max C₂ 0) / k * (|l| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + t) ^ (-(3 / 2) : ℝ) := by ring
theorem tsum_major_j {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ a : ℝ, 0 < a →
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) ∧
    ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ C * a ^ (-(1 + ε)) :=
  Lin1Aux.tsum_major_j_aux hε hε'
theorem summable_vonMangoldt_log {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))) := by
  have hS : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + ε / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (hS.mul_left (4 / ε * (1 + 4 / ε)))
  · have := Real.log_natCast_nonneg n
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [ArithmeticFunction.map_zero, zero_mul, zero_mul]
      positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have h1 : Real.log n ≤ 4 / ε * (n : ℝ) ^ (ε / 4) := by
        have := Real.log_le_rpow_div hn0.le (show 0 < ε / 4 by positivity)
        calc Real.log n ≤ (n : ℝ) ^ (ε / 4) / (ε / 4) := this
          _ = 4 / ε * (n : ℝ) ^ (ε / 4) := by field_simp
      have h2 : 1 ≤ (n : ℝ) ^ (ε / 4) := Real.one_le_rpow hn1 (by positivity)
      have h3 : Λ n ≤ 4 / ε * (n : ℝ) ^ (ε / 4) := ArithmeticFunction.vonMangoldt_le_log.trans h1
      have h4 : 1 + Real.log n ≤ (1 + 4 / ε) * (n : ℝ) ^ (ε / 4) := by
        have : 0 ≤ 4 / ε := by positivity
        nlinarith
      have h5 : (n : ℝ) ^ (-(1 + ε / 2))
          = (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1
        ring
      have h6 : 0 ≤ (n : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg hn0.le _
      calc Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
          ≤ (4 / ε * (n : ℝ) ^ (ε / 4)) * ((1 + 4 / ε) * (n : ℝ) ^ (ε / 4))
              * (n : ℝ) ^ (-(1 + ε)) := by
            refine mul_le_mul_of_nonneg_right ?_ h6
            exact mul_le_mul h3 h4 (by linarith) (by positivity)
        _ = 4 / ε * (1 + 4 / ε) * (n : ℝ) ^ (-(1 + ε / 2)) := by
            rw [h5]
            ring
theorem major1_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ k : ℕ,
    1 ≤ k → (k : ℝ) ≤ T →
    Summable (fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))) ∧
    ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ C * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by
  obtain ⟨C₀, hC₀⟩ := Lin1Aux.tsum_major_j_aux hε hε'
  have hS := summable_vonMangoldt_log hε
  refine ⟨3 * max C₀ 0 * ∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)),
    fun T hT k hk hkT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT0 : (0 : ℝ) < k * T := by positivity
  have hlT : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  have hlk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
  have hle : ∀ n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
        * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [ArithmeticFunction.map_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have h1 : |Real.log ((n : ℝ) / k)| + 1 ≤ (1 + Real.log n) * (3 * Real.log T) := by
        have := Lin1Aux.abs_log_div_le hn hk
        nlinarith
      have h2 : ∑' j : ℤ, (if j = 0 then (0 : ℝ)
            else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
          ≤ max C₀ 0 * ((n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε)) := by
        have h3 := (hC₀ ((n : ℝ) / (k * T)) (div_pos hn0 hkT0)).2
        have h4 : (fun j : ℤ => if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
            = fun j : ℤ => if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * (n / (k * T))) ^ (-(3 / 2) : ℝ) := by
          funext j
          rw [mul_div_assoc]
        have h5 : ((n : ℝ) / (k * T)) ^ (-(1 + ε))
            = (n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε) := by
          rw [Real.div_rpow hn0.le hkT0.le, Real.rpow_neg hkT0.le, div_inv_eq_mul]
        rw [h4]
        refine h3.trans ?_
        rw [h5]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      calc Λ n * (|Real.log ((n : ℝ) / k)| + 1)
            * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
                else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
          ≤ Λ n * ((1 + Real.log n) * (3 * Real.log T))
            * (max C₀ 0 * ((n : ℝ) ^ (-(1 + ε)) * ((k : ℝ) * T) ^ (1 + ε))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg)
              h2 (Lin1Aux.tsum_major_j_nonneg hn0.le hkT0.le) ?_
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        _ = Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
              * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := by ring
  have hnn : ∀ n : ℕ, 0 ≤ Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) := fun n =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (Lin1Aux.tsum_major_j_nonneg (Nat.cast_nonneg n) hkT0.le)
  have hS' := hS.mul_right (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T)
  have hsum := Summable.of_nonneg_of_le hnn hle hS'
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
      ≤ ∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))
          * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) :=
        hsum.tsum_le_tsum hle hS'
    _ = (∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)))
          * (3 * max C₀ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) := tsum_mul_right
    _ = 3 * max C₀ 0 * (∑' n : ℕ, Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)))
          * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by ring
namespace Lin1Aux
theorem log_four_mul_le {θ T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : (k : ℝ) ≤ T ^ θ) :
    Real.log (4 * (k : ℝ) * Xtr T) ≤ (θ + 4) * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4 : Real.log 4 ≤ 2 * Real.log T := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
    linarith
  have hlk : Real.log k ≤ θ * Real.log T := by
    rw [← Real.log_rpow hT0]
    exact Real.log_le_log hk0 hkT
  rw [Real.log_mul (by positivity) hX.ne', Real.log_mul (by norm_num) hk0.ne', log_Xtr hT0]
  linarith
theorem norm_tsum_Iterm1_zero_le {w : Weight} {θ T T₁ T₂ C₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → ∀ k n : ℕ, 1 ≤ k →
      4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0)
    (hC₁ : ∀ T : ℝ, T₂ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      ‖Iterm1 w T k n 0‖ ≤ C₁ / (k * T) * (|Real.log ((n : ℝ) / k)| + 1))
    (hT : 2 ≤ T) (hTT₁ : T₁ ≤ T) (hTT₂ : T₂ ≤ T) {k : ℕ} (hk : 1 ≤ k)
    (hkT : (k : ℝ) ≤ T ^ θ) :
    ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < Xtr T := Xtr_pos hT0
  have hX1 : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hlT : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 4 * (k : ℝ) * Xtr T := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hkY : (k : ℝ) ≤ Y := by rw [hY]; nlinarith
  have hLY : Real.log Y ≤ (θ + 4) * Real.log T := by rw [hY]; exact log_four_mul_le hT hk hkT
  have hLY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
  have hzero : ∀ n ∉ Finset.Icc 1 ⌊Y⌋₊, (Λ n : ℂ) * Iterm1 w T k n 0 = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this
      simp
    · have h1 : Y < (n : ℝ) := Nat.lt_of_floor_lt hn
      rw [hT₁ T hTT₁ k n hk (by rw [← hY]; exact h1) 0, mul_zero]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn2).trans (Nat.floor_le hY0.le)
    have hln : Real.log n ≤ Real.log Y := Real.log_le_log hn0 hnY
    have hlk : Real.log k ≤ Real.log Y := Real.log_le_log hk0 hkY
    have hln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hlk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    have habs : |Real.log ((n : ℝ) / k)| ≤ Real.log Y := by
      rw [Real.log_div hn0.ne' hk0.ne', abs_le]
      constructor <;> linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : Λ n ≤ Real.log Y := ArithmeticFunction.vonMangoldt_le_log.trans hln
    have h2 : ‖Iterm1 w T k n 0‖ ≤ max C₁ 0 / (k * T) * (Real.log Y + 1) := by
      refine (hC₁ T hTT₂ k n hk hn1).trans ?_
      have h3 : C₁ / (k * T) ≤ max C₁ 0 / (k * T) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      have h4 : 0 ≤ max C₁ 0 / (k * T) := div_nonneg (le_max_right _ _) (by positivity)
      exact mul_le_mul h3 (by linarith) (by positivity) h4
    exact mul_le_mul h1 h2 (norm_nonneg _) hLY0
  have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hXT : Xtr T / T = T ^ (1 / 2 : ℝ) := by
    rw [Xtr_eq hT0]
    field_simp
  calc ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm1 w T k n 0‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1)) :=
        Finset.sum_le_sum hterm
    _ = (⌊Y⌋₊ : ℝ) * (Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ Y * (Real.log Y * (max C₁ 0 / (k * T) * (Real.log Y + 1))) := by
        refine mul_le_mul_of_nonneg_right (Nat.floor_le hY0.le) ?_
        have : 0 ≤ max C₁ 0 / (k * T) := div_nonneg hC0 (by positivity)
        positivity
    _ = 4 * max C₁ 0 * (Xtr T / T) * (Real.log Y * (Real.log Y + 1)) := by
        rw [hY]
        field_simp
    _ ≤ 4 * max C₁ 0 * T ^ (1 / 2 : ℝ)
          * (((θ + 4) * Real.log T) * ((θ + 6) * Real.log T)) := by
        rw [hXT]
        have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0.le _
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul hLY (by linarith) (by linarith) ?_
        exact hLY0.trans hLY
    _ = 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by ring
theorem norm_tsum_sub_le {w : Weight} {T T₁ T₂ C₁ M : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → ∀ k n : ℕ, 1 ≤ k →
      4 * (k : ℝ) * Xtr T < n → ∀ j : ℤ, Iterm1 w T k n j = 0)
    (hC₁ : ∀ T : ℝ, T₂ ≤ T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ j : ℤ, j ≠ 0 →
      ‖Iterm1 w T k n j - Lterm1 w T k n j‖
        ≤ C₁ / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ)
          * (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
    (hT : 1 ≤ T) (hTT₁ : T₁ ≤ T) (hTT₂ : T₂ ≤ T) {k : ℕ} (hk : 1 ≤ k)
    (hM : Summable (fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))))
    (hM' : ∑' n : ℕ, Λ n * (|Real.log ((n : ℝ) / k)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))
        ≤ M) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j‖
      ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * M := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT0 : (0 : ℝ) < k * T := by positivity
  have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hTh : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hc0 : 0 ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun n : ℕ =>
      (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun n : ℕ =>
      (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun n : ℕ => Λ n * (|Real.log ((n : ℝ) / k)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) :=
    ⟨_, rfl⟩
  have hmn : ∀ n : ℕ, 0 ≤ m n := by
    intro n
    rw [hm]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (tsum_major_j_nonneg (Nat.cast_nonneg n) hkT0.le)
  have hterm : ∀ n : ℕ, ‖a n - b n‖ ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : a 0 - b 0 = 0 := by
        rw [ha, hb]
        simp
      rw [h0, norm_zero]
      exact mul_nonneg hc0 (hmn 0)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hI := summable_ite_ne_zero (summable_Iterm1 w hT hk hn)
      have hL := (tsum_Lterm1 w hT0 hk hn).1
      have hJ := summable_major_j (a := (n : ℝ)) (b := (k : ℝ) * T) hn0 hkT0
      have hsub : a n - b n = (Λ n : ℂ) * ∑' j : ℤ,
          ((if j = 0 then 0 else Iterm1 w T k n j) - (if j = 0 then 0 else Lterm1 w T k n j)) := by
        rw [ha, hb, hI.tsum_sub hL]
        ring
      have hj : ∀ j : ℤ, ‖(if j = 0 then 0 else Iterm1 w T k n j)
            - (if j = 0 then 0 else Lterm1 w T k n j)‖
          ≤ (max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))
            * (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ)) := by
        intro j
        by_cases hj0 : j = 0
        · rw [if_pos hj0, if_pos hj0, if_pos hj0, sub_zero, norm_zero, mul_zero]
        · rw [if_neg hj0, if_neg hj0, if_neg hj0]
          refine (hC₁ T hTT₂ k n hk hn j hj0).trans ?_
          have h1 : C₁ / k ≤ max C₁ 0 / k :=
            div_le_div_of_nonneg_right (le_max_left _ _) hk0.le
          have h2 : 0 ≤ (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ) := by positivity
          gcongr
      have hbd := tsum_of_norm_bounded (hJ.mul_left
        (max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))).hasSum hj
      rw [tsum_mul_left] at hbd
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc Λ n * ‖∑' j : ℤ, ((if j = 0 then 0 else Iterm1 w T k n j)
              - (if j = 0 then 0 else Lterm1 w T k n j))‖
          ≤ Λ n * ((max C₁ 0 / k * (|Real.log ((n : ℝ) / k)| + 1) * T ^ (-(1 / 2) : ℝ))
              * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
                  else (1 + |(j : ℝ)| * n / (k * T)) ^ (-(3 / 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd ArithmeticFunction.vonMangoldt_nonneg
        _ = max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n := by
            rw [hm]
            ring
  have hm' : Summable m := by rw [hm]; exact hM
  have hmc := hm'.mul_left (max C₁ 0 / k * T ^ (-(1 / 2) : ℝ))
  have hab : Summable (fun n : ℕ => a n - b n) := Summable.of_norm_bounded hmc hterm
  have hsa : Summable a := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
      (fun n hn => ?_)
    rw [Finset.mem_range, not_lt] at hn
    have h1 : 4 * (k : ℝ) * Xtr T < (n : ℝ) := Nat.lt_of_floor_lt (by omega)
    have h2 : ∀ j : ℤ, (if j = 0 then (0 : ℂ) else Iterm1 w T k n j) = 0 := by
      intro j
      rw [hT₁ T hTT₁ k n hk h1 j, ite_self]
    rw [ha]
    simp only
    rw [tsum_congr h2, tsum_zero, mul_zero]
  have hsb : Summable b := by
    have := hsa.sub hab
    refine this.congr fun n => ?_
    ring
  have hfin : ‖∑' n : ℕ, (a n - b n)‖ ≤ ∑' n : ℕ, max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * m n :=
    tsum_of_norm_bounded hmc.hasSum hterm
  rw [tsum_mul_left, hsa.tsum_sub hsb] at hfin
  have hM'' : ∑' n : ℕ, m n ≤ M := by rw [hm]; exact hM'
  have hgoal : (∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
      - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k n j)
      = ∑' n : ℕ, a n - ∑' n : ℕ, b n := by rw [ha, hb]
  rw [hgoal]
  exact hfin.trans (mul_le_mul_of_nonneg_left hM'' hc0)
end Lin1Aux
theorem norm_J01_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖J01 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨T₁, hT₁⟩ := Iterm1_eq_zero w
  obtain ⟨C₁, T₂, hC₁⟩ := norm_Iterm1_zero_le w
  refine ⟨4 * max C₁ 0 * (θ + 4) * (θ + 6), max 2 (max T₁ T₂), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hB : 0 ≤ 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 := by
    have : 0 ≤ max C₁ 0 := le_max_right _ _
    have : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0.le _
    positivity
  unfold J01
  calc ‖∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖
      ≤ ∑ k ∈ Krange θ T, ‖(bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k|
          * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (Lin1Aux.norm_tsum_Iterm1_zero_le hT₁ hC₁ hT2 hTT₁ hTT₂ (one_le_of_mem_Krange hk)
            (le_of_mem_Krange hT0.le hk)) (abs_nonneg _)
    _ = (∑ k ∈ Krange θ T, |bcoef θ T k|)
          * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ T ^ θ * (4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 : ℝ) * Real.log T ^ 2) :=
        mul_le_mul_of_nonneg_right (sum_abs_bcoef_le hθ hT1) hB
    _ = 4 * max C₁ 0 * (θ + 4) * (θ + 6) * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
        rw [Real.rpow_add hT0]
        ring
theorem norm_Jne1_sub_Lsum1_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ C * T ^ (7 / 8 + θ / 4) * Real.log T := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - θ) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨T₁, hT₁⟩ := Iterm1_eq_zero w
  obtain ⟨C₁, T₂, hC₁⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨C₂, hC₂⟩ := major1_le hε0 hε1
  refine ⟨max C₁ 0 * max C₂ 0, max 2 (max T₁ T₂), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hC10 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC20 : 0 ≤ max C₂ 0 := le_max_right _ _
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = max C₁ 0 * max C₂ 0 * T ^ (θ * ε + (1 / 2 + ε)) * Real.log T := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 ≤ T ^ (θ * ε + (1 / 2 + ε)) := Real.rpow_nonneg hT0.le _
    positivity
  have hk : ∀ k ∈ Krange θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j‖ ≤ D := by
    intro k hk
    have hk1 := one_le_of_mem_Krange hk
    have hkθ := le_of_mem_Krange hT0.le hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hkT : (k : ℝ) ≤ T := hkθ.trans (by
      calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
        _ = T := Real.rpow_one T)
    obtain ⟨hM, hM'⟩ := hC₂ T hT2 k hk1 hkT
    refine (Lin1Aux.norm_tsum_sub_le hT₁ hC₁ hT1.le hTT₁ hTT₂ hk1 hM hM').trans ?_
    have hkε : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hk0 _
    have hTε : 0 < T ^ ε := Real.rpow_pos_of_pos hT0 _
    have hTh : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
    have h2 : C₂ * ((k : ℝ) * T) ^ (1 + ε) * Real.log T
        ≤ max C₂ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T := by
      have : 0 ≤ ((k : ℝ) * T) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
      have := le_max_left C₂ 0
      gcongr
    have h3 : ((k : ℝ) * T) ^ (1 + ε) = k * (k : ℝ) ^ ε * (T * T ^ ε) := by
      rw [Real.mul_rpow hk0.le hT0.le, Real.rpow_add hk0, Real.rpow_add hT0, Real.rpow_one,
        Real.rpow_one]
    have h4 : (k : ℝ) ^ ε ≤ T ^ (θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hk0.le hkθ hε0.le
    have h5 : T ^ (-(1 / 2) : ℝ) * (T * T ^ ε) = T ^ (1 / 2 + ε) := by
      have : T ^ (1 / 2 + ε) = T ^ (-(1 / 2) : ℝ) * T ^ (1 : ℝ) * T ^ ε := by
        rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
        congr 1
        ring
      rw [this, Real.rpow_one]
      ring
    calc max C₁ 0 / k * T ^ (-(1 / 2) : ℝ) * (C₂ * ((k : ℝ) * T) ^ (1 + ε) * Real.log T)
        ≤ max C₁ 0 / k * T ^ (-(1 / 2) : ℝ)
            * (max C₂ 0 * ((k : ℝ) * T) ^ (1 + ε) * Real.log T) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = max C₁ 0 * max C₂ 0 * (k : ℝ) ^ ε * (T ^ (-(1 / 2) : ℝ) * (T * T ^ ε))
            * Real.log T := by
          rw [h3]
          field_simp
      _ ≤ max C₁ 0 * max C₂ 0 * T ^ (θ * ε) * (T ^ (-(1 / 2) : ℝ) * (T * T ^ ε))
            * Real.log T := by
          gcongr
      _ = D := by
          rw [hD, h5, Real.rpow_add hT0 (θ * ε) (1 / 2 + ε)]
          ring
  have hsum : ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| * D := by
    unfold Jne1 Lsum1
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk' => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk k hk') (abs_nonneg _)
  have hexp : θ + (θ * ε + (1 / 2 + ε)) ≤ 7 / 8 + θ / 4 := by
    rw [hε]
    nlinarith [sq_nonneg (θ - 1 / 2)]
  calc ‖Jne1 w θ T - Lsum1 w θ T‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| * D := hsum
    _ = (∑ k ∈ Krange θ T, |bcoef θ T k|) * D := by rw [Finset.sum_mul]
    _ ≤ T ^ θ * D := mul_le_mul_of_nonneg_right (sum_abs_bcoef_le hθ hT1) hD0
    _ = max C₁ 0 * max C₂ 0 * T ^ (θ + (θ * ε + (1 / 2 + ε))) * Real.log T := by
        rw [hD, Real.rpow_add hT0 θ]
        ring
    _ ≤ max C₁ 0 * max C₂ 0 * T ^ (7 / 8 + θ / 4) * Real.log T := by
        have := Real.rpow_le_rpow_of_exponent_le hT1.le hexp
        gcongr
end BHB.Red
end
end Src_BHB_Red_Lin1
section Src_BHB_Red_S2DecompAux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red.S2DAux
theorem sum4_swap {α : Type*} [AddCommMonoid α] (A B : Finset ℕ) (G : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G c d a b := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d
      = ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ B, ∑ d ∈ B, G a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ B, G a b c d := Finset.sum_comm
    _ = ∑ c ∈ A, ∑ a ∈ A, ∑ d ∈ B, ∑ b ∈ B, G a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ A, ∑ d ∈ B, ∑ a ∈ A, ∑ b ∈ B, G a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
theorem sum4_congr {α : Type*} [AddCommMonoid α] {A B : Finset ℕ} {F G : ℕ → ℕ → ℕ → ℕ → α}
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, F a b c d = G a b c d) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, F a b c d
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => h a ha b hb c hc d hd
theorem sum2_mul_sum2 {α : Type*} [NonUnitalNonAssocSemiring α] (A B : Finset ℕ)
    (f g : ℕ → ℕ → α) :
    (∑ a ∈ A, ∑ b ∈ B, f a b) * (∑ c ∈ A, ∑ d ∈ B, g c d)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, f a b * g c d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
theorem sum4_lin {α : Type*} [NonUnitalNonAssocSemiring α] (A B : Finset ℕ) (x y : α)
    (F G : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, (x * F a b c d + y * G a b c d)
      = x * ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, F a b c d
        + y * ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A, ∑ d ∈ B, G a b c d := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
theorem one_le_of_mem_Mrange {X : ℝ} {m : ℕ} (hm : m ∈ Mrange X) : 1 ≤ m :=
  (Finset.mem_Icc.mp hm).1
theorem one_le_mul_of_mem {θ T X : ℝ} {k m : ℕ} (hk : k ∈ Krange θ T) (hm : m ∈ Mrange X) :
    1 ≤ m * k :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (Nat.one_le_iff_ne_zero.mp (one_le_of_mem_Mrange hm))
    (Nat.one_le_iff_ne_zero.mp (one_le_of_mem_Krange hk)))
theorem cast_mul_pos_of_mem {θ T X : ℝ} {k m : ℕ} (hk : k ∈ Krange θ T) (hm : m ∈ Mrange X) :
    (0 : ℝ) < (m : ℝ) * k := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast one_le_of_mem_Mrange hm
  have h2 : (0 : ℝ) < k := by exact_mod_cast one_le_of_mem_Krange hk
  positivity
theorem Ztr_eq_sum (θ T : ℝ) (s : ℂ) :
    Ztr θ T s = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (cco θ T k m : ℂ) * ((m * k : ℕ) : ℂ) ^ (-s) := by
  unfold Ztr Dtr Bmol
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  unfold cco
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring
theorem Ztr_zero (θ T : ℝ) :
    Ztr θ T 0 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), (cco θ T k m : ℂ) := by
  rw [Ztr_eq_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [neg_zero, Complex.cpow_zero, mul_one]
theorem Ztr_one (θ T : ℝ) :
    Ztr θ T 1 = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (cco θ T k m : ℂ) / ((m : ℂ) * (k : ℂ)) := by
  rw [Ztr_eq_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.cpow_neg_one, Nat.cast_mul, div_eq_mul_inv]
theorem normSq_Ztr_eq (θ T : ℝ) (s : ℂ) :
    ((‖Ztr θ T s‖ ^ 2 : ℝ) : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
          (((m₁ * k₁ : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-s))) := by
  have h : ((‖Ztr θ T s‖ ^ 2 : ℝ) : ℂ) = Ztr θ T s * (starRingEnd ℂ) (Ztr θ T s) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [h, Ztr_eq_sum]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [sum2_mul_sum2]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring
theorem cpow_mul_conj_line {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (r : ℝ) :
    (N₁ : ℂ) ^ (-(1 / 2 + (r : ℂ) * I)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(1 / 2 + (r : ℂ) * I)))
      = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
        * cexp (-(I * (r : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ))) := by
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have hN2 : (0 : ℝ) < N₂ := by exact_mod_cast h2
  have hc1 : (N₁ : ℂ) ≠ 0 := by exact_mod_cast hN1.ne'
  have hc2 : (N₂ : ℂ) ≠ 0 := by exact_mod_cast hN2.ne'
  have hs : (Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ = Real.exp (-((Real.log N₁ + Real.log N₂) / 2)) := by
    rw [← Real.log_mul hN1.ne' hN2.ne', Real.exp_neg, Real.exp_half,
      Real.exp_log (by positivity)]
  rw [Complex.cpow_def_of_ne_zero hc1, Complex.cpow_def_of_ne_zero hc2, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.natCast_log, ← Complex.natCast_log, hs, Complex.ofReal_exp,
    ← Complex.exp_add, Real.log_div hN1.ne' hN2.ne']
  congr 1
  simp only [map_mul, map_neg, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring
theorem S2D_eq_sum (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (S2D w.h θ T : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T),
      ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := by
  unfold S2D
  rw [Complex.ofReal_tsum]
  have hq : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
          ((Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)))
        (((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    obtain ⟨hs, he⟩ := zsum_cpow_mul_conj hRH w hT (one_le_mul_of_mem hk₁ hm₁)
      (one_le_mul_of_mem hk₂ hm₂)
    have he' : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℂ) * (((m₁ * k₁ : ℕ) : ℂ) ^ (-(ρ : ℂ))
            * (starRingEnd ℂ) (((m₂ * k₂ : ℕ) : ℂ) ^ (-(ρ : ℂ))))
            * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) := he
    have h3 := hs.hasSum.mul_left ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ)
    rw [he'] at h3
    have e : ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ)
          * ((((Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) * ((m₂ * k₂ : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)
            * Kx w.h T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))) := by
      rw [div_eq_mul_inv, Complex.ofReal_mul, mul_assoc, Nat.cast_mul, Nat.cast_mul]
    rw [e]
    exact h3
  have hsum := hasSum_sum (fun k₁ hk₁ => hasSum_sum (fun m₁ hm₁ => hasSum_sum (fun k₂ hk₂ =>
    hasSum_sum (fun m₂ hm₂ => hq k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂))))
  rw [← hsum.tsum_eq]
  refine tsum_congr fun ρ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, normSq_Ztr_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  push_cast
  ring
theorem sqrt_div_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ * Real.sqrt (a / b) = b⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have e : b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb.le).symm
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  nth_rewrite 3 [e]
  field_simp
theorem inv_sqrt_mul_div_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a * b))⁻¹ / Real.sqrt (a / b) = a⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have e : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  nth_rewrite 3 [e]
  field_simp
theorem pole_sum (w : Weight) (θ T : ℝ) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
      = P2 w θ T := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * (Hc w (I / (2 * T))
              * (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)
            + Hc w (-I / (2 * T))
              / (Real.sqrt (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ))
        = Hc w (I / (2 * T))
            * ((cco θ T k₁ m₁ : ℂ) * ((cco θ T k₂ m₂ : ℂ) / ((m₂ : ℂ) * (k₂ : ℂ))))
          + Hc w (-I / (2 * T))
            * ((cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ)))) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    have e1 := sqrt_div_div_sqrt_mul ha hb
    have e2 := inv_sqrt_mul_div_sqrt_div ha hb
    have e1c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₂ : ℂ) * (k₂ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, e1]
      push_cast
      rfl
    have e2c : (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
        / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ) = ((m₁ : ℂ) * (k₁ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_div, e2]
      push_cast
      rfl
    rw [Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul]
    calc (↑(cco θ T k₁ m₁) * ↑(cco θ T k₂ m₂)
            * (((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ))
          * (Hc w (I / (2 * T)) * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)
            + Hc w (-I / (2 * T)) / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))
        = Hc w (I / (2 * T)) * ((cco θ T k₁ m₁ : ℂ) * ((cco θ T k₂ m₂ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              * (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ))))
          + Hc w (-I / (2 * T)) * ((cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ)
            * ((((Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)))⁻¹ : ℝ) : ℂ)
              / (Real.sqrt (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)))) := by ring
      _ = _ := by
          rw [e1c, e2c]
          ring
  rw [sum4_congr hterm, sum4_lin,
    sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (cco θ T k₂ m₂ : ℂ) * ((cco θ T k₁ m₁ : ℂ) / ((m₁ : ℂ) * (k₁ : ℂ))))]
  unfold P2
  rw [Ztr_zero, Ztr_one, mul_assoc, sum2_mul_sum2]
  ring
theorem M2tr_integrand_eq (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((w.h (r / T) : ℂ)
            * cexp (-(I * (r : ℂ) * (Real.log (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ)) : ℂ)))
            * (Zeta23.EF.gammaBracket r : ℂ)) := by
  rw [Complex.ofReal_mul, normSq_Ztr_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [cpow_mul_conj_line (one_le_mul_of_mem hk₁ hm₁) (one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring
theorem Gam_sum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Gam w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = (M2tr w.h θ T : ℂ) := by
  unfold M2tr
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [M2tr_integrand_eq]
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((w.h (r / T) : ℂ)
      * cexp (-(I * (r : ℂ) * (Real.log x : ℂ))) * (Zeta23.EF.gammaBracket r : ℂ))) :=
    fun c x => (integrable_Gam w hT x).const_mul c
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_finsetSum _ fun m₂ _ => hint _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [integral_const_mul]
  unfold Gam
  push_cast
  ring
theorem k_packet_eq_zero (w : Weight) {T : ℝ} (hT : 0 < T) (c : ℝ) {n : ℕ}
    (hn : Real.exp (w.kappa / T + |c|) < n) :
    w.k (T * (Real.log n + c)) = 0 ∧ w.k (T * (-Real.log n + c)) = 0 := by
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans hn
  have hlog : w.kappa / T + |c| < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hn
  have hκ : w.kappa < T * (Real.log n - |c|) := by
    have h1 : w.kappa / T < Real.log n - |c| := by linarith
    rw [div_lt_iff₀ hT] at h1
    linarith
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  constructor
  · by_contra hne
    have h1 := w.k_supp _ hne
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : Real.log n - |c| ≤ |Real.log n + c| := by
      calc Real.log n - |c| ≤ Real.log n + c := by linarith
        _ ≤ |Real.log n + c| := le_abs_self _
    have h3 : T * (Real.log n - |c|) ≤ T * |Real.log n + c| :=
      mul_le_mul_of_nonneg_left h2 hT.le
    linarith
  · by_contra hne
    have h1 := w.k_supp _ hne
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : Real.log n - |c| ≤ |-Real.log n + c| := by
      calc Real.log n - |c| ≤ -(-Real.log n + c) := by linarith
        _ ≤ |-Real.log n + c| := neg_le_abs _
    have h3 : T * (Real.log n - |c|) ≤ T * |-Real.log n + c| :=
      mul_le_mul_of_nonneg_left h2 hT.le
    linarith
theorem summable_packet_plus (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ => a n * Fpk w T x (Real.log n)) := by
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌊Real.exp (w.kappa / T + |Real.log x|)⌋₊ + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hn
  have h1 : Real.exp (w.kappa / T + |Real.log x|) < n := (Nat.floor_lt (Real.exp_pos _).le).mp hn
  unfold Fpk
  rw [(k_packet_eq_zero w hT (Real.log x) h1).1, mul_zero, mul_zero]
theorem summable_packet_minus (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ => a n * Fpk w T x (-Real.log n)) := by
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌊Real.exp (w.kappa / T + |Real.log x|)⌋₊ + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hn
  have h1 : Real.exp (w.kappa / T + |Real.log x|) < n := (Nat.floor_lt (Real.exp_pos _).le).mp hn
  unfold Fpk
  rw [(k_packet_eq_zero w hT (Real.log x) h1).2, mul_zero, mul_zero]
theorem Pside_split (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Pside w T x = (∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T x (Real.log n))
      + ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T x (-Real.log n) := by
  unfold Pside
  rw [← (summable_packet_plus w hT x _).tsum_add (summable_packet_minus w hT x _)]
  refine tsum_congr fun n => ?_
  rw [mul_add]
theorem packet_plus_term (w : Weight) (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (((Real.sqrt (a * b))⁻¹ : ℝ) : ℂ)
        * (((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T (a / b) (Real.log n))
      = ((Λ n / Real.sqrt (a * b * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * a / b))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : Real.log ((n : ℝ) * a / b) = Real.log n + Real.log (a / b) := by
      rw [mul_div_assoc, Real.log_mul hn'.ne' (div_pos ha hb).ne']
    have e2 : Λ n / Real.sqrt (a * b * n) = (Real.sqrt (a * b))⁻¹ * (Λ n / Real.sqrt n) := by
      rw [Real.sqrt_mul (mul_pos ha hb).le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    unfold Fpk
    rw [e1, e2, Complex.ofReal_mul, mul_assoc]
theorem packet_minus_term (w : Weight) (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (((Real.sqrt (a * b))⁻¹ : ℝ) : ℂ)
        * (((Λ n / Real.sqrt n : ℝ) : ℂ) * Fpk w T (a / b) (-Real.log n))
      = ((Λ n / Real.sqrt (b * a * n) : ℝ) : ℂ)
        * ((T : ℂ) * (starRingEnd ℂ) (w.k (T * Real.log ((n : ℝ) * b / a)))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : T * (-Real.log n + Real.log (a / b)) = -(T * Real.log ((n : ℝ) * b / a)) := by
      rw [mul_div_assoc, Real.log_mul hn'.ne' (div_pos hb ha).ne', Real.log_div ha.ne' hb.ne',
        Real.log_div hb.ne' ha.ne']
      ring
    have e2 : Λ n / Real.sqrt (b * a * n) = (Real.sqrt (a * b))⁻¹ * (Λ n / Real.sqrt n) := by
      rw [mul_comm b a, Real.sqrt_mul (mul_pos ha hb).le, div_eq_mul_inv, mul_inv,
        div_eq_mul_inv]
      ring
    unfold Fpk
    rw [e1, k_neg, e2, Complex.ofReal_mul, mul_assoc]
def S2term (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) : ℂ :=
  ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
    ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))
theorem S2main_eq_sum_S2term (w : Weight) (θ T : ℝ) :
    S2main w θ T = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T,
      ∑ m₂ ∈ Mrange (Xtr T), S2term w θ T k₁ m₁ k₂ m₂ := rfl
theorem conj_S2term (w : Weight) (θ T : ℝ) (k₁ m₁ k₂ m₂ : ℕ) :
    (starRingEnd ℂ) (S2term w θ T k₁ m₁ k₂ m₂)
      = ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
        ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
          * ((T : ℂ) * (starRingEnd ℂ) (w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))) := by
  unfold S2term
  rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
theorem Pside_sum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
      = S2main w θ T + (starRingEnd ℂ) (S2main w θ T) := by
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ m₁ ∈ Mrange (Xtr T), ∀ k₂ ∈ Krange θ T,
      ∀ m₂ ∈ Mrange (Xtr T),
      ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * Pside w T (((m₁ * k₁ : ℕ) : ℝ) / ((m₂ * k₂ : ℕ) : ℝ))
        = S2term w θ T k₁ m₁ k₂ m₂ + (starRingEnd ℂ) (S2term w θ T k₂ m₂ k₁ m₁) := by
    intro k₁ hk₁ m₁ hm₁ k₂ hk₂ m₂ hm₂
    have ha := cast_mul_pos_of_mem hk₁ hm₁
    have hb := cast_mul_pos_of_mem hk₂ hm₂
    rw [Nat.cast_mul, Nat.cast_mul, Pside_split w hT, conj_S2term, div_eq_mul_inv,
      Complex.ofReal_mul, mul_assoc, mul_add, mul_add]
    congr 1
    · unfold S2term
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_plus_term w T ha hb n]
      have e3 : (m₁ : ℝ) * k₁ * m₂ * k₂ * n = (m₁ : ℝ) * k₁ * ((m₂ : ℝ) * k₂) * n := by ring
      have e4 : (n : ℝ) * m₁ * k₁ / (m₂ * k₂) = (n : ℝ) * ((m₁ : ℝ) * k₁) / (m₂ * k₂) := by ring
      rw [e3, e4]
    · rw [mul_comm (cco θ T k₂ m₂) (cco θ T k₁ m₁)]
      congr 1
      rw [← tsum_mul_left (α := ℂ)]
      refine tsum_congr fun n => ?_
      rw [packet_minus_term w T ha hb n]
      have e3 : (m₂ : ℝ) * k₂ * m₁ * k₁ * n = (m₂ : ℝ) * k₂ * ((m₁ : ℝ) * k₁) * n := by ring
      have e4 : (n : ℝ) * m₂ * k₂ / (m₁ * k₁) = (n : ℝ) * ((m₂ : ℝ) * k₂) / (m₁ * k₁) := by ring
      rw [e3, e4]
  rw [sum4_congr hterm]
  simp only [Finset.sum_add_distrib]
  rw [sum4_swap (Krange θ T) (Mrange (Xtr T))
    (fun k₁ m₁ k₂ m₂ => (starRingEnd ℂ) (S2term w θ T k₂ m₂ k₁ m₁)), S2main_eq_sum_S2term]
  simp only [map_sum]
end BHB.Red.S2DAux
end
end Src_BHB_Red_S2DecompAux1
section Src_BHB_Red_S2DecompAux2
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red.S2DAux
theorem line_re (t : ℝ) : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
theorem norm_natCast_cpow_line_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(m : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hm), Complex.neg_re, hs]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
theorem norm_Dtr_le_sum (X : ℝ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Dtr X s‖ ≤ ∑ m ∈ Mrange X, dco X m := by
  unfold Dtr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg X m)]
  exact mul_le_of_le_one_right (dco_nonneg X m)
    (norm_natCast_cpow_line_le (one_le_of_mem_Mrange hm) hs)
theorem norm_Bmol_le_sum (θ T : ℝ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Bmol θ T s‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| := by
  unfold Bmol
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (norm_natCast_cpow_line_le (one_le_of_mem_Krange hk) hs)
theorem norm_Ztr_le_const (θ T : ℝ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Ztr θ T s‖
      ≤ (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k| := by
  unfold Ztr
  rw [norm_mul]
  exact mul_le_mul (norm_Dtr_le_sum _ hs) (norm_Bmol_le_sum θ T hs) (norm_nonneg _)
    (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
theorem continuous_natCast_cpow_line (m : ℕ) :
    Continuous (fun r : ℝ => (m : ℂ) ^ (-(1 / 2 + (r : ℂ) * I))) := by
  refine Continuous.const_cpow (by fun_prop) (Or.inr fun r h => ?_)
  have h2 := congrArg Complex.re h
  simp at h2
theorem continuous_Dtr_line (X : ℝ) :
    Continuous (fun r : ℝ => Dtr X (1 / 2 + (r : ℂ) * I)) := by
  unfold Dtr
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_natCast_cpow_line m)
theorem continuous_Bmol_line (θ T : ℝ) :
    Continuous (fun r : ℝ => Bmol θ T (1 / 2 + (r : ℂ) * I)) := by
  unfold Bmol
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_natCast_cpow_line k)
theorem continuous_Ztr_line' (θ T : ℝ) :
    Continuous (fun r : ℝ => Ztr θ T (1 / 2 + (r : ℂ) * I)) := by
  unfold Ztr
  exact (continuous_Dtr_line _).mul (continuous_Bmol_line θ T)
theorem abs_normSq_sub_le' (X : ℝ) (s B : ℂ) :
    |‖deriv riemannZeta s * B‖ ^ 2 - ‖Dtr X s * B‖ ^ 2|
      ≤ 2 * ‖deriv riemannZeta s * B‖ * ‖(ptr X s + Etr X s) * B‖
        + ‖(ptr X s + Etr X s) * B‖ ^ 2 := by
  have hF : deriv riemannZeta s * B = (ptr X s + Etr X s) * B - Dtr X s * B := by
    rw [deriv_zeta_eq X s]
    ring
  have hZ : Dtr X s * B = (ptr X s + Etr X s) * B - deriv riemannZeta s * B := by
    rw [hF]
    ring
  have h1 : ‖Dtr X s * B‖ ≤ ‖(ptr X s + Etr X s) * B‖ + ‖deriv riemannZeta s * B‖ := by
    conv_lhs => rw [hZ]
    exact norm_sub_le _ _
  have h2 : ‖deriv riemannZeta s * B‖ ≤ ‖(ptr X s + Etr X s) * B‖ + ‖Dtr X s * B‖ := by
    conv_lhs => rw [hF]
    exact norm_sub_le _ _
  have ha := norm_nonneg (deriv riemannZeta s * B)
  have hb := norm_nonneg ((ptr X s + Etr X s) * B)
  have hc := norm_nonneg (Dtr X s * B)
  generalize ‖deriv riemannZeta s * B‖ = a at *
  generalize ‖(ptr X s + Etr X s) * B‖ = b at *
  generalize ‖Dtr X s * B‖ = c at *
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]
  · rcases le_total a b with hab | hab
    · nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc, sq_nonneg c]
    · have h3 : 0 ≤ a - b := by linarith
      have h4 : a - b ≤ c := by linarith
      nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc, mul_le_mul h4 h4 h3 hc]
theorem log_le_four_rpow {T : ℝ} (hT : 0 < T) : Real.log T ≤ 4 * T ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT (1 / 4))
  rw [Real.log_rpow hT] at h
  linarith
theorem sqrt_Xtr_mul_log_le {T : ℝ} (hT : 1 ≤ T) :
    Real.sqrt (Xtr T) * Real.log (Xtr T) ≤ 6 * T := by
  have hT0 : 0 < T := by linarith
  rw [sqrt_Xtr hT0, log_Xtr hT0]
  have h1 := log_le_four_rpow hT0
  have h2 : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  have h3 : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0.le _
  calc T ^ (3 / 4 : ℝ) * (3 / 2 * Real.log T)
      ≤ T ^ (3 / 4 : ℝ) * (3 / 2 * (4 * T ^ (1 / 4 : ℝ))) := by gcongr
    _ = 6 * (T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by ring
    _ = 6 * T := by rw [h2]
theorem ptr_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
    (1 + |t|) * ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ C * (T ^ 2 / (1 + |t|) ^ 4) ∧
    ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ^ 2 ≤ C * (T ^ 2 / (1 + |t|) ^ 4) := by
  obtain ⟨C, hC⟩ := norm_ptr_le 6
  refine ⟨6 * |C| + 36 * C ^ 2, by positivity, fun T hT t => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hu0 : 0 < 1 + |t| := by linarith
  have h := hC (Xtr T) hX t
  have hQ := sqrt_Xtr_mul_log_le hT1
  have hQ0 : 0 ≤ Real.sqrt (Xtr T) * Real.log (Xtr T) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  set ι : ℝ := (1 + |t|)⁻¹ with hι
  have hι0 : 0 < ι := inv_pos.mpr hu0
  have hι1 : ι ≤ 1 := inv_le_one_of_one_le₀ hu
  have huι : (1 + |t|) * ι = 1 := mul_inv_cancel₀ hu0.ne'
  have hP : ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ 6 * |C| * T * ι ^ 6 := by
    calc ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
        ≤ C * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |t|) ^ 6 := h
      _ = C * (Real.sqrt (Xtr T) * Real.log (Xtr T)) * ι ^ 6 := by
          rw [hι, inv_pow, div_eq_mul_inv]
          ring
      _ ≤ |C| * (6 * T) * ι ^ 6 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) hQ0).trans
            (mul_le_mul_of_nonneg_left hQ (abs_nonneg C))
      _ = 6 * |C| * T * ι ^ 6 := by ring
  have hP0 := norm_nonneg (ptr (Xtr T) (1 / 2 + (t : ℂ) * I))
  have hTT : T ≤ T ^ 2 := by nlinarith
  have e4 : T ^ 2 / (1 + |t|) ^ 4 = T ^ 2 * ι ^ 4 := by
    rw [hι, inv_pow, div_eq_mul_inv]
  have hι5 : ι ^ 5 ≤ ι ^ 4 := pow_le_pow_of_le_one hι0.le hι1 (by norm_num)
  have hι12 : ι ^ 12 ≤ ι ^ 4 := pow_le_pow_of_le_one hι0.le hι1 (by norm_num)
  have hι4 : 0 ≤ ι ^ 4 := by positivity
  rw [e4]
  constructor
  · calc (1 + |t|) * ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
        ≤ (1 + |t|) * (6 * |C| * T * ι ^ 6) := mul_le_mul_of_nonneg_left hP hu0.le
      _ = 6 * |C| * T * ι ^ 5 * ((1 + |t|) * ι) := by ring
      _ = 6 * |C| * (T * ι ^ 5) := by rw [huι]; ring
      _ ≤ 6 * |C| * (T ^ 2 * ι ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hTT hι5 (by positivity) (by positivity)
      _ ≤ (6 * |C| + 36 * C ^ 2) * (T ^ 2 * ι ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg C]
  · calc ‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ^ 2
        ≤ (6 * |C| * T * ι ^ 6) ^ 2 := pow_le_pow_left₀ hP0 hP 2
      _ = 36 * C ^ 2 * (T ^ 2 * ι ^ 12) := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]
          ring
      _ ≤ 36 * C ^ 2 * (T ^ 2 * ι ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hι12 (by positivity)
      _ ≤ (6 * |C| + 36 * C ^ 2) * (T ^ 2 * ι ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [abs_nonneg C]
theorem Etr_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
    (1 + |t|) * ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
      ≤ C * ((1 + |t|) / T ^ 3 + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)) ∧
    ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ^ 2
      ≤ C * ((1 + |t|) / T ^ 3 + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)) := by
  obtain ⟨Cs, hCs⟩ := Etr_small 3
  obtain ⟨Cp, hCp⟩ := Etr_poly
  refine ⟨|Cs| + Cs ^ 2 + |Cp| + Cp ^ 2, by positivity, fun T hT t => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hu0 : 0 < 1 + |t| := by linarith
  have hE0 := norm_nonneg (Etr (Xtr T) (1 / 2 + (t : ℂ) * I))
  have hT3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1
  have hT3' : (0 : ℝ) < T ^ 3 := by positivity
  set C : ℝ := |Cs| + Cs ^ 2 + |Cp| + Cp ^ 2 with hCdef
  have hCs1 : |Cs| ≤ C := by rw [hCdef]; nlinarith [sq_nonneg Cs, sq_nonneg Cp, abs_nonneg Cp]
  have hCs2 : Cs ^ 2 ≤ C := by rw [hCdef]; nlinarith [abs_nonneg Cs, sq_nonneg Cp, abs_nonneg Cp]
  have hCp1 : |Cp| ≤ C := by rw [hCdef]; nlinarith [sq_nonneg Cs, sq_nonneg Cp, abs_nonneg Cs]
  have hCp2 : Cp ^ 2 ≤ C := by rw [hCdef]; nlinarith [abs_nonneg Cs, sq_nonneg Cs, abs_nonneg Cp]
  by_cases hcase : T ^ (5 / 4 : ℝ) < |t|
  · rw [if_pos hcase, mul_one]
    have hE : ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ |Cp| * (1 + |t|) ^ 2 :=
      (hCp T hT t).trans (mul_le_mul_of_nonneg_right (le_abs_self Cp) (by positivity))
    have hpos : 0 ≤ (1 + |t|) / T ^ 3 := by positivity
    have h34 : (1 + |t|) ^ 3 ≤ (1 + |t|) ^ 4 := pow_le_pow_right₀ hu (by norm_num)
    constructor
    · calc (1 + |t|) * ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
          ≤ (1 + |t|) * (|Cp| * (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left hE hu0.le
        _ = |Cp| * (1 + |t|) ^ 3 := by ring
        _ ≤ C * (1 + |t|) ^ 4 := mul_le_mul hCp1 h34 (by positivity) (by positivity)
        _ ≤ C * ((1 + |t|) / T ^ 3 + (1 + |t|) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    · calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ^ 2
          ≤ (|Cp| * (1 + |t|) ^ 2) ^ 2 := pow_le_pow_left₀ hE0 hE 2
        _ = Cp ^ 2 * (1 + |t|) ^ 4 := by
            rw [mul_pow, sq_abs]
            ring
        _ ≤ C * (1 + |t|) ^ 4 := mul_le_mul_of_nonneg_right hCp2 (by positivity)
        _ ≤ C * ((1 + |t|) / T ^ 3 + (1 + |t|) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
  · rw [if_neg hcase, mul_zero, add_zero]
    have hE : ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ |Cs| / T ^ 3 :=
      (hCs T hT t (not_lt.mp hcase)).trans
        (div_le_div_of_nonneg_right (le_abs_self Cs) hT3'.le)
    have hinv : 1 / T ^ 3 ≤ 1 := by
      rw [div_le_one hT3']
      exact hT3
    constructor
    · calc (1 + |t|) * ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
          ≤ (1 + |t|) * (|Cs| / T ^ 3) := mul_le_mul_of_nonneg_left hE hu0.le
        _ = |Cs| * ((1 + |t|) / T ^ 3) := by ring
        _ ≤ C * ((1 + |t|) / T ^ 3) := mul_le_mul_of_nonneg_right hCs1 (by positivity)
    · calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ^ 2
          ≤ (|Cs| / T ^ 3) ^ 2 := pow_le_pow_left₀ hE0 hE 2
        _ = Cs ^ 2 * (1 / T ^ 3) * (1 / T ^ 3) := by
            rw [div_pow, sq_abs]
            ring
        _ ≤ Cs ^ 2 * 1 * ((1 + |t|) / T ^ 3) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) _ (by positivity)
              (by positivity)
            exact div_le_div_of_nonneg_right hu hT3'.le
        _ ≤ C * ((1 + |t|) / T ^ 3) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hCs2 (by positivity)
def Dfn (T t : ℝ) : ℝ :=
  T ^ 2 / (1 + |t|) ^ 4 + (1 + |t|) / T ^ 3
    + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)
theorem ind_nonneg (T t : ℝ) : (0 : ℝ) ≤ (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0) := by
  split_ifs <;> norm_num
theorem ind_le_one (T t : ℝ) : (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0) ≤ (1 : ℝ) := by
  split_ifs <;> norm_num
theorem Dfn_nonneg {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ Dfn T t := by
  unfold Dfn
  have h1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have h2 := ind_nonneg T t
  positivity
theorem real_combine {F P E b u c CP CE D1 D2 : ℝ} (hP0 : 0 ≤ P) (hE0 : 0 ≤ E)
    (hc : 0 ≤ c) (hCP : 0 ≤ CP) (hCE : 0 ≤ CE) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hF : F ≤ c * u) (p1 : u * P ≤ CP * D1) (p2 : P ^ 2 ≤ CP * D1) (e1 : u * E ≤ CE * D2)
    (e2 : E ^ 2 ≤ CE * D2) :
    2 * (F * b) * ((P + E) * b) + ((P + E) * b) ^ 2
      ≤ b ^ 2 * ((2 * c + 2) * (CP + CE) * (D1 + D2)) := by
  have h1 : F * (P + E) ≤ c * (CP * D1 + CE * D2) := by
    calc F * (P + E) ≤ c * u * (P + E) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = c * (u * P + u * E) := by ring
      _ ≤ c * (CP * D1 + CE * D2) := mul_le_mul_of_nonneg_left (add_le_add p1 e1) hc
  have h2 : (P + E) ^ 2 ≤ 2 * (CP * D1 + CE * D2) := by nlinarith [sq_nonneg (P - E)]
  have h3 : CP * D1 + CE * D2 ≤ (CP + CE) * (D1 + D2) := by
    nlinarith [mul_nonneg hCP hD2, mul_nonneg hCE hD1]
  calc 2 * (F * b) * ((P + E) * b) + ((P + E) * b) ^ 2
      = b ^ 2 * (2 * (F * (P + E)) + (P + E) ^ 2) := by ring
    _ ≤ b ^ 2 * ((2 * c + 2) * (CP * D1 + CE * D2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
        linarith
    _ ≤ b ^ 2 * ((2 * c + 2) * ((CP + CE) * (D1 + D2))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = b ^ 2 * ((2 * c + 2) * (CP + CE) * (D1 + D2)) := by ring
theorem pointwise_diff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ T : ℝ), 2 ≤ T → ∀ (t : ℝ) (B : ℂ),
    ‖B‖ ≤ 2 * T ^ (θ / 2) →
    |‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) * B‖ ^ 2
        - ‖Dtr (Xtr T) (1 / 2 + (t : ℂ) * I) * B‖ ^ 2| ≤ C * T ^ θ * Dfn T t := by
  obtain ⟨C1, hC1⟩ := norm_deriv_zeta_le
  obtain ⟨CP, hCP0, hCP⟩ := ptr_bounds
  obtain ⟨CE, hCE0, hCE⟩ := Etr_bounds
  refine ⟨4 * ((2 * |C1| + 2) * (CP + CE)), by positivity, fun θ T hT t B hB => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hu0 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have h0 := abs_normSq_sub_le' (Xtr T) (1 / 2 + (t : ℂ) * I) B
  obtain ⟨p1, p2⟩ := hCP T hT t
  obtain ⟨e1, e2⟩ := hCE T hT t
  have hF : ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ |C1| * (1 + |t|) :=
    (hC1 t).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hu0.le)
  have hW : ‖(ptr (Xtr T) (1 / 2 + (t : ℂ) * I) + Etr (Xtr T) (1 / 2 + (t : ℂ) * I)) * B‖
      ≤ (‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ + ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖) * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  have hD1 : 0 ≤ T ^ 2 / (1 + |t|) ^ 4 := by positivity
  have hD2 : 0 ≤ (1 + |t|) / T ^ 3
      + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0) := by
    have := ind_nonneg T t
    positivity
  have hkey := real_combine (b := ‖B‖) (norm_nonneg _) (norm_nonneg _) (abs_nonneg C1) hCP0 hCE0
    hD1 hD2 hF p1 p2 e1 e2
  have hb2 : ‖B‖ ^ 2 ≤ 4 * T ^ θ := by
    have e' : (T ^ (θ / 2)) ^ 2 = T ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      congr 1
      push_cast
      ring
    have e : (2 * T ^ (θ / 2)) ^ 2 = 4 * T ^ θ := by
      rw [mul_pow, e']
      norm_num
    rw [← e]
    exact pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hDfn : Dfn T t = T ^ 2 / (1 + |t|) ^ 4 + ((1 + |t|) / T ^ 3
      + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)) := by
    unfold Dfn
    ring
  have hWn := norm_nonneg
    ((ptr (Xtr T) (1 / 2 + (t : ℂ) * I) + Etr (Xtr T) (1 / 2 + (t : ℂ) * I)) * B)
  have hFB : ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) * B‖
      = ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖ * ‖B‖ := norm_mul _ _
  have hFB0 : 0 ≤ ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖ * ‖B‖ := by positivity
  calc |‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) * B‖ ^ 2
          - ‖Dtr (Xtr T) (1 / 2 + (t : ℂ) * I) * B‖ ^ 2|
      ≤ 2 * ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) * B‖
          * ‖(ptr (Xtr T) (1 / 2 + (t : ℂ) * I) + Etr (Xtr T) (1 / 2 + (t : ℂ) * I)) * B‖
        + ‖(ptr (Xtr T) (1 / 2 + (t : ℂ) * I) + Etr (Xtr T) (1 / 2 + (t : ℂ) * I)) * B‖ ^ 2 := h0
    _ ≤ 2 * (‖deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖ * ‖B‖)
          * ((‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ + ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖) * ‖B‖)
        + ((‖ptr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ + ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖) * ‖B‖) ^ 2 := by
        rw [hFB]
        exact add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
          (pow_le_pow_left₀ hWn hW 2)
    _ ≤ ‖B‖ ^ 2 * ((2 * |C1| + 2) * (CP + CE) * (T ^ 2 / (1 + |t|) ^ 4 + ((1 + |t|) / T ^ 3
          + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)))) := hkey
    _ ≤ 4 * T ^ θ * ((2 * |C1| + 2) * (CP + CE) * (T ^ 2 / (1 + |t|) ^ 4 + ((1 + |t|) / T ^ 3
          + (1 + |t|) ^ 4 * (if T ^ (5 / 4 : ℝ) < |t| then 1 else 0)))) := by
        apply mul_le_mul_of_nonneg_right hb2
        positivity
    _ = 4 * ((2 * |C1| + 2) * (CP + CE)) * T ^ θ * Dfn T t := by
        rw [hDfn]
        ring
theorem zero_re (hRH : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (ρ : ℂ).re = 1 / 2 := by
  have h := congrArg Complex.re (zero_eq hRH ρ)
  simpa using h
theorem summable_S2D' (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)) := by
  obtain ⟨C, hC⟩ := zero_sum_poly w 0
  have h1 := (hC T hT).1
  set M : ℝ := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k| with hM
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (h1.mul_left (M ^ 2))
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w.h_nonneg _)
  · have hz := norm_Ztr_le_const θ T (zero_re hRH ρ)
    have hz2 : ‖Ztr θ T ρ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    calc (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)
        ≤ (Zeta23.zeroMult ρ : ℝ) * M ^ 2 * w.h ((ρ : ℂ).im / T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _))
            (w.h_nonneg _)
      _ = M ^ 2 * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)) := by
          rw [pow_zero]
          ring
theorem zero_sum_Dfn (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T)) ∧
    ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T) ≤ C := by
  obtain ⟨Cl, hCl⟩ := zero_sum_low w
  obtain ⟨C1, hC1⟩ := zero_sum_poly w 1
  obtain ⟨C4, hC4⟩ := zero_sum_poly w 4
  obtain ⟨Ct, hCt⟩ := zero_sum_tail w 4 0
  refine ⟨|Cl| + |C1| + |Ct|, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨sl, bl⟩ := hCl T hT
  obtain ⟨s1, b1⟩ := hC1 T hT
  have s4 := (hC4 T hT).1
  have bt := hCt T hT
  have st : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 4 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) s4
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (w.h_nonneg _)) (ind_nonneg T _)
    · exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (w.h_nonneg _)) (ind_le_one T _)
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T)
        = T ^ 2 * ((Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4)
          + (T ^ 3)⁻¹ * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 1
              * w.h ((ρ : ℂ).im / T))
          + (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 4 * w.h ((ρ : ℂ).im / T)
              * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0) := by
    intro ρ
    unfold Dfn
    rw [pow_one]
    ring
  have hsl := sl.mul_left (T ^ 2)
  have hs1 := s1.mul_left (T ^ 3)⁻¹
  refine ⟨((hsl.add hs1).add st).congr fun ρ => (heq ρ).symm, ?_⟩
  rw [tsum_congr heq, (hsl.add hs1).tsum_add st, hsl.tsum_add hs1, tsum_mul_left, tsum_mul_left]
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  have hT3 : (0 : ℝ) < T ^ 3 := by positivity
  have e1 : T ^ 2 * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 ≤ |Cl| := by
    calc T ^ 2 * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
        ≤ T ^ 2 * (Cl / T ^ 2) := mul_le_mul_of_nonneg_left bl hT2.le
      _ = Cl := by field_simp
      _ ≤ |Cl| := le_abs_self _
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  have e2 : (T ^ 3)⁻¹ * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 1 * w.h ((ρ : ℂ).im / T) ≤ |C1| := by
    have hx0 : 0 ≤ Real.log T / T := div_nonneg hlog0 hT0.le
    have hx1 : Real.log T / T ≤ 1 := (div_le_one hT0).mpr hlogT
    calc (T ^ 3)⁻¹ * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 1 * w.h ((ρ : ℂ).im / T)
        ≤ (T ^ 3)⁻¹ * (C1 * T ^ (1 + 1) * Real.log T) :=
          mul_le_mul_of_nonneg_left b1 (inv_nonneg.mpr hT3.le)
      _ = C1 * (Real.log T / T) := by
          field_simp
          ring
      _ ≤ |C1| * (Real.log T / T) := mul_le_mul_of_nonneg_right (le_abs_self C1) hx0
      _ ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg C1)
      _ = |C1| := mul_one _
  have e3 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 4 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0) ≤ |Ct| := by
    rw [pow_zero, div_one] at bt
    exact bt.trans (le_abs_self _)
  linarith
theorem S2_sub_S2D_le' (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |S2 w.h θ T - S2D w.h θ T| ≤ C * T ^ (1 / 2 + θ) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_diff_le
  obtain ⟨C', hC'⟩ := zero_sum_Dfn w
  refine ⟨C * |C'|, 2, fun T hT => ?_⟩
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨hs, hb⟩ := hC' T hT
  have hTθ : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le θ
  have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)
          - (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)‖
        ≤ C * T ^ θ * ((Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T)) := by
    intro ρ
    have hρ := zero_eq hRH ρ
    have h1 := hC θ T hT (ρ : ℂ).im (Bmol θ T ρ) (norm_Bmol_le hθ hT1 (zero_re hRH ρ))
    rw [← hρ] at h1
    have hm : (0 : ℝ) ≤ (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) :=
      mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
    have e : (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2
          * w.h ((ρ : ℂ).im / T)
          - (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)
        = ((Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T))
          * (‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 - ‖Dtr (Xtr T) ρ * Bmol θ T ρ‖ ^ 2) := by
      unfold Ztr
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
    calc (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T)
          * |‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 - ‖Dtr (Xtr T) ρ * Bmol θ T ρ‖ ^ 2|
        ≤ (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) * (C * T ^ θ * Dfn T (ρ : ℂ).im) :=
          mul_le_mul_of_nonneg_left h1 hm
      _ = C * T ^ θ * ((Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T)) := by
          ring
  have hsD := summable_S2D' hRH w θ hT
  have hsdiff := Summable.of_norm_bounded (hs.mul_left (C * T ^ θ)) hpt
  have hs2 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2
        * w.h ((ρ : ℂ).im / T)) := by
    refine (hsdiff.add hsD).congr fun ρ => ?_
    ring
  have hdiff : S2 w.h θ T - S2D w.h θ T = ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      ((Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)
          - (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)) := by
    unfold S2 S2D
    rw [hs2.tsum_sub hsD]
  rw [hdiff, ← Real.norm_eq_abs]
  have hbound := tsum_of_norm_bounded (hs.mul_left (C * T ^ θ)).hasSum hpt
  rw [tsum_mul_left] at hbound
  have hle : T ^ θ ≤ T ^ (1 / 2 + θ) :=
    Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hsum0 : 0 ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T) :=
    tsum_nonneg fun ρ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Dfn_nonneg hT0 _))
      (w.h_nonneg _)
  calc ‖∑' ρ : Zeta23.zetaZeroConfig.carrier,
        ((Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)
          - (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T))‖
      ≤ C * T ^ θ * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * Dfn T (ρ : ℂ).im * w.h ((ρ : ℂ).im / T) := hbound
    _ ≤ C * T ^ θ * |C'| :=
        mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (mul_nonneg hC0 hTθ)
    _ = C * |C'| * T ^ θ := by ring
    _ ≤ C * |C'| * T ^ (1 / 2 + θ) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hC0 (abs_nonneg _))
end BHB.Red.S2DAux
end
end Src_BHB_Red_S2DecompAux2
section Src_BHB_Red_S2DecompAux3
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red.S2DAux
theorem one_add_abs_sq_inv_le (s : ℝ) : ((1 + |s|) ^ 2)⁻¹ ≤ (1 + s ^ 2)⁻¹ := by
  apply inv_anti₀ (by positivity)
  nlinarith [abs_nonneg s, sq_abs s]
theorem log_two_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (2 + x) ≤ 1 + x := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + x by linarith)
  linarith
theorem log_two_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (2 + x) :=
  Real.log_nonneg (by linarith)
theorem integrable_h_pow (w : Weight) (n : ℕ) :
    Integrable (fun s : ℝ => w.h s * (1 + |s|) ^ n) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (n + 2)
  have hcont : Continuous (fun s : ℝ => w.h s * (1 + |s|) ^ n) :=
    w.h_cont.mul ((continuous_const.add continuous_abs).pow n)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have hu : 0 < 1 + |s| := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.le n)]
  calc |w.h s| * (1 + |s|) ^ n
      ≤ C / (1 + |s|) ^ (n + 2) * (1 + |s|) ^ n :=
        mul_le_mul_of_nonneg_right (hC s) (by positivity)
    _ = C * ((1 + |s|) ^ 2)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ C * (1 + s ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (one_add_abs_sq_inv_le s) hC0
theorem integrable_h_scaled (w : Weight) {T : ℝ} (hT : 0 < T) (a : ℕ) :
    Integrable (fun s : ℝ => w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a) := by
  have hT'1 : (1 : ℝ) ≤ max T 1 := le_max_right _ _
  have hTT' : T ≤ max T 1 := le_max_left _ _
  have hT'0 : (0 : ℝ) < max T 1 := by linarith
  have hcont : Continuous (fun s : ℝ => w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a) := by
    refine (w.h_cont.mul ?_).mul (by fun_prop)
    refine Continuous.log (by fun_prop) (fun s => ?_)
    have := abs_nonneg (T * s)
    linarith
  refine ((integrable_h_pow w (a + 1)).const_mul ((max T 1) ^ (a + 1))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  have hs0 := abs_nonneg s
  have h1 : 1 + |T * s| ≤ max T 1 * (1 + |s|) := by
    rw [abs_mul, abs_of_pos hT]
    nlinarith [mul_le_mul_of_nonneg_right hTT' hs0]
  have h2 : Real.log (2 + |T * s|) ≤ max T 1 * (1 + |s|) :=
    (log_two_add_le (abs_nonneg _)).trans h1
  have h3 : 0 ≤ Real.log (2 + |T * s|) := log_two_add_nonneg (abs_nonneg _)
  have h4 : (0 : ℝ) ≤ 1 + |T * s| := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w.h_nonneg s), abs_of_nonneg h3,
    abs_of_nonneg (pow_nonneg h4 a)]
  calc w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a
      ≤ w.h s * (max T 1 * (1 + |s|)) * (max T 1 * (1 + |s|)) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (w.h_nonneg s)) (pow_le_pow_left₀ h4 h1 a)
          (pow_nonneg h4 a) (mul_nonneg (w.h_nonneg s) (by positivity))
    _ = (max T 1) ^ (a + 1) * (w.h s * (1 + |s|) ^ (a + 1)) := by
        rw [mul_pow]
        ring
theorem integrable_h_log_pow (w : Weight) {T : ℝ} (hT : 0 < T) (a : ℕ) :
    Integrable (fun r : ℝ => w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a) := by
  have h := (integrable_h_scaled w hT a).comp_div hT.ne'
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  have e : T * (r / T) = r := by field_simp
  simp only [e]
theorem measurableSet_tail (T : ℝ) : MeasurableSet {r : ℝ | T ^ (5 / 4 : ℝ) < |r|} :=
  measurableSet_lt measurable_const continuous_abs.measurable
theorem integrable_h_log_pow_ind (w : Weight) {T : ℝ} (hT : 0 < T) (a : ℕ) :
    Integrable (fun r : ℝ => w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
      * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0)) := by
  have h := (integrable_h_log_pow w hT a).indicator (measurableSet_tail T)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : T ^ (5 / 4 : ℝ) < |r|
  · rw [Set.indicator_of_mem (show r ∈ {r : ℝ | T ^ (5 / 4 : ℝ) < |r|} from hr)]
    simp only [if_pos hr, mul_one]
  · rw [Set.indicator_of_notMem (show r ∉ {r : ℝ | T ^ (5 / 4 : ℝ) < |r|} from hr)]
    simp only [if_neg hr, mul_zero]
theorem integrable_h_log_low (w : Weight) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4) := by
  have hcont : Continuous (fun r : ℝ => w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4) := by
    refine Continuous.div ((w.h_cont.comp (continuous_id.div_const T)).mul ?_) (by fun_prop)
      (fun r => ?_)
    · refine Continuous.log (by fun_prop) (fun r => ?_)
      have := abs_nonneg r
      linarith
    · have := abs_nonneg r
      positivity
  refine (integrable_h_log_pow w hT 0).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  have hr := abs_nonneg r
  have h3 : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg hr
  have h4 : (1 : ℝ) ≤ (1 + |r|) ^ 4 := one_le_pow₀ (by linarith)
  have h5 : 0 ≤ w.h (r / T) * Real.log (2 + |r|) := mul_nonneg (w.h_nonneg _) h3
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h5 (by positivity)), pow_zero, mul_one]
  exact div_le_self h5 h4
theorem integrable_M2tr' (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => w.h (r / T) * Zeta23.EF.gammaBracket r
      * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
  obtain ⟨CΩ, hCΩ⟩ := abs_gammaBracket_le
  have hcont : Continuous (fun r : ℝ => w.h (r / T) * Zeta23.EF.gammaBracket r
      * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) :=
    ((w.h_cont.comp (continuous_id.div_const T)).mul TMA.Kernel.continuous_gammaBracket).mul
      ((continuous_Ztr_line' θ T).norm.pow 2)
  refine ((integrable_h_log_pow w hT 0).const_mul (|CΩ|
    * ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  have hlog : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg (abs_nonneg r)
  have h1 : |Zeta23.EF.gammaBracket r| ≤ |CΩ| * Real.log (2 + |r|) :=
    (hCΩ r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)
  have h2 : ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_Ztr_le_const θ T (line_re r)) 2
  have hz2 : 0 ≤ ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w.h_nonneg _), abs_of_nonneg hz2]
  calc w.h (r / T) * |Zeta23.EF.gammaBracket r| * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ w.h (r / T) * (|CΩ| * Real.log (2 + |r|))
          * ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (w.h_nonneg _)) h2 (sq_nonneg _)
          (mul_nonneg (w.h_nonneg _) (mul_nonneg (abs_nonneg _) hlog))
    _ = |CΩ| * ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2
          * (w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 0) := by
        rw [pow_zero]
        ring
theorem integrable_M2inf' (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => w.h (r / T) * Zeta23.EF.gammaBracket r
      * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
  obtain ⟨CΩ, hCΩ⟩ := abs_gammaBracket_le
  obtain ⟨C1, hC1⟩ := norm_deriv_zeta_le
  have hcont : Continuous (fun r : ℝ => w.h (r / T) * Zeta23.EF.gammaBracket r
      * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) :=
    ((w.h_cont.comp (continuous_id.div_const T)).mul TMA.Kernel.continuous_gammaBracket).mul
      ((continuous_deriv_zeta_line.mul (continuous_Bmol_line θ T)).norm.pow 2)
  refine ((integrable_h_log_pow w hT 2).const_mul (|CΩ|
    * (|C1| * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  have hr := abs_nonneg r
  have hlog : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg hr
  have hB0 : 0 ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h1 : |Zeta23.EF.gammaBracket r| ≤ |CΩ| * Real.log (2 + |r|) :=
    (hCΩ r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)
  have h2 : ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖
      ≤ |C1| * (1 + |r|) * ∑ k ∈ Krange θ T, |bcoef θ T k| := by
    rw [norm_mul]
    exact mul_le_mul ((hC1 r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      (norm_Bmol_le_sum θ T (line_re r)) (norm_nonneg _) (by positivity)
  have h3 : ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ (|C1| * (1 + |r|) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hz2 : 0 ≤ ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I)
      * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w.h_nonneg _), abs_of_nonneg hz2]
  calc w.h (r / T) * |Zeta23.EF.gammaBracket r|
        * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ w.h (r / T) * (|CΩ| * Real.log (2 + |r|))
          * (|C1| * (1 + |r|) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (w.h_nonneg _)) h3 (sq_nonneg _)
          (mul_nonneg (w.h_nonneg _) (mul_nonneg (abs_nonneg _) hlog))
    _ = |CΩ| * (|C1| * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2
          * (w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 2) := by ring
theorem integral_h_poly_le' (w : Weight) (a : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a ≤ C * T ^ (a + 1) * Real.log T := by
  refine ⟨3 * ∫ s : ℝ, w.h s * (1 + |s|) ^ (a + 1), fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hlogT : 1 ≤ 2 * Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have e : ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
      = |T| • ∫ s : ℝ, w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a := by
    rw [← MeasureTheory.Measure.integral_comp_div
      (fun s : ℝ => w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a) T]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have e' : T * (r / T) = r := by field_simp
    simp only [e']
  have hmono : ∫ s : ℝ, w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a
      ≤ ∫ s : ℝ, 3 * T ^ a * Real.log T * (w.h s * (1 + |s|) ^ (a + 1)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => ?_)
      ((integrable_h_pow w (a + 1)).const_mul _) (Filter.Eventually.of_forall fun s => ?_)
    · have h4 : (0 : ℝ) ≤ 1 + |T * s| := by positivity
      exact mul_nonneg (mul_nonneg (w.h_nonneg s) (log_two_add_nonneg (abs_nonneg _)))
        (pow_nonneg h4 a)
    · have hs0 := abs_nonneg s
      have hTs : |T * s| = T * |s| := by rw [abs_mul, abs_of_pos hT0]
      have h4 : (0 : ℝ) ≤ 1 + |T * s| := by positivity
      have h1 : 1 + |T * s| ≤ T * (1 + |s|) := by
        rw [hTs]
        nlinarith
      have h2 : Real.log (2 + |T * s|) ≤ 3 * Real.log T * (1 + |s|) := by
        have h5 : 2 + |T * s| ≤ T * (2 + |s|) := by
          rw [hTs]
          nlinarith
        have h6 : Real.log (2 + |T * s|) ≤ Real.log T + Real.log (2 + |s|) := by
          rw [← Real.log_mul hT0.ne' (by linarith)]
          exact Real.log_le_log (by linarith [abs_nonneg (T * s)]) h5
        have h7 := log_two_add_le hs0
        nlinarith [mul_nonneg hlog0 hs0]
      have h3 : 0 ≤ Real.log (2 + |T * s|) := log_two_add_nonneg (abs_nonneg _)
      calc w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a
          ≤ w.h s * (3 * Real.log T * (1 + |s|)) * (T * (1 + |s|)) ^ a :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (w.h_nonneg s)) (pow_le_pow_left₀ h4 h1 a)
              (pow_nonneg h4 a) (mul_nonneg (w.h_nonneg s) (by positivity))
        _ = 3 * T ^ a * Real.log T * (w.h s * (1 + |s|) ^ (a + 1)) := by
            rw [mul_pow]
            ring
  rw [integral_const_mul] at hmono
  rw [e, abs_of_pos hT0, smul_eq_mul]
  calc T * ∫ s : ℝ, w.h s * Real.log (2 + |T * s|) * (1 + |T * s|) ^ a
      ≤ T * (3 * T ^ a * Real.log T * ∫ s : ℝ, w.h s * (1 + |s|) ^ (a + 1)) :=
        mul_le_mul_of_nonneg_left hmono hT0.le
    _ = 3 * (∫ s : ℝ, w.h s * (1 + |s|) ^ (a + 1)) * T ^ (a + 1) * Real.log T := by ring
theorem h_le_sq (w : Weight) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, w.h x ≤ B * x ^ 2 := by
  obtain ⟨B, hB⟩ := w.h_small
  obtain ⟨H, hH⟩ := h_le w
  have hH0 : 0 ≤ H := (w.h_nonneg 0).trans (hH 0)
  have hquad : ∀ x : ℝ, w.h x ≤ max B H * x ^ 2 := by
    intro x
    by_cases hx : |x| ≤ 1
    · exact (hB x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x))
    · have hx1 : 1 ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith [not_le.mp hx]
      calc w.h x ≤ H := hH x
        _ ≤ H * x ^ 2 := le_mul_of_one_le_right hH0 hx1
        _ ≤ max B H * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
  exact ⟨max B H, hH0.trans (le_max_right _ _), hquad⟩
theorem log_two_add_le_rpow (r : ℝ) :
    Real.log (2 + |r|) ≤ 3 * (1 + |r|) ^ (1 / 2 : ℝ) := by
  have hr := abs_nonneg r
  have hu : (1 : ℝ) ≤ 1 + |r| := by linarith
  have hu0 : (0 : ℝ) < 1 + |r| := by linarith
  have h1 : Real.log (2 + |r|) ≤ Real.log 2 + Real.log (1 + |r|) := by
    rw [← Real.log_mul (by norm_num) hu0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (1 + |r|) ≤ (1 + |r|) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hu0.le (by norm_num)
  have h3 : (1 : ℝ) ≤ (1 + |r|) ^ (1 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h5 : (1 + |r|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (1 + |r|) ^ (1 / 2 : ℝ) := by ring
  linarith
theorem integral_h_low_le' (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4 ≤ C / T ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := h_le_sq w
  have hG : Integrable (fun r : ℝ => 3 * (1 + |r|) ^ (-(3 / 2 : ℝ))) := by
    have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul 3
    simpa only [Real.norm_eq_abs] using h
  refine ⟨B * ∫ r : ℝ, 3 * (1 + |r|) ^ (-(3 / 2 : ℝ)), fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hmono : ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4
      ≤ ∫ r : ℝ, B / T ^ 2 * (3 * (1 + |r|) ^ (-(3 / 2 : ℝ))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => ?_)
      (hG.const_mul _) (Filter.Eventually.of_forall fun r => ?_)
    · have hr := abs_nonneg r
      exact div_nonneg (mul_nonneg (w.h_nonneg _) (log_two_add_nonneg hr)) (by positivity)
    · have hr := abs_nonneg r
      have hu : (1 : ℝ) ≤ 1 + |r| := by linarith
      have hu0 : (0 : ℝ) < 1 + |r| := by linarith
      have hlog0 : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg hr
      have hlog := log_two_add_le_rpow r
      have hh : w.h (r / T) ≤ B * (r / T) ^ 2 := hB (r / T)
      have hr2 : r ^ 2 ≤ (1 + |r|) ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left₀ hr (by linarith) 2
      have hhalf : (0 : ℝ) ≤ (1 + |r|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu0.le _
      have e32 : (1 + |r|) ^ (-(3 / 2 : ℝ)) = (1 + |r|) ^ (1 / 2 : ℝ) / (1 + |r|) ^ 2 := by
        rw [← Real.rpow_natCast (1 + |r|) 2, ← Real.rpow_sub hu0]
        norm_num
      calc w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4
          ≤ B * (r / T) ^ 2 * (3 * (1 + |r|) ^ (1 / 2 : ℝ)) / (1 + |r|) ^ 4 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hh hlog hlog0 (mul_nonneg hB0 (sq_nonneg _))
        _ = B / T ^ 2 * (3 * (1 + |r|) ^ (1 / 2 : ℝ)) * (r ^ 2 / (1 + |r|) ^ 4) := by
            rw [div_pow]
            ring
        _ ≤ B / T ^ 2 * (3 * (1 + |r|) ^ (1 / 2 : ℝ)) * ((1 + |r|) ^ 2 / (1 + |r|) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right hr2 (by positivity)
        _ = B / T ^ 2 * (3 * (1 + |r|) ^ (-(3 / 2 : ℝ))) := by
            rw [e32]
            field_simp
  rw [integral_const_mul] at hmono
  calc ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4
      ≤ B / T ^ 2 * ∫ r : ℝ, 3 * (1 + |r|) ^ (-(3 / 2 : ℝ)) := hmono
    _ = B * (∫ r : ℝ, 3 * (1 + |r|) ^ (-(3 / 2 : ℝ))) / T ^ 2 := by ring
theorem integral_h_tail_le' (w : Weight) (a b : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
        * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0) ≤ C / T ^ b := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (5 * (a + b + 3))
  refine ⟨C * 2 ^ (a + 3) * ∫ r : ℝ, (1 + r ^ 2)⁻¹, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTb : (0 : ℝ) < T ^ b := pow_pos hT0 b
  have hmono : ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
        * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0)
      ≤ ∫ r : ℝ, C * 2 ^ (a + 3) / T ^ b * (1 + r ^ 2)⁻¹ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => ?_)
      (integrable_inv_one_add_sq.const_mul _) (Filter.Eventually.of_forall fun r => ?_)
    · have h4 : (0 : ℝ) ≤ 1 + |r| := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (w.h_nonneg _) (log_two_add_nonneg (abs_nonneg r)))
        (pow_nonneg h4 a)) (ind_nonneg T r)
    · by_cases hcase : T ^ (5 / 4 : ℝ) < |r|
      · simp only [if_pos hcase, mul_one]
        have hρT : T ≤ |r| := by
          have h1 : T ≤ T ^ (5 / 4 : ℝ) := by
            calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
              _ ≤ T ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          linarith
        have hρ0 : (0 : ℝ) < |r| := by linarith
        have hρ1 : (1 : ℝ) ≤ |r| := by linarith
        have hρ5 : T ^ 5 ≤ |r| ^ 4 := by
          have e5 : (T ^ (5 / 4 : ℝ)) ^ 4 = T ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast]
            norm_num
          rw [← e5]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hcase.le 4
        have hA : w.h (r / T) ≤ C / |r| ^ (a + b + 3) := by
          have h1 := (le_abs_self _).trans (hC (r / T))
          have h2 : |r| ≤ (|r| / T) ^ 5 := by
            rw [div_pow, le_div_iff₀ (pow_pos hT0 5)]
            calc |r| * T ^ 5 ≤ |r| * |r| ^ 4 := mul_le_mul_of_nonneg_left hρ5 hρ0.le
              _ = |r| ^ 5 := by ring
          have h3 : |r| ^ (a + b + 3) ≤ (1 + |r / T|) ^ (5 * (a + b + 3)) := by
            rw [pow_mul, abs_div, abs_of_pos hT0]
            apply pow_le_pow_left₀ hρ0.le
            calc |r| ≤ (|r| / T) ^ 5 := h2
              _ ≤ (1 + |r| / T) ^ 5 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 5
          exact h1.trans (div_le_div_of_nonneg_left hC0 (by positivity) h3)
        have hB1 : Real.log (2 + |r|) ≤ 2 * |r| := by
          have := log_two_add_le hρ0.le
          linarith
        have hB2 : (1 + |r|) ^ a ≤ (2 * |r|) ^ a :=
          pow_le_pow_left₀ (by positivity) (by linarith) a
        have hlog0 : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg hρ0.le
        have h1 : ((|r| ^ b)⁻¹ : ℝ) ≤ (T ^ b)⁻¹ :=
          inv_anti₀ hTb (pow_le_pow_left₀ hT0.le hρT b)
        have h2 : ((|r| ^ 2)⁻¹ : ℝ) ≤ 4 * (1 + r ^ 2)⁻¹ := by
          rw [sq_abs]
          have e : (4 : ℝ) * (1 + r ^ 2)⁻¹ = ((1 + r ^ 2) / 4)⁻¹ := by
            rw [inv_div, div_eq_mul_inv]
          rw [e]
          apply inv_anti₀ (by positivity)
          have : (1 : ℝ) ≤ r ^ 2 := by
            rw [← sq_abs]
            nlinarith
          linarith
        calc w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
            ≤ C / |r| ^ (a + b + 3) * (2 * |r|) * (2 * |r|) ^ a :=
              mul_le_mul (mul_le_mul hA hB1 hlog0 (by positivity)) hB2 (by positivity)
                (by positivity)
          _ = C * 2 ^ (a + 1) * ((|r| ^ b)⁻¹ * (|r| ^ 2)⁻¹) := by
              have e1 : |r| ^ (a + b + 3) = |r| ^ a * |r| ^ b * |r| ^ 2 * |r| := by ring
              rw [e1, mul_pow]
              field_simp
              ring
          _ ≤ C * 2 ^ (a + 1) * ((T ^ b)⁻¹ * (4 * (1 + r ^ 2)⁻¹)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = C * 2 ^ (a + 3) / T ^ b * (1 + r ^ 2)⁻¹ := by
              rw [show a + 3 = a + 1 + 2 from rfl, pow_add _ (a + 1) 2]
              field_simp
              ring
      · simp only [if_neg hcase, mul_zero]
        positivity
  rw [integral_const_mul] at hmono
  calc ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ a
        * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0)
      ≤ C * 2 ^ (a + 3) / T ^ b * ∫ r : ℝ, (1 + r ^ 2)⁻¹ := hmono
    _ = C * 2 ^ (a + 3) * (∫ r : ℝ, (1 + r ^ 2)⁻¹) / T ^ b := by ring
theorem integral_Dfn (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Integrable (fun r : ℝ => w.h (r / T) * Real.log (2 + |r|) * Dfn T r) ∧
    ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * Dfn T r ≤ C := by
  obtain ⟨Cl, hCl⟩ := integral_h_low_le' w
  obtain ⟨C1, hC1⟩ := integral_h_poly_le' w 1
  obtain ⟨Ct, hCt⟩ := integral_h_tail_le' w 4 0
  refine ⟨|Cl| + |C1| + |Ct|, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have bl := hCl T hT
  have b1 := hC1 T hT
  have bt := hCt T hT
  have il := (integrable_h_log_low w hT0).const_mul (T ^ 2)
  have i1 := (integrable_h_log_pow w hT0 1).const_mul (T ^ 3)⁻¹
  have it := integrable_h_log_pow_ind w hT0 4
  have heq : ∀ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * Dfn T r
      = T ^ 2 * (w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4)
        + (T ^ 3)⁻¹ * (w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 1)
        + w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 4
            * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0) := by
    intro r
    unfold Dfn
    rw [pow_one]
    ring
  have il1 : Integrable (fun r : ℝ =>
      T ^ 2 * (w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4)
        + (T ^ 3)⁻¹ * (w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 1)) := il.add i1
  refine ⟨(il1.add it).congr (Filter.Eventually.of_forall fun r => (heq r).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_add il1 it,
    integral_add il i1, integral_const_mul, integral_const_mul]
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  have hT3 : (0 : ℝ) < T ^ 3 := by positivity
  have e1 : T ^ 2 * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4 ≤ |Cl| := by
    calc T ^ 2 * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) / (1 + |r|) ^ 4
        ≤ T ^ 2 * (Cl / T ^ 2) := mul_le_mul_of_nonneg_left bl hT2.le
      _ = Cl := by field_simp
      _ ≤ |Cl| := le_abs_self _
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  have e2 : (T ^ 3)⁻¹ * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 1 ≤ |C1| := by
    have hx0 : 0 ≤ Real.log T / T := div_nonneg hlog0 hT0.le
    have hx1 : Real.log T / T ≤ 1 := (div_le_one hT0).mpr hlogT
    calc (T ^ 3)⁻¹ * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 1
        ≤ (T ^ 3)⁻¹ * (C1 * T ^ (1 + 1) * Real.log T) :=
          mul_le_mul_of_nonneg_left b1 (inv_nonneg.mpr hT3.le)
      _ = C1 * (Real.log T / T) := by
          field_simp
          ring
      _ ≤ |C1| * (Real.log T / T) := mul_le_mul_of_nonneg_right (le_abs_self C1) hx0
      _ ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg C1)
      _ = |C1| := mul_one _
  have e3 : ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * (1 + |r|) ^ 4
      * (if T ^ (5 / 4 : ℝ) < |r| then 1 else 0) ≤ |Ct| := by
    rw [pow_zero, div_one] at bt
    exact bt.trans (le_abs_self _)
  linarith
theorem M2inf_sub_M2tr_le' (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |M2inf w.h θ T - M2tr w.h θ T| ≤ C * T ^ (1 / 2 + θ) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_diff_le
  obtain ⟨CΩ, hCΩ⟩ := abs_gammaBracket_le
  obtain ⟨C', hC'⟩ := integral_Dfn w
  refine ⟨1 / (2 * π) * (|CΩ| * C * |C'|), 2, fun T hT => ?_⟩
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨hi, hb⟩ := hC' T hT
  have hTθ : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le θ
  have hi1 := integrable_M2inf' w θ hT0
  have hi2 := integrable_M2tr' w θ hT0
  have hpt : ∀ r : ℝ,
      ‖w.h (r / T) * Zeta23.EF.gammaBracket r
          * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2‖
      ≤ |CΩ| * C * T ^ θ * (w.h (r / T) * Real.log (2 + |r|) * Dfn T r) := by
    intro r
    have hlog : 0 ≤ Real.log (2 + |r|) := log_two_add_nonneg (abs_nonneg r)
    have h1 := hC θ T hT r (Bmol θ T (1 / 2 + (r : ℂ) * I)) (norm_Bmol_le hθ hT1 (line_re r))
    have h2 : |Zeta23.EF.gammaBracket r| ≤ |CΩ| * Real.log (2 + |r|) :=
      (hCΩ r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)
    have e : w.h (r / T) * Zeta23.EF.gammaBracket r
          * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        = w.h (r / T) * (Zeta23.EF.gammaBracket r
          * (‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
            - ‖Dtr (Xtr T) (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2)) := by
      unfold Ztr
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (w.h_nonneg _), abs_mul]
    calc w.h (r / T) * (|Zeta23.EF.gammaBracket r|
          * |‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
            - ‖Dtr (Xtr T) (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2|)
        ≤ w.h (r / T) * (|CΩ| * Real.log (2 + |r|) * (C * T ^ θ * Dfn T r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) hlog)) (w.h_nonneg _)
      _ = |CΩ| * C * T ^ θ * (w.h (r / T) * Real.log (2 + |r|) * Dfn T r) := by ring
  have hint : ‖∫ r : ℝ, (w.h (r / T) * Zeta23.EF.gammaBracket r
          * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2)‖
      ≤ |CΩ| * C * T ^ θ * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * Dfn T r := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => norm_nonneg _)
        (hi.const_mul _) (Filter.Eventually.of_forall hpt))
  have hle : T ^ θ ≤ T ^ (1 / 2 + θ) :=
    Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hint0 : 0 ≤ ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * Dfn T r :=
    integral_nonneg fun r => mul_nonneg (mul_nonneg (w.h_nonneg _)
      (log_two_add_nonneg (abs_nonneg r))) (Dfn_nonneg hT0 r)
  have hπ : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  unfold M2inf M2tr
  rw [← mul_sub, ← integral_sub hi1 hi2, abs_mul, abs_of_nonneg hπ, ← Real.norm_eq_abs]
  calc 1 / (2 * π) * ‖∫ r : ℝ, (w.h (r / T) * Zeta23.EF.gammaBracket r
          * ‖deriv riemannZeta (1 / 2 + (r : ℂ) * I) * Bmol θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2)‖
      ≤ 1 / (2 * π) * (|CΩ| * C * T ^ θ
          * ∫ r : ℝ, w.h (r / T) * Real.log (2 + |r|) * Dfn T r) :=
        mul_le_mul_of_nonneg_left hint hπ
    _ ≤ 1 / (2 * π) * (|CΩ| * C * T ^ θ * |C'|) := by
        apply mul_le_mul_of_nonneg_left _ hπ
        exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _))
          (mul_nonneg (mul_nonneg (abs_nonneg _) hC0) hTθ)
    _ = 1 / (2 * π) * (|CΩ| * C * |C'|) * T ^ θ := by ring
    _ ≤ 1 / (2 * π) * (|CΩ| * C * |C'|) * T ^ (1 / 2 + θ) := by
        apply mul_le_mul_of_nonneg_left hle
        exact mul_nonneg hπ (mul_nonneg (mul_nonneg (abs_nonneg _) hC0) (abs_nonneg _))
theorem norm_Dtr_zero_le (X : ℝ) : ‖Dtr X 0‖ ≤ ∑ m ∈ Mrange X, dco X m := by
  unfold Dtr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [neg_zero, Complex.cpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dco_nonneg X m)]
theorem norm_Dtr_one_le (X : ℝ) : ‖Dtr X 1‖ ≤ ∑ m ∈ Mrange X, dco X m / m := by
  unfold Dtr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [Complex.cpow_neg_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dco_nonneg X m), Complex.norm_natCast, div_eq_mul_inv]
theorem norm_Bmol_zero_le (θ T : ℝ) : ‖Bmol θ T 0‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| := by
  unfold Bmol
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [neg_zero, Complex.cpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem norm_Bmol_one_le (θ T : ℝ) : ‖Bmol θ T 1‖ ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| / k := by
  unfold Bmol
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Complex.cpow_neg_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, div_eq_mul_inv]
theorem norm_P2_le' (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖P2 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 4 := by
  obtain ⟨C, T₀, hC⟩ := norm_Hc_le w
  refine ⟨|C| * 100 * (2 + θ), max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hX1 : 1 ≤ Xtr T := one_le_Xtr hT1.le
  have hX0 : 0 < Xtr T := Xtr_pos hT0
  obtain ⟨hp, hm⟩ := hC T hTT₀
  have hCT : C / T ≤ |C| / T := div_le_div_of_nonneg_right (le_abs_self C) hT0.le
  have hH : ‖Hc w (I / (2 * T)) + Hc w (-I / (2 * T))‖ ≤ 2 * |C| / T := by
    have := norm_add_le (Hc w (I / (2 * T))) (Hc w (-I / (2 * T)))
    have e : 2 * |C| / T = |C| / T + |C| / T := by ring
    linarith
  set L : ℝ := Real.log T with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hT2
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 0 < L := by linarith
  have hlogX : Real.log (2 * Xtr T) = Real.log 2 + 3 / 2 * L := by
    rw [Real.log_mul (by norm_num) hX0.ne', log_Xtr hT0]
  have hlX0 : 0 ≤ Real.log (2 * Xtr T) := Real.log_nonneg (by linarith)
  have hlX : Real.log (2 * Xtr T) ≤ 5 / 2 * L := by rw [hlogX]; linarith
  have hlX1 : 1 + Real.log (2 * Xtr T) ≤ 4 * L := by rw [hlogX]; linarith
  have hθL : 1 + θ * L ≤ (2 + θ) * L := by nlinarith
  have hb0 : (0 : ℝ) ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hb1 : (0 : ℝ) ≤ ∑ k ∈ Krange θ T, |bcoef θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hZ0 : ‖Ztr θ T 0‖ ≤ 2 * Xtr T * Real.log (2 * Xtr T) * T ^ θ := by
    unfold Ztr
    rw [norm_mul]
    exact mul_le_mul ((norm_Dtr_zero_le _).trans (sum_dco_le hX1))
      ((norm_Bmol_zero_le θ T).trans (sum_abs_bcoef_le hθ hT1)) (norm_nonneg _)
      (by positivity)
  have hZ1 : ‖Ztr θ T 1‖
      ≤ Real.log (2 * Xtr T) * (1 + Real.log (2 * Xtr T)) * (1 + θ * L) := by
    unfold Ztr
    rw [norm_mul]
    exact mul_le_mul ((norm_Dtr_one_le _).trans (sum_dco_div_le hX1))
      ((norm_Bmol_one_le θ T).trans (sum_abs_bcoef_div_le hθ hT1)) (norm_nonneg _)
      (by positivity)
  have hXT : Xtr T = T * T ^ (1 / 2 : ℝ) := by
    unfold Xtr
    nth_rewrite 2 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    norm_num
  have hTT : T ^ (1 / 2 : ℝ) * T ^ θ = T ^ (1 / 2 + θ) := (Real.rpow_add hT0 _ _).symm
  have hTh0 : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  have hZ0' : ‖Ztr θ T 0‖ ≤ T * (5 * L * T ^ (1 / 2 + θ)) := by
    calc ‖Ztr θ T 0‖ ≤ 2 * Xtr T * Real.log (2 * Xtr T) * T ^ θ := hZ0
      _ ≤ 2 * Xtr T * (5 / 2 * L) * T ^ θ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hT0.le _)
          exact mul_le_mul_of_nonneg_left hlX (by positivity)
      _ = T * (5 * L * (T ^ (1 / 2 : ℝ) * T ^ θ)) := by
          rw [hXT]
          ring
      _ = T * (5 * L * T ^ (1 / 2 + θ)) := by rw [hTT]
  have hZ1' : ‖Ztr θ T 1‖ ≤ 5 / 2 * L * (4 * L) * ((2 + θ) * L) := by
    refine hZ1.trans ?_
    have h1 : (0 : ℝ) ≤ 1 + Real.log (2 * Xtr T) := by linarith
    have h2 : (0 : ℝ) ≤ 1 + θ * L := by positivity
    exact mul_le_mul (mul_le_mul hlX hlX1 h1 (by positivity)) hθL h2 (by positivity)
  unfold P2
  rw [norm_mul, norm_mul]
  calc ‖Hc w (I / (2 * T)) + Hc w (-I / (2 * T))‖ * ‖Ztr θ T 0‖ * ‖Ztr θ T 1‖
      ≤ 2 * |C| / T * (T * (5 * L * T ^ (1 / 2 + θ)))
          * (5 / 2 * L * (4 * L) * ((2 + θ) * L)) :=
        mul_le_mul (mul_le_mul hH hZ0' (norm_nonneg _) (by positivity)) hZ1' (norm_nonneg _)
          (by positivity)
    _ = |C| * 100 * (2 + θ) * T ^ (1 / 2 + θ) * L ^ 4 := by
        field_simp
        ring
end BHB.Red.S2DAux
end
end Src_BHB_Red_S2DecompAux3
section Src_BHB_Red_S2Decomp
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red
theorem S2_sub_S2D_le (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |S2 w.h θ T - S2D w.h θ T| ≤ C * T ^ (1 / 2 + θ) := by
  exact S2DAux.S2_sub_S2D_le' hRH w hθ
def qsum (θ T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
    ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
      * F (m₁ * k₁) (m₂ * k₂)
theorem qsum_add (θ T : ℝ) (F G : ℕ → ℕ → ℂ) :
    qsum θ T (fun a b => F a b + G a b) = qsum θ T F + qsum θ T G := by
  unfold qsum
  simp only [mul_add, Finset.sum_add_distrib]
theorem qsum_sub (θ T : ℝ) (F G : ℕ → ℕ → ℂ) :
    qsum θ T (fun a b => F a b - G a b) = qsum θ T F - qsum θ T G := by
  unfold qsum
  simp only [mul_sub, Finset.sum_sub_distrib]
theorem S2D_eq_qsum (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (S2D w.h θ T : ℂ) = qsum θ T (fun N₁ N₂ => Kx w.h T ((N₁ : ℝ) / N₂)) := by
  unfold qsum
  exact S2DAux.S2D_eq_sum hRH w θ hT
theorem qsum_pole (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    qsum θ T (fun N₁ N₂ => Hc w (I / (2 * T)) * (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
      + Hc w (-I / (2 * T)) / (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)) = P2 w θ T := by
  unfold qsum
  exact S2DAux.pole_sum w θ T
theorem qsum_Gam (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    qsum θ T (fun N₁ N₂ => Gam w T ((N₁ : ℝ) / N₂)) = (M2tr w.h θ T : ℂ) := by
  unfold qsum
  exact S2DAux.Gam_sum w θ hT
theorem qsum_Pside (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    qsum θ T (fun N₁ N₂ => Pside w T ((N₁ : ℝ) / N₂))
      = S2main w θ T + (starRingEnd ℂ) (S2main w θ T) := by
  unfold qsum
  exact S2DAux.Pside_sum w θ hT
theorem qsum_congr_pos (θ T : ℝ) {F G : ℕ → ℕ → ℂ}
    (h : ∀ N₁ N₂ : ℕ, 1 ≤ N₁ → 1 ≤ N₂ → F N₁ N₂ = G N₁ N₂) : qsum θ T F = qsum θ T G := by
  unfold qsum
  refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun m₁ hm₁ =>
    Finset.sum_congr rfl fun k₂ hk₂ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
  have h1 : 1 ≤ m₁ * k₁ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm₁).1)
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk₁).1))
  have h2 : 1 ≤ m₂ * k₂ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm₂).1)
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk₂).1))
  rw [h _ _ h1 h2]
theorem S2D_eq (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    S2D w.h θ T = M2tr w.h θ T + (P2 w θ T).re - 2 * (S2main w θ T).re := by
  have h1 := S2D_eq_qsum hRH w θ hT
  have h2 : qsum θ T (fun N₁ N₂ => Kx w.h T ((N₁ : ℝ) / N₂))
      = qsum θ T (fun N₁ N₂ => (Hc w (I / (2 * T)) * (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
          + Hc w (-I / (2 * T)) / (Real.sqrt ((N₁ : ℝ) / N₂) : ℂ)
          - Pside w T ((N₁ : ℝ) / N₂)) + Gam w T ((N₁ : ℝ) / N₂)) := by
    refine qsum_congr_pos θ T fun N₁ N₂ hN₁ hN₂ => ?_
    have hpos : (0 : ℝ) < (N₁ : ℝ) / N₂ := by
      have a1 : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
      have a2 : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
      positivity
    exact Kx_eq hRH w hT hpos
  rw [h2, qsum_add, qsum_sub, qsum_pole w θ hT, qsum_Pside w θ hT, qsum_Gam w θ hT] at h1
  have h3 := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at h3
  linarith
theorem continuous_Ztr_line (θ T : ℝ) :
    Continuous (fun r : ℝ => Ztr θ T (1 / 2 + (r : ℂ) * I)) := by
  exact S2DAux.continuous_Ztr_line' θ T
theorem integrable_M2tr (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => w.h (r / T) * Zeta23.EF.gammaBracket r
      * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
  exact S2DAux.integrable_M2tr' w θ hT
theorem M2inf_sub_M2tr_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |M2inf w.h θ T - M2tr w.h θ T| ≤ C * T ^ (1 / 2 + θ) := by
  exact S2DAux.M2inf_sub_M2tr_le' w hθ
theorem norm_P2_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖P2 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 4 := by
  exact S2DAux.norm_P2_le' w hθ
end BHB.Red
end
end Src_BHB_Red_S2Decomp
section Src_BHB_Red_Lin2Aux1
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red.Lin2Aux
theorem hasSum_fiber_finset {α γ : Type*} {f : α → ℂ} (hf : Summable f) (φ : α → γ)
    (s : γ → Finset α) (h1 : ∀ a, f a ≠ 0 → a ∈ s (φ a)) (h2 : ∀ c, ∀ a ∈ s c, φ a = c) :
    HasSum (fun c => ∑ a ∈ s c, f a) (∑' a, f a) := by
  have h := hf.hasSum.tsum_fiberwise φ
  have heq : (fun c : γ => ∑' b : (φ ⁻¹' {c} : Set α), f b) = fun c => ∑ a ∈ s c, f a := by
    funext c
    rw [tsum_subtype (φ ⁻¹' {c}) f, tsum_eq_sum (s := s c)]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Set.indicator_of_mem]
      exact h2 c a ha
    · intro a ha
      by_cases hfa : f a = 0
      · by_cases hm : a ∈ φ ⁻¹' {c}
        · rw [Set.indicator_of_mem hm, hfa]
        · rw [Set.indicator_of_notMem hm]
      · have hne : φ a ≠ c := fun hc => ha (hc ▸ h1 a hfa)
        rw [Set.indicator_of_notMem]
        exact hne
  rw [heq] at h
  exact h
theorem tsum_triple_divisors {c : ℕ → ℕ → ℂ} {W : ℕ → ℂ}
    (hc0 : ∀ a, c a 0 = 0) (hc0' : ∀ b, c 0 b = 0)
    (hs : Summable (fun p : ℕ × ℕ × ℕ => ‖c p.1 p.2.1‖ * ‖W ((p.2.2 + 1) * (p.1 * p.2.1))‖)) :
    ∑' M : ℕ, (∑ d ∈ M.divisors, ∑ n ∈ d.divisors, c (d / n) n) * W M
      = ∑' m₁ : ℕ, ∑' n : ℕ, c m₁ n * ∑' i : ℕ, W ((i + 1) * (m₁ * n)) := by
  set f : ℕ × ℕ × ℕ → ℂ := fun p => c p.1 p.2.1 * W ((p.2.2 + 1) * (p.1 * p.2.1)) with hf_def
  have hf : Summable f := by
    apply Summable.of_norm
    refine hs.congr (fun p => ?_)
    rw [hf_def, norm_mul]
  set g : ℕ → ℂ := fun d => ∑ n ∈ d.divisors, c (d / n) n with hg_def
  have h1 : HasSum (fun q : ℕ × ℕ => g q.1 * W ((q.2 + 1) * q.1)) (∑' p, f p) := by
    have h := hasSum_fiber_finset hf (fun p : ℕ × ℕ × ℕ => (p.1 * p.2.1, p.2.2))
      (fun q => q.1.divisors.image (fun n => (q.1 / n, n, q.2)))
      (by
        rintro ⟨a, n, i⟩ hne
        have hcne : c a n ≠ 0 := fun h0 => hne (by rw [hf_def]; simp only [h0, zero_mul])
        have ha : a ≠ 0 := fun h0 => hcne (by rw [h0]; exact hc0' n)
        have hn : n ≠ 0 := fun h0 => hcne (by rw [h0]; exact hc0 a)
        rw [Finset.mem_image]
        refine ⟨n, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          exact ⟨Dvd.intro_left a rfl, Nat.mul_ne_zero ha hn⟩
        · simp only [Prod.mk.injEq, and_true]
          exact Nat.mul_div_cancel a (Nat.pos_of_ne_zero hn))
      (by
        rintro ⟨d, i⟩ p hp
        rw [Finset.mem_image] at hp
        obtain ⟨n, hn, rfl⟩ := hp
        rw [Nat.mem_divisors] at hn
        simp only [Prod.mk.injEq, and_true]
        exact Nat.div_mul_cancel hn.1)
    have heq : (fun q : ℕ × ℕ => ∑ a ∈ q.1.divisors.image (fun n => (q.1 / n, n, q.2)), f a)
        = fun q : ℕ × ℕ => g q.1 * W ((q.2 + 1) * q.1) := by
      funext q
      obtain ⟨d, i⟩ := q
      rw [Finset.sum_image (by
        intro x _ y _ hxy
        simp only [Prod.mk.injEq, and_true] at hxy
        exact hxy.2)]
      rw [hg_def, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.mem_divisors] at hn
      rw [hf_def]
      simp only
      rw [Nat.div_mul_cancel hn.1]
    rw [heq] at h
    exact h
  have h2 : HasSum (fun M : ℕ => (∑ d ∈ M.divisors, g d) * W M)
      (∑' q : ℕ × ℕ, g q.1 * W ((q.2 + 1) * q.1)) := by
    have hg0 : g 0 = 0 := by rw [hg_def]; simp
    have h := hasSum_fiber_finset h1.summable (fun q : ℕ × ℕ => (q.2 + 1) * q.1)
      (fun M => M.divisors.image (fun d => (d, M / d - 1)))
      (by
        rintro ⟨d, i⟩ hne
        have hd : d ≠ 0 := by
          intro h0
          apply hne
          simp only [h0, hg0, zero_mul]
        rw [Finset.mem_image]
        refine ⟨d, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          exact ⟨Dvd.intro_left (i + 1) rfl, Nat.mul_ne_zero (Nat.succ_ne_zero i) hd⟩
        · simp only [Prod.mk.injEq, true_and]
          rw [Nat.mul_div_cancel (i + 1) (Nat.pos_of_ne_zero hd)]
          omega)
      (by
        intro M q hq
        rw [Finset.mem_image] at hq
        obtain ⟨d, hd, rfl⟩ := hq
        rw [Nat.mem_divisors] at hd
        have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hd.2 (by
          obtain ⟨e, he⟩ := hd.1
          rw [he, h0, zero_mul]))
        have hpos : 0 < M / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hdpos
        simp only
        rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hd.1])
    have heq : (fun M : ℕ => ∑ a ∈ M.divisors.image (fun d => (d, M / d - 1)),
          g a.1 * W ((a.2 + 1) * a.1))
        = fun M : ℕ => (∑ d ∈ M.divisors, g d) * W M := by
      funext M
      rw [Finset.sum_image (by
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact hxy.1)]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hd.2 (by
        obtain ⟨e, he⟩ := hd.1
        rw [he, h0, zero_mul]))
      have hpos : 0 < M / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hdpos
      simp only
      rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hd.1]
    rw [heq] at h
    exact h
  have hL : ∑' M : ℕ, (∑ d ∈ M.divisors, ∑ n ∈ d.divisors, c (d / n) n) * W M = ∑' p, f p := by
    rw [← h1.tsum_eq, ← h2.tsum_eq]
  rw [hL, hf.tsum_prod]
  apply tsum_congr
  intro m₁
  rw [(hf.prod_factor m₁).tsum_prod]
  apply tsum_congr
  intro n
  rw [hf_def]
  simp only
  rw [tsum_mul_left]
theorem summable_int_one_add_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => 1 / (1 + a * |(j : ℝ)|) ^ 2) := by
  have hs : Summable (fun j : ℤ => (if j = 0 then (1 : ℝ) else 0)
      + (a ^ 2)⁻¹ * |(j : ℝ)| ^ (-(2 : ℝ))) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable.add
      ((Real.summable_abs_int_rpow (by norm_num)).mul_left _)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hs
  by_cases hj : j = 0
  · subst hj; simp
  · rw [if_neg hj, zero_add]
    have hj' : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
    rw [Real.rpow_neg hj'.le, Real.rpow_two, ← mul_inv, ← mul_pow, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
theorem tsum_major_int {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a →
    Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) ∧
    ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ C * a ^ (-(1 + ε)) := by
  have hs0 : Summable (fun j : ℤ => |(j : ℝ)| ^ (-(1 + ε))) :=
    Real.summable_abs_int_rpow (by linarith)
  refine ⟨∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)), tsum_nonneg (fun j => by positivity), fun a ha => ?_⟩
  have hb : ∀ j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := by
    intro j
    by_cases hj : j = 0
    · rw [if_pos hj]; positivity
    · rw [if_neg hj]
      have hj' : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
      have ht : 0 < |(j : ℝ)| * a := mul_pos hj' ha
      rw [← Real.mul_rpow hj'.le ha.le]
      calc (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ) ≤ (1 + |(j : ℝ)| * a) ^ (-(1 + ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (|(j : ℝ)| * a) ^ (-(1 + ε)) :=
            Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  have hn : ∀ j : ℤ, 0 ≤ (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ)) := by
    intro j
    split_ifs
    · exact le_rfl
    · positivity
  have hs1 : Summable (fun j : ℤ => |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε))) := hs0.mul_right _
  have hsum := Summable.of_nonneg_of_le hn hb hs1
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, (if j = 0 then (0 : ℝ) else (1 + |(j : ℝ)| * a) ^ (-(3 / 2) : ℝ))
      ≤ ∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε)) * a ^ (-(1 + ε)) := hsum.tsum_le_tsum hb hs1
    _ = (∑' j : ℤ, |(j : ℝ)| ^ (-(1 + ε))) * a ^ (-(1 + ε)) := tsum_mul_right
theorem summable_log_sq' {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ => Real.log m * (1 + Real.log m) * (m : ℝ) ^ (-(1 + ε))) := by
  have hs : Summable (fun m : ℕ => (4 / ε * (1 + 4 / ε)) * (m : ℝ) ^ (-(1 + ε / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hs
  · have := Real.log_natCast_nonneg m
    positivity
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.log_zero, zero_mul, zero_mul]
      positivity
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hm0 : (0 : ℝ) < m := by linarith
      have hl : Real.log m ≤ (m : ℝ) ^ (ε / 4) / (ε / 4) :=
        Real.log_le_rpow_div hm0.le (by positivity)
      have hp1 : 1 ≤ (m : ℝ) ^ (ε / 4) := Real.one_le_rpow hm1 (by positivity)
      have hl0 := Real.log_natCast_nonneg m
      have h1 : Real.log m ≤ 4 / ε * (m : ℝ) ^ (ε / 4) := by
        calc Real.log m ≤ (m : ℝ) ^ (ε / 4) / (ε / 4) := hl
          _ = 4 / ε * (m : ℝ) ^ (ε / 4) := by field_simp
      have h2 : 1 + Real.log m ≤ (1 + 4 / ε) * (m : ℝ) ^ (ε / 4) := by
        have : (1 + 4 / ε) * (m : ℝ) ^ (ε / 4)
            = (m : ℝ) ^ (ε / 4) + 4 / ε * (m : ℝ) ^ (ε / 4) := by ring
        linarith
      have h3 : Real.log m * (1 + Real.log m) ≤ (4 / ε * (1 + 4 / ε)) * (m : ℝ) ^ (ε / 2) := by
        calc Real.log m * (1 + Real.log m)
            ≤ (4 / ε * (m : ℝ) ^ (ε / 4)) * ((1 + 4 / ε) * (m : ℝ) ^ (ε / 4)) :=
              mul_le_mul h1 h2 (by linarith) (by positivity)
          _ = (4 / ε * (1 + 4 / ε)) * ((m : ℝ) ^ (ε / 4) * (m : ℝ) ^ (ε / 4)) := by ring
          _ = (4 / ε * (1 + 4 / ε)) * (m : ℝ) ^ (ε / 2) := by
              rw [← Real.rpow_add hm0]
              congr 2
              ring
      calc Real.log m * (1 + Real.log m) * (m : ℝ) ^ (-(1 + ε))
          ≤ (4 / ε * (1 + 4 / ε)) * (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 + ε)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (4 / ε * (1 + 4 / ε)) * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 + ε))) := by ring
        _ = (4 / ε * (1 + 4 / ε)) * (m : ℝ) ^ (-(1 + ε / 2)) := by
            rw [← Real.rpow_add hm0]
            congr 2
            ring
theorem summable_vonMangoldt_log' {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_log_sq' hε)
  · have h1 := Real.log_natCast_nonneg n
    have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    positivity
  · have h1 := Real.log_natCast_nonneg n
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by linarith))
      (by positivity)
theorem tsum_int_ne_zero {g : ℤ → ℂ} (hsum : Summable (fun j : ℤ => if j = 0 then 0 else g j)) :
    ∑' j : ℤ, (if j = 0 then 0 else g j)
      = ∑' i : ℕ, (g ((i + 1 : ℕ) : ℤ) + g (-((i : ℤ) + 1))) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℂ, f = fun j : ℤ => if j = 0 then 0 else g j := ⟨_, rfl⟩
  rw [← hf] at hsum ⊢
  have hinj1 : Function.Injective (fun i : ℕ => (i : ℤ)) := Nat.cast_injective
  have hinj2 : Function.Injective (fun i : ℕ => -((i : ℤ) + 1)) := by
    intro a b hab
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at hab
    exact hab
  have hs1 : Summable (fun i : ℕ => f (i : ℤ)) := hsum.comp_injective hinj1
  have hs2 : Summable (fun i : ℕ => f (-((i : ℤ) + 1))) := hsum.comp_injective hinj2
  have hs1' : Summable (fun i : ℕ => f ((i + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hs1
  have h0 : f ((0 : ℕ) : ℤ) = 0 := by rw [hf]; simp
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add, h0, zero_add,
    ← hs1'.tsum_add hs2]
  apply tsum_congr
  intro i
  have hne1 : ((i + 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero i
  have hne2 : -((i : ℤ) + 1) ≠ 0 := by
    have : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    omega
  rw [hf]
  simp only
  rw [if_neg hne1, if_neg hne2]
theorem abs_log_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  have h3 := inv_pos.mpr hx
  rw [abs_le]
  constructor <;> linarith
theorem Aof_pos {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    0 < Aof k₁ k₂ m₁ n := by
  unfold Aof
  have h1 : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have h2 : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have h3 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  positivity
theorem log_Aof {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    Real.log (Aof k₁ k₂ m₁ n)
      = Real.log n + Real.log m₁ + Real.log k₁ - Real.log k₂ := by
  unfold Aof
  have h1 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
  have h2 : (k₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
  have h3 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₁ ≠ 0)
  have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Real.log_div (by positivity) h2, Real.log_mul (by positivity) h1, Real.log_mul h4 h3]
theorem abs_log_Aof_le {T : ℝ} {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₁T : (k₁ : ℝ) ≤ T)
    (hk₂ : 1 ≤ k₂) (hk₂T : (k₂ : ℝ) ≤ T) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    |Real.log (Aof k₁ k₂ m₁ n)| ≤ Real.log m₁ + Real.log n + Real.log T := by
  rw [log_Aof hk₁ hk₂ hm₁ hn]
  have h1 : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have h2 : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have a1 := Real.log_natCast_nonneg k₁
  have a2 := Real.log_natCast_nonneg k₂
  have a3 := Real.log_natCast_nonneg m₁
  have a4 := Real.log_natCast_nonneg n
  have b1 : Real.log k₁ ≤ Real.log T := Real.log_le_log h1 hk₁T
  have b2 : Real.log k₂ ≤ Real.log T := Real.log_le_log h2 hk₂T
  rw [abs_le]
  constructor <;> linarith
theorem norm_wtwo_le (w : Weight) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T x : ℝ,
    ‖wtwo w.h T x‖ ≤ C / (1 + |2 * π * x / T|) ^ N := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' N
  refine ⟨2 * C, by positivity, fun T x => ?_⟩
  unfold wtwo
  have h1 := hC (-(2 * π * x / T))
  have h2 := hC (2 * π * x / T)
  rw [abs_neg] at h1
  calc ‖e (-x) * (w.h (-(2 * π * x / T)) : ℂ) + e x * (w.h (2 * π * x / T) : ℂ)‖
      ≤ ‖e (-x) * (w.h (-(2 * π * x / T)) : ℂ)‖ + ‖e x * (w.h (2 * π * x / T) : ℂ)‖ :=
        norm_add_le _ _
    _ = |w.h (-(2 * π * x / T))| + |w.h (2 * π * x / T)| := by
        rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ C / (1 + |2 * π * x / T|) ^ N + C / (1 + |2 * π * x / T|) ^ N := add_le_add h1 h2
    _ = 2 * C / (1 + |2 * π * x / T|) ^ N := by ring
theorem norm_tsum_int_sub_le {I L : ℤ → ℂ} {M : ℤ → ℝ} {v : ℂ} {c : ℝ}
    (hsI : Summable I) (hsL : Summable (fun j : ℤ => if j = 0 then 0 else L j))
    (hM : Summable (fun j : ℤ => if j = 0 then (0 : ℝ) else M j))
    (hb : ∀ j : ℤ, j ≠ 0 → ‖v * I j - L j‖ ≤ c * M j) :
    ‖v * (∑' j : ℤ, if j = 0 then 0 else I j) - ∑' j : ℤ, (if j = 0 then 0 else L j)‖
      ≤ c * ∑' j : ℤ, (if j = 0 then (0 : ℝ) else M j) := by
  have hsI' : Summable (fun j : ℤ => if j = 0 then 0 else I j) := by
    refine Summable.of_norm_bounded hsI.norm (fun j => ?_)
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · exact le_rfl
  rw [← tsum_mul_left, ← (hsI'.mul_left v).tsum_sub hsL, ← tsum_mul_left]
  have hbd : ∀ j : ℤ, ‖v * (if j = 0 then 0 else I j) - (if j = 0 then 0 else L j)‖
      ≤ c * (if j = 0 then (0 : ℝ) else M j) := by
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · rw [if_neg hj, if_neg hj, if_neg hj]
      exact hb j hj
  have hMc := hM.mul_left c
  have hn : Summable (fun j : ℤ =>
      ‖v * (if j = 0 then 0 else I j) - (if j = 0 then 0 else L j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hMc
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hbd hMc)
theorem tsum_sub_rearrange {s : Finset ℕ} {α β : ℕ → ℂ} {P Q : ℕ → ℕ → ℂ}
    (hα : ∀ m, m ∉ s → α m = 0)
    (hP : ∀ m, Summable (fun n => α m * P m n))
    (hD : Summable (fun p : ℕ × ℕ => α p.1 * P p.1 p.2 - β p.1 * Q p.1 p.2)) :
    (∑ m ∈ s, α m * ∑' n, P m n) - ∑' m, β m * ∑' n, Q m n
      = ∑' p : ℕ × ℕ, (α p.1 * P p.1 p.2 - β p.1 * Q p.1 p.2) := by
  have hQ : ∀ m, Summable (fun n => β m * Q m n) := by
    intro m
    have h := (hP m).sub (hD.prod_factor m)
    refine h.congr (fun n => ?_)
    ring
  have hinner : ∀ m, ∑' n, (α m * P m n - β m * Q m n)
      = α m * ∑' n, P m n - β m * ∑' n, Q m n := by
    intro m
    rw [(hP m).tsum_sub (hQ m), tsum_mul_left, tsum_mul_left]
  have ha : Summable (fun m => α m * ∑' n, P m n) :=
    summable_of_ne_finset_zero (s := s) (fun m hm => by rw [hα m hm, zero_mul])
  have hab : Summable (fun m => α m * ∑' n, P m n - β m * ∑' n, Q m n) := by
    refine hD.prod.congr (fun m => ?_)
    exact hinner m
  have hb : Summable (fun m => β m * ∑' n, Q m n) := by
    refine (ha.sub hab).congr (fun m => ?_)
    ring
  have hfin : ∑' m, α m * ∑' n, P m n = ∑ m ∈ s, α m * ∑' n, P m n :=
    tsum_eq_sum (s := s) (fun m hm => by rw [hα m hm, zero_mul])
  calc (∑ m ∈ s, α m * ∑' n, P m n) - ∑' m, β m * ∑' n, Q m n
      = ∑' m, α m * ∑' n, P m n - ∑' m, β m * ∑' n, Q m n := by rw [hfin]
    _ = ∑' m, (α m * ∑' n, P m n - β m * ∑' n, Q m n) := (ha.tsum_sub hb).symm
    _ = ∑' m, ∑' n, (α m * P m n - β m * Q m n) := tsum_congr (fun m => (hinner m).symm)
    _ = ∑' p : ℕ × ℕ, (α p.1 * P p.1 p.2 - β p.1 * Q p.1 p.2) := hD.tsum_prod.symm
theorem far_pow_le {θ : ℝ} (hθ' : θ < 1 / 2) {N : ℕ} (hN : 3 / 2 + 1 / (1 - 2 * θ) ≤ (N : ℝ))
    {T D Ξ : ℝ} (hT : 1 ≤ T) (hD : 1 ≤ D) (hDΞ : D ≤ Ξ) (hΞ : T ^ (1 / 2 - θ) ≤ Ξ) :
    1 / Ξ ^ N ≤ T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hΞ0 : 0 < Ξ := by linarith
  have hT0 : 0 < T := by linarith
  have hpos : 0 < 1 - 2 * θ := by linarith
  have hinv : 0 < 1 / (1 - 2 * θ) := by positivity
  have hN0 : 0 ≤ (N : ℝ) - 3 / 2 := by linarith
  have hN' : 1 ≤ ((N : ℝ) - 3 / 2) * (1 - 2 * θ) := by
    have h2 : 1 / (1 - 2 * θ) ≤ (N : ℝ) - 3 / 2 := by linarith
    rwa [div_le_iff₀ hpos] at h2
  have e1 : 1 / Ξ ^ N = Ξ ^ (-(3 / 2) : ℝ) * Ξ ^ (-((N : ℝ) - 3 / 2)) := by
    rw [← Real.rpow_add hΞ0, ← Real.rpow_natCast, one_div, ← Real.rpow_neg hΞ0.le]
    congr 1
    ring
  rw [e1, mul_comm (T ^ (-(1 / 2) : ℝ))]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hD0 hDΞ (by norm_num)) ?_ (by positivity)
    (by positivity)
  calc Ξ ^ (-((N : ℝ) - 3 / 2)) ≤ (T ^ (1 / 2 - θ)) ^ (-((N : ℝ) - 3 / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hΞ (by linarith)
    _ = T ^ ((1 / 2 - θ) * (-((N : ℝ) - 3 / 2))) := by rw [← Real.rpow_mul hT0.le]
    _ ≤ T ^ (-(1 / 2) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hT
        have : (1 / 2 - θ) * (-((N : ℝ) - 3 / 2)) = -(((N : ℝ) - 3 / 2) * (1 - 2 * θ)) / 2 := by
          ring
        rw [this]
        linarith
theorem norm_ksum_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {F : ℕ → ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T, ‖F k₁ k₂‖ ≤ M / k₁) :
    ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * F k₁ k₂‖
      ≤ (1 + θ * Real.log T) * T ^ θ * M := by
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT.le
  have hsum0 : 0 ≤ ∑ k₂ ∈ Krange θ T, |bcoef θ T k₂| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * F k₁ k₂‖
      ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (|bcoef θ T k₁| / k₁) * (|bcoef θ T k₂| * M) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |bcoef θ T k₁| * |bcoef θ T k₂| * ‖F k₁ k₂‖
            ≤ |bcoef θ T k₁| * |bcoef θ T k₂| * (M / k₁) :=
              mul_le_mul_of_nonneg_left (hF k₁ hk₁ k₂ hk₂) (by positivity)
          _ = (|bcoef θ T k₁| / k₁) * (|bcoef θ T k₂| * M) := by ring
    _ = (∑ k₁ ∈ Krange θ T, |bcoef θ T k₁| / k₁)
          * ((∑ k₂ ∈ Krange θ T, |bcoef θ T k₂|) * M) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k₁ _
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ ≤ (1 + θ * Real.log T) * (T ^ θ * M) :=
        mul_le_mul (sum_abs_bcoef_div_le hθ hT)
          (mul_le_mul_of_nonneg_right (sum_abs_bcoef_le hθ hT) hM)
          (mul_nonneg hsum0 hM) (by positivity)
    _ = (1 + θ * Real.log T) * T ^ θ * M := by ring
end BHB.Red.Lin2Aux
end
end Src_BHB_Red_Lin2Aux1
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
