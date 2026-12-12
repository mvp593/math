/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part53
section Src_Distinct67_WPF_SoundCode
open Finset
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
abbrev K24 := Fin 28 →₀ ℕ
noncomputable def kd (n : ℕ) : K24 := Finsupp.equivFunOnFinite.symm fun i => dg 257 n i
@[simp] theorem kd_apply (n : ℕ) (i : Fin 28) : kd n i = dg 257 n i := rfl
def enc (K : K24) : ℕ := ∑ i : Fin 28, K i * 257 ^ (i : ℕ)
noncomputable def dp (n : ℕ) : Sym2 K24 := s(kd (n % PM), kd (n / PM))
def Small (d n : ℕ) : Prop := n < 257 ^ 28 ∧ ∀ i : Fin 28, kd n i ≤ d
instance (d n : ℕ) : Decidable (Small d n) :=
  decidable_of_iff (n < 257 ^ 28 ∧ ∀ i : Fin 28, dg 257 n i ≤ d) Iff.rfl
theorem enc_eq_range (K : K24) :
    enc K = ∑ i ∈ range 28, (if h : i < 28 then K ⟨i, h⟩ else 0) * 257 ^ i := by
  unfold enc
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
theorem kd_enc (K : K24) (hK : ∀ i, K i < 257) : kd (enc K) = K := by
  ext i
  rw [kd_apply, enc_eq_range, dg_sum (by norm_num) _ 28 i i.2]
  · rw [dif_pos i.2]
  · intro j hj; rw [dif_pos hj]; exact hK _
theorem enc_lt (K : K24) (hK : ∀ i, K i < 257) : enc K < 257 ^ 28 := by
  rw [enc_eq_range]
  refine sum_digits_lt (by norm_num) _ 28 fun j hj => ?_
  rw [dif_pos hj]; exact hK _
theorem enc_kd {n : ℕ} (hn : n < 257 ^ 28) : enc (kd n) = n := by
  rw [enc_eq_range]
  conv_rhs => rw [eq_sum_dg (by norm_num) 28 n hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos (mem_range.mp hi), kd_apply]
theorem kd_lt (n : ℕ) (i : Fin 28) : kd n i < 257 := by
  rw [kd_apply]; exact Nat.mod_lt _ (by norm_num)
theorem enc_add (K K' : K24) : enc (K + K') = enc K + enc K' := by
  unfold enc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, add_mul]
theorem kd_injOn {n n' : ℕ} (hn : n < 257 ^ 28) (hn' : n' < 257 ^ 28) (h : kd n = kd n') : n = n' := by
  rw [← enc_kd hn, ← enc_kd hn', h]
theorem kd_add {d d' a b : ℕ} (ha : Small d a) (hb : Small d' b) (hd : d + d' < 257) :
    kd (a + b) = kd a + kd b ∧ Small (d + d') (a + b) := by
  have hK : ∀ i, (kd a + kd b) i < 257 := fun i => by
    rw [Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega
  have e : a + b = enc (kd a + kd b) := by rw [enc_add, enc_kd ha.1, enc_kd hb.1]
  have h1 : kd (a + b) = kd a + kd b := by rw [e, kd_enc _ hK]
  refine ⟨h1, ?_, fun i => ?_⟩
  · rw [e]; exact enc_lt _ hK
  · rw [h1, Finsupp.add_apply]; have := ha.2 i; have := hb.2 i; omega
theorem Small.mono {d d' n : ℕ} (h : Small d n) (hd : d ≤ d') : Small d' n :=
  ⟨h.1, fun i => (h.2 i).trans hd⟩
theorem small_zero (d : ℕ) : Small d 0 := ⟨by norm_num, fun i => by simp [dg]⟩
theorem pow24_lt_PM : 257 ^ 28 < PM := by unfold PM; norm_num
theorem pc_eq (a c : ℕ) : pc a c = if a ≤ c then c + a * PM else a + c * PM := by
  unfold pc
  by_cases h : a ≤ c
  · rw [if_pos h, show Nat.ble a c = true from Nat.ble_eq.mpr h, cond_true, Nat.add_eq, Nat.mul_eq]
  · rw [if_neg h, show Nat.ble a c = false from by
      rcases h' : Nat.ble a c with _ | _
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h, cond_false, Nat.add_eq, Nat.mul_eq]
theorem pc_comm (a c : ℕ) : pc a c = pc c a := by
  rw [pc_eq, pc_eq]
  by_cases h : a ≤ c
  · by_cases h' : c ≤ a
    · have : a = c := le_antisymm h h'; subst this; rfl
    · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos (not_le.mp h).le]
theorem pc_mod_div {a c : ℕ} (ha : a < PM) (hc : c < PM) :
    (pc a c % PM = max a c ∧ pc a c / PM = min a c) := by
  have hP : 0 < PM := lt_of_le_of_lt (Nat.zero_le _) ha
  rw [pc_eq]
  by_cases h : a ≤ c
  · rw [if_pos h, max_eq_right h, min_eq_left h]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hc, zero_add]
  · rw [if_neg h, max_eq_left (by omega), min_eq_right (by omega)]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, zero_add]
theorem dp_pc {a c : ℕ} (ha : a < PM) (hc : c < PM) : dp (pc a c) = s(kd a, kd c) := by
  unfold dp
  obtain ⟨h1, h2⟩ := pc_mod_div ha hc
  rw [h1, h2]
  by_cases h : a ≤ c
  · rw [max_eq_right h, min_eq_left h, Sym2.eq_swap]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]
theorem pc_mod_add_div {a c : ℕ} (ha : a < PM) (hc : c < PM) : pc a c / PM + pc a c % PM = a + c := by
  obtain ⟨h1, h2⟩ := pc_mod_div ha hc
  rw [h1, h2]; omega
def PSmall (d n : ℕ) : Prop := ∃ a c, Small d a ∧ Small d c ∧ n = pc a c
theorem Small.lt_PM {d n : ℕ} (h : Small d n) : n < PM := h.1.trans pow24_lt_PM
theorem dp_injOn {d d' n n' : ℕ} (hn : PSmall d n) (hn' : PSmall d' n') (h : dp n = dp n') : n = n' := by
  obtain ⟨a, c, ha, hc, rfl⟩ := hn
  obtain ⟨a', c', ha', hc', rfl⟩ := hn'
  rw [dp_pc ha.lt_PM hc.lt_PM, dp_pc ha'.lt_PM hc'.lt_PM] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [kd_injOn ha.1 ha'.1 h1, kd_injOn hc.1 hc'.1 h2]
  · rw [kd_injOn ha.1 hc'.1 h1, kd_injOn hc.1 ha'.1 h2, pc_comm]
def lenTab : List ℕ := [10, 10, 10, 10, 10, 10, 10, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20]
theorem lenTab_length : lenTab.length = 28 := rfl
def flen16 (i : Fin 28) : ℕ := lenTab.get ⟨i, by rw [lenTab_length]; exact i.2⟩
theorem len16_gen (ls : List ℕ) : ∀ x : ℕ,
    (List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun l _ ih x => Nat.add (Nat.mul (Nat.mod x 257) l) (ih (Nat.div x 257))) ls) x =
      ∑ i ∈ range ls.length, dg 257 x i * ls.getD i 0 := by
  induction ls with
  | nil => intro x; simp
  | cons l ls ih =>
    intro x
    show x % 257 * l + _ = _
    rw [show Nat.div x 257 = x / 257 from rfl, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, dg, pow_zero, Nat.div_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (257 ^ i)]
theorem len16_eq (n : ℕ) : len16 n = ∑ i : Fin 28, kd n i * flen16 i := by
  refine (len16_gen lenTab n).trans ?_
  rw [lenTab_length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kd_apply, flen16, List.getD_eq_getElem _ _ (by rw [lenTab_length]; exact i.2)]
  rfl
end Distinct67.WPF
end Src_Distinct67_WPF_SoundCode
section Src_Distinct67_WPF_SoundRow
open Finset
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
abbrev BF : ℕ := 2 ^ 78
def fint (A k : ℕ) : ℤ := (dg BF A k : ℤ) - 2 ^ 33
def zint (n A A' : ℕ) : ℤ := ∑ k ∈ range n, fint A k * fint A' k
theorem zint_comm (n A A' : ℕ) : zint n A A' = zint n A' A := by
  unfold zint; exact sum_congr rfl fun k _ => mul_comm _ _
theorem wF_eq : wF = 78 := rfl
theorem offF_eq : offF = 2 ^ 33 := by unfold offF; norm_num
theorem OZ_eq : OZ = 2 ^ 76 := by unfold OZ; norm_num
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem shiftLeft_one (w : ℕ) : Nat.shiftLeft 1 w = 2 ^ w := by
  rw [shl_eq, one_mul]
theorem rev_state (w x : ℕ) : ∀ j : ℕ,
    (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) =
      (x / (2 ^ w) ^ j, ∑ k ∈ range j, dg (2 ^ w) x k * (2 ^ w) ^ (j - 1 - k))
  | 0 => by simp
  | j + 1 => by
    show revStep w (Nat.rec (motive := fun _ => ℕ × ℕ) (x, 0) (fun _ p => revStep w p) j) = _
    rw [rev_state w x j]
    unfold revStep
    simp only [shr_eq, shl_eq, shiftLeft_one, nmod, Nat.add_eq]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · dsimp only
      rw [sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp [dg]
theorem rev_eq (w n x : ℕ) : rev w n x = ∑ k ∈ range n, dg (2 ^ w) x k * (2 ^ w) ^ (n - 1 - k) := by
  unfold rev
  rw [rev_state]
theorem ones_eq (w : ℕ) : ∀ n, ones w n = ∑ k ∈ range n, (2 ^ w) ^ k
  | 0 => rfl
  | n + 1 => by
    show Nat.add 1 (Nat.shiftLeft (ones w n) w) = _
    rw [ones_eq w n, shl_eq, sum_range_succ', pow_zero, sum_mul, Nat.add_eq, add_comm]
    simp only [pow_succ]
theorem dg_land (A M k : ℕ) : dg BF (A &&& M) k = dg BF A k &&& dg BF M k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dg, BF, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_land]
  cases decide (j < 78) <;> simp
theorem lt_of_land_mask {x : ℕ} (hx : x < 2 ^ 78) (h : x &&& (2 ^ 78 - 2 ^ 34) = 0) : x < 2 ^ 34 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj' : j < 78
  · have hm : (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by
      have : ∀ j : Fin 78, 34 ≤ (j : ℕ) → (2 ^ 78 - 2 ^ 34 : ℕ).testBit j = true := by decide
      exact this ⟨j, hj'⟩ hj
    have := congrArg (fun y => y.testBit j) h
    simp only [Nat.testBit_land, hm, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem rowOK_digits {n A : ℕ} (h : rowOK n A = true) : A < BF ^ n ∧ ∀ k < n, dg BF A k < 2 ^ 34 := by
  unfold rowOK at h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, shiftLeft_one, wF_eq, shiftLeft_one, shiftLeft_one] at h
  obtain ⟨h1, h2⟩ := h
  have hA : A < BF ^ n := by rw [BF, ← pow_mul]; exact h1
  refine ⟨hA, fun k hk => ?_⟩
  have hM : dg BF (ones 78 n * (2 ^ 78 - 2 ^ 34)) k = 2 ^ 78 - 2 ^ 34 := by
    have e : ones 78 n * (2 ^ 78 - 2 ^ 34) = ∑ i ∈ range n, (fun _ => 2 ^ 78 - 2 ^ 34) i * BF ^ i := by
      rw [ones_eq, sum_mul]; exact sum_congr rfl fun i _ => mul_comm _ _
    rw [e]; exact dg_sum (by norm_num) _ n k hk (fun _ _ => by norm_num)
  have h3 := dg_land A (ones 78 n * (2 ^ 78 - 2 ^ 34)) k
  have h2' : A &&& (ones 78 n * (2 ^ 78 - 2 ^ 34)) = 0 := h2
  rw [h2', hM] at h3
  simp only [dg, Nat.zero_div, Nat.zero_mod] at h3
  exact lt_of_land_mask (Nat.mod_lt _ (by norm_num)) h3.symm
theorem fint_abs_le {n A : ℕ} (h : rowOK n A = true) {k : ℕ} (hk : k < n) : |fint A k| ≤ 2 ^ 33 := by
  have := (rowOK_digits h).2 k hk
  unfold fint
  rw [abs_le]
  constructor <;> push_cast <;> omega
theorem zint_abs_le {n A A' : ℕ} (h : rowOK n A = true) (h' : rowOK n A' = true) :
    |zint n A A'| ≤ n * 2 ^ 66 := by
  unfold zint
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range n, |fint A k * fint A' k| ≤ ∑ _k ∈ range n, (2 ^ 66 : ℤ) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        rw [abs_mul, show (2 ^ 66 : ℤ) = 2 ^ 33 * 2 ^ 33 by norm_num]
        exact mul_le_mul (fint_abs_le h hk) (fint_abs_le h' hk) (abs_nonneg _) (by norm_num)
    _ = n * 2 ^ 66 := by simp
theorem bconst_SH (n : ℕ) : (bconst n).SH = 78 * (n - 1) := rfl
theorem bconst_MW (n : ℕ) : (bconst n).MW = BF := by show Nat.shiftLeft 1 wF = _; rw [shiftLeft_one]; rfl
theorem bconst_C1 (n : ℕ) : (bconst n).C1 = n * 2 ^ 66 + 2 ^ 76 := by
  show Nat.add (Nat.mul n (Nat.mul offF offF)) OZ = _
  rw [Nat.add_eq, Nat.mul_eq, Nat.mul_eq, offF_eq, OZ_eq]; ring
theorem bconst_ON (n : ℕ) : (bconst n).ON = ∑ k ∈ range n, BF ^ k := ones_eq 78 n
theorem bconst_n (n : ℕ) : (bconst n).n = n := rfl
theorem shift_mod_eq_dg (n x : ℕ) (hn : 1 ≤ n) : Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = dg BF x (n - 1) := by
  rw [show Nat.mod (Nat.shiftRight x (78 * (n - 1))) BF = x >>> (78 * (n - 1)) % BF from rfl,
    Nat.shiftRight_eq_div_pow, dg, BF, pow_mul]
theorem digit_sum {n A : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) :
    dg BF (A * (bconst n).ON) (n - 1) = ∑ k ∈ range n, dg BF A k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  rw [bconst_ON]
  have e : (∑ k ∈ range n, BF ^ k) = ∑ k ∈ range n, 1 * BF ^ (n - 1 - k) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun k hk => by rw [one_mul]
  rw [e]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun _ => 1)]
  · simp
  · refine fun d _ => conv_lt (fun k => dg BF A k) (fun _ => 1) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
      (fun _ _ => by norm_num) ?_ d
    calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
      _ < BF := by norm_num
theorem digit_dot {n A A' : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true) (h' : rowOK n A' = true) :
    dg BF (A * rev wF n A') (n - 1) = ∑ k ∈ range n, dg BF A k * dg BF A' k := by
  obtain ⟨hA, hd⟩ := rowOK_digits h
  obtain ⟨-, hd'⟩ := rowOK_digits h'
  rw [rev_eq, wF_eq]
  conv_lhs => rw [eq_sum_dg (by norm_num) n A hA]
  rw [kron_dot (by norm_num) n (by omega) (fun k => dg BF A k) (fun k => dg BF A' k)]
  refine fun d _ => conv_lt (fun k => dg BF A k) (fun k => dg BF A' k) (M := 2 ^ 34) (fun i hi => (hd i hi).le)
    (fun i hi => (hd' i hi).le) ?_ d
  calc n * (2 ^ 34 * 2 ^ 34) ≤ 1000 * (2 ^ 34 * 2 ^ 34) := Nat.mul_le_mul_right _ hn2
    _ < BF := by norm_num
theorem zoff_eq {n A A' : ℕ} (pw pw' : List ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 1000) (h : rowOK n A = true)
    (h' : rowOK n A' = true) :
    ((zoff (bconst n) (prepRow (bconst n) A pw).A (prepRow (bconst n) A pw).dsO (prepRow (bconst n) A' pw').B
      (prepRow (bconst n) A' pw').dsO : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
  show ((Nat.sub (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul A (rev wF (bconst n).n A')) (bconst n).SH) (bconst n).MW)
    (bconst n).C1) (Nat.add (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A (bconst n).ON) (bconst n).SH)
      (bconst n).MW)) (Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A' (bconst n).ON) (bconst n).SH)
      (bconst n).MW))) : ℕ) : ℤ) = _
  rw [bconst_n, bconst_SH, bconst_MW, bconst_C1, shift_mod_eq_dg _ _ hn, shift_mod_eq_dg _ _ hn,
    shift_mod_eq_dg _ _ hn, show Nat.mul A (rev wF n A') = A * rev wF n A' from rfl,
    show Nat.mul A (bconst n).ON = A * (bconst n).ON from rfl,
    show Nat.mul A' (bconst n).ON = A' * (bconst n).ON from rfl,
    digit_dot hn hn2 h h', digit_sum hn hn2 h, digit_sum hn hn2 h', offF_eq]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  have key : ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
      ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) = zint n A A' + 2 ^ 76 := by
    unfold zint fint
    clear h h' hn hn2
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ] at ih ⊢
      push_cast at ih ⊢
      linear_combination ih
  have hz := zint_abs_le h h'
  have hpos : 0 ≤ zint n A A' + 2 ^ 76 := by
    have : (n : ℤ) * 2 ^ 66 ≤ 2 ^ 76 := by
      have : (n : ℤ) ≤ 1000 := by exact_mod_cast hn2
      nlinarith
    rw [abs_le] at hz; linarith [hz.1]
  have hle : 2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k ≤
      ∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) := by
    have : (0 : ℤ) ≤ ((∑ k ∈ range n, dg BF A k * dg BF A' k + (n * 2 ^ 66 + 2 ^ 76) : ℕ) : ℤ) -
        ((2 ^ 33 * ∑ k ∈ range n, dg BF A k + 2 ^ 33 * ∑ k ∈ range n, dg BF A' k : ℕ) : ℤ) := by
      rw [key]; exact hpos
    exact_mod_cast sub_nonneg.mp this
  rw [Nat.cast_sub hle, key]
end Distinct67.WPF
end Src_Distinct67_WPF_SoundRow
section Src_Distinct67_WPF_SoundMom
open Finset
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
section
variable {R : Type*} [CommRing R] (f : ℕ → R)
def sgn (a b : UTerm) : ℤ := cond (Bool.xor a.neg b.neg) (-1) 1
def tcode (a b : UTerm) : ℕ := pc (a.A + b.C) (a.C + b.A)
def Ent (u u' : List UTerm) : R := (u.map fun a => (u'.map fun b => ((sgn a b : ℤ) : R) * f (tcode a b)).sum).sum
theorem list_sum_comm {α β : Type*} (u : List α) (u' : List β) (F : α → β → R) :
    (u.map fun a => (u'.map fun b => F a b).sum).sum = (u'.map fun b => (u.map fun a => F a b).sum).sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
theorem sgn_comm (a b : UTerm) : sgn a b = sgn b a := by unfold sgn; rw [Bool.xor_comm]
theorem tcode_comm (a b : UTerm) : tcode a b = tcode b a := by
  unfold tcode; rw [pc_comm, Nat.add_comm a.C, Nat.add_comm a.A]
theorem Ent_comm (u u' : List UTerm) : Ent f u u' = Ent f u' u := by
  unfold Ent; rw [list_sum_comm]; simp only [sgn_comm, tcode_comm]
theorem itm_eq (mk t : ℕ) (a b : UTerm) : (itm mk t a b).1 = tcode a b := rfl
theorem itm_snd (mk t : ℕ) (a b : UTerm) : (itm mk t a b).2 =
    cond (Bool.xor a.neg b.neg) (Nat.sub (Nat.add OV (Nat.mul mk OZ)) (Nat.mul mk t))
      (Nat.sub (Nat.add OV (Nat.mul mk t)) (Nat.mul mk OZ)) := by
  unfold itm; rfl
theorem iv_itm {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV) (a b : UTerm) :
    iv (itm mk t a b) = sgn a b * (mk * z) := by
  unfold iv sgn
  rw [itm_snd]
  rw [abs_le] at hz
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h
  · rw [h, cond_true, cond_true]
    rw [show (OV.add (mk.mul OZ)).sub (mk.mul t) = OV + mk * OZ - mk * t from rfl]
    have h1 : mk * t ≤ OV + mk * OZ := by
      have : (mk : ℤ) * t ≤ OV + mk * OZ := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
  · rw [h, cond_false, cond_false]
    rw [show (OV.add (mk.mul t)).sub (mk.mul OZ) = OV + mk * t - mk * OZ from rfl]
    have h1 : mk * OZ ≤ OV + mk * t := by
      have : (mk : ℤ) * OZ ≤ OV + mk * t := by rw [ht]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; push_cast; rw [ht]; ring
theorem sgn_abs (a b : UTerm) : |sgn a b| = 1 := by
  unfold sgn
  rcases Bool.eq_false_or_eq_true (Bool.xor a.neg b.neg) with h | h <;> rw [h] <;> simp
theorem momItems_lf {mk t : ℕ} {z : ℤ} (ht : (t : ℤ) = z + OZ) (hz : |(mk : ℤ) * z| ≤ OV)
    (uX uY : List UTerm) (hX : uX.length ≤ 2) (hY : uY.length ≤ 2) (tail : List Item) :
    lf f (momItems mk t uX uY tail) = ((mk * z : ℤ) : R) * Ent f uX uY + lf f tail ∧
      mass (momItems mk t uX uY tail) ≤ 4 * (mk * z).natAbs + mass tail := by
  have hi := fun a b => iv_itm (a := a) (b := b) ht hz
  have hm : ∀ a b, (iv (itm mk t a b)).natAbs = (mk * z).natAbs := fun a b => by
    rw [hi, Int.natAbs_mul]; have := sgn_abs a b; rw [Int.abs_eq_natAbs] at this
    rw [show (sgn a b).natAbs = 1 by omega, one_mul]
  match uX, uY, hX, hY with
  | [], _, _, _ => simp [momItems, Ent]
  | [_], [], _, _ => simp [momItems, Ent]
  | [_, _], [], _, _ => simp [momItems, Ent]
  | [a], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: tail) ≤ _
      rw [mass_cons, hm]; omega
  | [a], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a2 b :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a2 b :: tail) ≤ _
      rw [mass_cons, mass_cons, hm, hm]; omega
  | [a, a2], [b, b2], _, _ =>
    refine ⟨?_, ?_⟩
    · show lf f (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) = _
      simp only [lf_cons, hi, itm_eq, Ent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · show mass (itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail) ≤ _
      rw [mass_cons, mass_cons, mass_cons, mass_cons, hm, hm, hm, hm]; omega
  | _ :: _ :: _ :: _, _, h, _ => simp at h
  | [_], _ :: _ :: _ :: _, _, h => simp at h
  | [_, _], _ :: _ :: _ :: _, _, h => simp at h
abbrev MRow := List UTerm × ℕ
noncomputable def mkPG (bc : BConst) (p : MRow) : PGroup := ⟨0, p.1, [prepRow bc p.2 [0]]⟩
def MRowOK (n : ℕ) (p : MRow) : Prop := rowOK n p.2 = true ∧ p.1.length ≤ 2
def pairT (n k : ℕ) (p q : MRow) : R := ((k * zint n p.2 q.2 : ℤ) : R) * Ent f p.1 q.1
def TL (n k : ℕ) (L : List MRow) : R := (L.map fun p => (L.map fun q => pairT f n k p q).sum).sum
theorem pairT_comm (n k : ℕ) (p q : MRow) : pairT f n k p q = pairT f n k q p := by
  unfold pairT; rw [zint_comm, Ent_comm]
theorem entry_bound {n k : ℕ} {p q : MRow} (hp : MRowOK n p) (hq : MRowOK n q) (mk : ℕ) (hmk : mk ≤ 2 * k) :
    |(mk : ℤ) * zint n p.2 q.2| ≤ 2 * k * (n * 2 ^ 66) := by
  rw [abs_mul, Nat.abs_cast]
  have := zint_abs_le hp.1 hq.1
  have h0 : (0 : ℤ) ≤ n * 2 ^ 66 := by positivity
  calc (mk : ℤ) * |zint n p.2 q.2| ≤ (2 * k : ℤ) * (n * 2 ^ 66) :=
        mul_le_mul (by exact_mod_cast hmk) this (abs_nonneg _) (by positivity)
    _ = 2 * k * (n * 2 ^ 66) := by ring
def G1 (n k : ℕ) : List MRow → R
  | [] => 0
  | p :: L => pairT f n k p p + (L.map fun q => 2 * pairT f n k p q).sum + G1 n k L
def Cr (n k : ℕ) (L L' : List MRow) : R := (L.map fun p => (L'.map fun q => 2 * pairT f n k p q).sum).sum
theorem G1_eq_TL (n k : ℕ) : ∀ L : List MRow, G1 f n k L = TL f n k L
  | [] => rfl
  | p :: L => by
    rw [G1, G1_eq_TL n k L]
    have h1 : TL f n k (p :: L) = pairT f n k p p + (L.map fun q => pairT f n k p q).sum +
        (L.map fun q => pairT f n k q p).sum + TL f n k L := by
      unfold TL; simp only [List.map_cons, List.sum_cons, List.sum_map_add]; ring
    have h2 : (L.map fun q => pairT f n k q p).sum = (L.map fun q => pairT f n k p q).sum := by
      congr 1; exact List.map_congr_left fun q _ => pairT_comm f n k q p
    have e2 : (L.map fun q => 2 * pairT f n k p q).sum =
        (L.map fun q => pairT f n k p q).sum + (L.map fun q => pairT f n k p q).sum := by
      rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
    rw [h1, h2, e2]; ring
theorem TL_append (n k : ℕ) (C R' : List MRow) :
    TL f n k (C ++ R') = TL f n k C + Cr f n k C R' + TL f n k R' := by
  unfold TL Cr
  simp only [List.map_append, List.sum_append, List.sum_map_add]
  have : (R'.map fun p => (C.map fun q => pairT f n k p q).sum).sum =
      (C.map fun q => (R'.map fun p => pairT f n k q p).sum).sum := by
    rw [list_sum_comm]; simp only [pairT_comm f n k]
  rw [this]
  have e2 : (C.map fun p => (R'.map fun q => 2 * pairT f n k p q).sum).sum =
      (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum +
        (C.map fun p => (R'.map fun q => pairT f n k p q).sum).sum := by
    rw [← List.sum_map_add]; congr 1; refine List.map_congr_left fun p _ => ?_
    rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun q _ => two_mul _
  rw [e2]; ring
variable {f}
theorem momRest_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (p : MRow) (hp : MRowOK n p) :
    ∀ (L : List MRow) (tail : List Item), (∀ q ∈ L, MRowOK n q) →
      lf f (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) =
        (L.map fun q => 2 * pairT f n k p q).sum + lf f tail ∧
      mass (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) ≤
        L.length * (8 * k * (n * 2 ^ 66)) + mass tail
  | [], tail, _ => by simp [momRest]
  | q :: L, tail, hL => by
    have hq := hL q List.mem_cons_self
    obtain ⟨h1, h2⟩ := momRest_lf hn hn2 hOV p hp L tail (fun q' h' => hL q' (List.mem_cons_of_mem _ h'))
    have e : momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0])
        ((q :: L).map (mkPG (bconst n))) tail =
      momItems (Nat.mul 2 k) (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) q.2 [0]).B (prepRow (bconst n) q.2 [0]).dsO) p.1 q.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n))) tail) := rfl
    have hb := entry_bound (k := k) hp hq (Nat.mul 2 k) (by rw [Nat.mul_eq])
    obtain ⟨h3, h4⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hq.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 q.1 hp.2 hq.2 _
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, List.map_cons, List.sum_cons, pairT, Nat.mul_eq]; push_cast; ring
    · refine h4.trans ?_
      rw [List.length_cons]
      have : (((Nat.mul 2 k : ℕ) : ℤ) * zint n p.2 q.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      nlinarith
theorem momGroups_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ)) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momGroups (bconst n) k (L.map (mkPG (bconst n)))) = G1 f n k L ∧
      mass (momGroups (bconst n) k (L.map (mkPG (bconst n)))) ≤ L.length ^ 2 * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momGroups, G1]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L, MRowOK n q := fun q h => hL q (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2⟩ := momGroups_lf hn hn2 hOV L hL'
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L
      (momGroups (bconst n) k (L.map (mkPG (bconst n)))) hL'
    have e : momGroups (bconst n) k ((p :: L).map (mkPG (bconst n))) =
      momItems k (zoff (bconst n) (prepRow (bconst n) p.2 [0]).A (prepRow (bconst n) p.2 [0]).dsO
        (prepRow (bconst n) p.2 [0]).B (prepRow (bconst n) p.2 [0]).dsO) p.1 p.1
        (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n))))) := rfl
    have hb := entry_bound (k := k) hp hp k (by omega)
    obtain ⟨h5, h6⟩ := momItems_lf f (by rw [zoff_eq [0] [0] hn hn2 hp.1 hp.1, OZ_eq]; push_cast; ring)
      (hb.trans hOV) p.1 p.1 hp.2 hp.2
      (momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L.map (mkPG (bconst n)))
          (momGroups (bconst n) k (L.map (mkPG (bconst n)))))
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h5, h3, h1, G1, pairT]; ring
    · refine h6.trans ?_
      have hz : ((k : ℤ) * zint n p.2 p.2).natAbs ≤ 2 * k * (n * 2 ^ 66) := by
        have := hb; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      rw [List.length_cons]
      have e0 : 4 * (2 * k * (n * 2 ^ 66)) = 8 * k * (n * 2 ^ 66) := by ring
      generalize hMb : 8 * k * (n * 2 ^ 66) = Mb at h2 h4 e0 ⊢
      have hz' : 4 * ((k : ℤ) * zint n p.2 p.2).natAbs ≤ Mb := by omega
      have e2 : (L.length + 1) ^ 2 * Mb = L.length ^ 2 * Mb + 2 * (L.length * Mb) + Mb := by ring
      omega
theorem momCross_lf {n k : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 1000) (hOV : 2 * k * (n * 2 ^ 66) ≤ (OV : ℤ))
    (L' : List MRow) (hL' : ∀ q ∈ L', MRowOK n q) :
    ∀ L : List MRow, (∀ q ∈ L, MRowOK n q) →
      lf f (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) = Cr f n k L L' ∧
      mass (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) ≤
        L.length * L'.length * (8 * k * (n * 2 ^ 66))
  | [], _ => by simp [momCross, Cr]
  | p :: L, hL => by
    have hp := hL p List.mem_cons_self
    obtain ⟨h1, h2⟩ := momCross_lf hn hn2 hOV L' hL' L (fun q h => hL q (List.mem_cons_of_mem _ h))
    obtain ⟨h3, h4⟩ := momRest_lf (f := f) hn hn2 hOV p hp L'
      (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) hL'
    have e : momCross (bconst n) k ((p :: L).map (mkPG (bconst n))) (L'.map (mkPG (bconst n))) =
      momRest (bconst n) (Nat.mul 2 k) p.1 (prepRow (bconst n) p.2 [0]) (L'.map (mkPG (bconst n)))
        (momCross (bconst n) k (L.map (mkPG (bconst n))) (L'.map (mkPG (bconst n)))) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h3, h1, Cr, Cr, List.map_cons, List.sum_cons]
    · refine h4.trans ?_
      rw [List.length_cons]
      nlinarith
def mrow (g : Group) : MRow := (g.u, g.rows.headD 0)
theorem prepGroups_mom (bc : BConst) : ∀ gs : List Group, (∀ g ∈ gs, g.lo = 0 ∧ g.rows.length = 1) →
    prepGroups bc [[0]] gs = (gs.map mrow).map (mkPG bc)
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨h1, h2⟩ := h g List.mem_cons_self
    have ih := prepGroups_mom bc gs fun g' h' => h g' (List.mem_cons_of_mem _ h')
    obtain ⟨lo, u, rows⟩ := g
    simp only at h1 h2
    subst h1
    match rows, h2 with
    | [A], _ =>
      show (⟨0, u, prepRows bc [A] [[0]]⟩ : PGroup) :: prepGroups bc [[0]] gs = _
      rw [ih]
      rfl
theorem momOut_lf (blk : Block) (hn : 1 ≤ blk.n) (hn2 : blk.n ≤ 1000)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK blk.n (mrow g))
    (hOV : ((blk.groups ++ blk.rest).length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) ≤ OV) :
    lf f (momOut blk) = TL f blk.n blk.k ((blk.groups ++ blk.rest).map mrow) ∧
      mass (momOut blk) ≤ (blk.groups ++ blk.rest).length ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) := by
  have hC : ∀ g ∈ blk.groups, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_left _ h)).1, (hg g (List.mem_append_left _ h)).2.1⟩
  have hR : ∀ g ∈ blk.rest, g.lo = 0 ∧ g.rows.length = 1 :=
    fun g h => ⟨(hg g (List.mem_append_right _ h)).1, (hg g (List.mem_append_right _ h)).2.1⟩
  have hC' : ∀ q ∈ blk.groups.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_left _ hg')).2.2
  have hR' : ∀ q ∈ blk.rest.map mrow, MRowOK blk.n q := by
    intro q hq; obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hq; exact (hg g (List.mem_append_right _ hg')).2.2
  have hlen : (blk.groups ++ blk.rest).length = blk.groups.length + blk.rest.length := List.length_append
  rw [hlen] at hOV ⊢
  have hent : 2 * (blk.k : ℤ) * (blk.n * 2 ^ 66) ≤ OV := by
    have h0 : 2 * blk.k * (blk.n * 2 ^ 66) ≤ OV := by
      have : 1 ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc 2 * blk.k * (blk.n * 2 ^ 66) ≤ 8 * blk.k * (blk.n * 2 ^ 66) := by
            apply Nat.mul_le_mul_right; omega
        _ ≤ (blk.groups.length + blk.rest.length + 1) ^ 2 * (8 * blk.k * (blk.n * 2 ^ 66)) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ OV := hOV
    exact_mod_cast h0
  unfold momOut
  simp only
  rw [prepGroups_mom _ _ hC, prepGroups_mom _ _ hR]
  obtain ⟨g1, g2⟩ := momGroups_lf (f := f) hn hn2 hent _ hC'
  obtain ⟨r1, r2⟩ := momGroups_lf (f := f) hn hn2 hent _ hR'
  obtain ⟨c1, c2⟩ := momCross_lf (f := f) hn hn2 hent _ hR' _ hC'
  simp only [List.length_map] at g2 r2 c2
  generalize hMb : 8 * blk.k * (blk.n * 2 ^ 66) = Mb at g2 r2 c2 hOV ⊢
  generalize hc : blk.groups.length = c at g2 r2 c2 hOV ⊢
  generalize hr : blk.rest.length = r at g2 r2 c2 hOV ⊢
  have e1 : (c + r + 1) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb + 2 * (c * Mb) + 2 * (r * Mb) + Mb := by
    ring
  have e2 : (c + r) ^ 2 * Mb = c ^ 2 * Mb + 2 * (c * r * Mb) + r ^ 2 * Mb := by ring
  obtain ⟨s1, s2⟩ := msort_lf f (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n)))) (by rw [mass_append]; omega)
  rw [mass_append] at s2
  obtain ⟨m1, m2⟩ := merge_lf f (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n))))
    (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))) (by omega)
  obtain ⟨d1, d2⟩ := dropZero_lf f (merge (momGroups (bconst blk.n) blk.k ((blk.groups.map mrow).map
    (mkPG (bconst blk.n)))) (msort (momCross (bconst blk.n) blk.k ((blk.groups.map mrow).map (mkPG (bconst blk.n)))
      ((blk.rest.map mrow).map (mkPG (bconst blk.n))) ++
      momGroups (bconst blk.n) blk.k ((blk.rest.map mrow).map (mkPG (bconst blk.n))))))
  refine ⟨?_, ?_⟩
  · rw [d1, m1, s1, lf_append, g1, c1, r1, G1_eq_TL, G1_eq_TL, List.map_append, TL_append]; ring
  · rw [d2]; omega
end
end Distinct67.WPF
end Src_Distinct67_WPF_SoundMom
section Src_Distinct67_WPF_SoundPairs
open Finset
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
def pairs : List Coord → List (Coord × Coord)
  | [] => []
  | x :: ys => (x :: ys).map (fun y => (x, y)) ++ pairs ys
def pairCodes (cs : List Coord) : List ℕ := (pairs cs).map fun p => pc p.1.code p.2.code
def OrowOK : List Coord → Bool
  | [] => true
  | x :: ys => x.orow.length == ys.length + 1 && OrowOK ys
theorem cpRow_codes (x : Coord) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE),
    os.length = ys.length →
      (cpRow x ks ys os tail).map CPE.code = ys.map (fun y => pc x.code y.code) ++ tail.map CPE.code
  | [], ks, os, tail, _ => rfl
  | y :: ys, ks, [], tail, h => by simp at h
  | y :: ys, [], o :: os, tail, h => by
    have ih := cpRow_codes x ys [] os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail).map CPE.code = _
    rw [List.map_cons, ih]; rfl
  | y :: ys, k :: ks, o :: os, tail, h => by
    have ih := cpRow_codes x ys ks os tail (by simpa using h)
    show (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail).map
      CPE.code = _
    rw [List.map_cons, ih]; rfl
theorem cpList_codes : ∀ (cs : List Coord) (ks : List (ℤ × ℤ × ℤ)), OrowOK cs = true →
    (cpList cs ks).map CPE.code = pairCodes cs
  | [], _, _ => rfl
  | x :: ys, ks, h => by
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at h
    show (cpRow x ks (x :: ys) x.orow (cpList ys [])).map CPE.code = _
    rw [cpRow_codes x (x :: ys) ks x.orow _ (by rw [h.1]; rfl), cpList_codes ys [] h.2]
    simp [pairCodes, pairs]
theorem mem_pairs : ∀ (cs : List Coord) (p : Coord × Coord), p ∈ pairs cs → p.1 ∈ cs ∧ p.2 ∈ cs
  | [], p, h => by simp [pairs] at h
  | x :: ys, p, h => by
    rw [pairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, hy⟩
    · have := mem_pairs ys p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
theorem pairs_le : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) →
    ∀ p ∈ pairs cs, p.1.code ≤ p.2.code
  | [], _, p, h => by simp [pairs] at h
  | x :: ys, hs, p, h => by
    rw [pairs, List.mem_append] at h
    rw [List.map_cons, List.pairwise_cons] at hs
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hs.1 y.code (List.mem_map_of_mem hy)).le
    · exact pairs_le ys hs.2 p h
theorem pairCodes_pairwise : ∀ (cs : List Coord), (cs.map Coord.code).Pairwise (· < ·) → (∀ x ∈ cs, x.code < PM) →
    (pairCodes cs).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: ys, hs, hP => by
    have hs' := hs
    rw [List.map_cons, List.pairwise_cons] at hs'
    have ih := pairCodes_pairwise ys hs'.2 fun y hy => hP y (List.mem_cons_of_mem _ hy)
    have hx := hP x List.mem_cons_self
    have hrow : ∀ y ∈ x :: ys, pc x.code y.code = y.code + x.code * PM := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [pc_eq, if_pos le_rfl]
      · rw [pc_eq, if_pos (hs'.1 y.code (List.mem_map_of_mem hy)).le]
    unfold pairCodes
    rw [pairs, List.map_append, List.map_map, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    ·
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hs)
      intro a b ha hb hab
      simp only [Function.comp, hrow a ha, hrow b hb]
      omega
    · intro n hn m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
      simp only [Function.comp] at *
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hp1 := (mem_pairs ys p hp).1
      have hle := pairs_le ys hs'.2 p hp
      have hlt : x.code < p.1.code := hs'.1 _ (List.mem_map_of_mem hp1)
      rw [hrow y hy, pc_eq, if_pos hle]
      have hy' := hP y hy
      have : (x.code + 1) * PM ≤ p.1.code * PM := Nat.mul_le_mul_right _ hlt
      nlinarith
theorem pairCodes_nodup (cs : List Coord) (hs : (cs.map Coord.code).Pairwise (· < ·)) (hP : ∀ x ∈ cs, x.code < PM) :
    (pairCodes cs).Nodup :=
  (pairCodes_pairwise cs hs hP).imp ne_of_lt
theorem pairs_sum {R : Type*} [AddCommMonoid R] (H : Coord → Coord → R) :
    ∀ cs : List Coord, ((pairs cs).map fun p => H p.1 p.2).sum =
      ∑ a : Fin cs.length, ∑ b : Fin cs.length, if a ≤ b then H (cs.get a) (cs.get b) else 0
  | [] => by simp [pairs, Finset.sum_eq_zero]
  | x :: ys => by
    rw [pairs, List.map_append, List.sum_append, pairs_sum H ys, List.map_map]
    show _ = ∑ a : Fin (ys.length + 1), ∑ b : Fin (ys.length + 1),
      if a ≤ b then H ((x :: ys).get a) ((x :: ys).get b) else 0
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.zero_le, if_true]
      have e := Fin.sum_univ_fun_getElem (x :: ys) (H x)
      exact e.symm
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (a.succ ≤ (0 : Fin (ys.length + 1))) := by
        rw [Fin.le_def]; simp
      rw [if_neg h0, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.succ_le_succ_iff]
      rfl
theorem coordsOK_sorted (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 20 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      (cs.map Coord.code).Pairwise (· < ·) ∧ ∀ x ∈ cs, lo ≤ x.code
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h1⟩, h2⟩ := h
    have h1' : lo ≤ c.code := Nat.ble_eq.mp h1
    obtain ⟨ih1, ih2⟩ := coordsOK_sorted QO cs (Nat.add c.code 1) h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih1⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := ih2 y hy; rw [Nat.add_eq] at this; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1'
      · have := ih2 x hx; rw [Nat.add_eq] at this; omega
theorem coordsOK_sorted' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) :
    (cs.map Coord.code).Pairwise (· < ·) := (coordsOK_sorted QO cs 0 h).1
end Distinct67.WPF
end Src_Distinct67_WPF_SoundPairs
section Src_Distinct67_WPF_ProgDef
open MvPolynomial
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
structure Base where
  nL : ℕ
  L : Fin nL → Letter
  factor : Fin 28 → MvPolynomial (Fin nL) ℚ
  W : Fin 21 → Window
def monoK (A C : K24) : FPoly 28 := monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) 1
def tsg (t : UTerm) : ℤ := cond t.neg (-1) 1
def termP (t : UTerm) : FPoly 28 := ((tsg t : ℤ) : ℚ) • monoK (kd t.A) (kd t.C)
def uP (u : List UTerm) : FPoly 28 := (u.map termP).sum
def locP (u : List UTerm) : FPoly 28 := monoK (kd (uA u)) (kd (uC u))
def isMom (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) true false b.kind
def isLoc (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) false true b.kind
structure URow where
  bi : ℕ
  k : ℕ
  n : ℕ
  r : MRow
def uRows (ce : Cert) (c : ℕ) : List URow :=
  (ce.blocks.zipIdx.drop 1).flatMap fun bi =>
    if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
    else []
structure LRow where
  w : ℕ
  u : List UTerm
  A : ℕ
def rowsFrom (lo : ℕ) (u : List UTerm) : List ℕ → List LRow
  | [] => []
  | A :: l => ⟨lo, u, A⟩ :: rowsFrom (lo + 1) u l
def lRows (blk : Block) : List LRow := blk.groups.flatMap fun g => rowsFrom g.lo g.u g.rows
def locB (ce : Cert) (c : ℕ) : List Block := ce.blocks.filter fun b => b.cls = c ∧ isLoc b = true
def winOf (w : ℕ) : Fin 21 := ⟨(1 + w) % 21, Nat.mod_lt _ (by norm_num)⟩
def nlC (ce : Cert) (c : ℕ) : Fin ((locB ce c).length + 1) → ℕ :=
  Fin.cons 1 fun b => (lRows (locB ce c)[b]).length
def locRowC (ce : Cert) (c : ℕ) : (b : Fin ((locB ce c).length + 1)) → Fin (nlC ce c b) → Fin 21 × FPoly 28 :=
  Fin.cases (motive := fun b => Fin (nlC ce c b) → Fin 21 × FPoly 28) (fun _ => (0, 1))
    fun b p => (winOf ((lRows (locB ce c)[b]).get p).w, locP ((lRows (locB ce c)[b]).get p).u)
def dy (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ x.2
def cvalC (ce : Cert) (j : Fin 21) : ℚ := Fin.cases 1 (fun a : Fin 20 => (lget 0 ce.wid a : ℚ) / 20) j
def fac (G : ℕ) : Fin 28 := ⟨G % 28, Nat.mod_lt _ (by norm_num)⟩
def qab (ce : Cert) (a b : ℕ) : MvPolynomial (Fin 28) ℚ :=
  C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL - (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) * X (fac gi.1)).sum
def q00 (ce : Cert) : MvPolynomial (Fin 28) ℚ :=
  C (-1) + C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
    ((ce.coords.zip ce.cq).map fun x => C (dy x.2) * monomial (kd x.1.code) 1).sum
def qexpC (ce : Cert) (j k : Fin 21) : MvPolynomial (Fin 28) ℚ :=
  if j = 0 ∧ k = 0 then q00 ce else if j ≠ 0 ∧ k ≠ 0 then qab ce (j - 1) (k - 1) else 0
def toProgramme (bd : Base) (ce : Cert) : Programme where
  nL := bd.nL
  L := bd.L
  nF := 28
  factor := bd.factor
  flen i := (flen16 i : ℚ) / 20
  ν := 21
  W := bd.W
  cval := cvalC ce
  Qexp := qexpC ce
  N := ce.coords.length
  key a := kd (ce.coords.get a).code
  K := 6
  taper i := Polynomial.X ^ ((i : ℕ) + 1)
  nu c := (uRows ce c).length
  u c i := uP ((uRows ce c).get i).r.1
  nlb c := (locB ce c).length + 1
  nl c := nlC ce c
  locRow c := locRowC ce c
structure MomentHyp (bd : Base) (ce : Cert) : Prop where
  oval : ∀ a b : Fin ce.coords.length, a ≤ b →
    (toProgramme bd ce).Oval a b = ((lget (0, 0) (ce.coords.get a).orow (b - a)).1 : ℝ) *
      2 ^ (lget (0, 0) (ce.coords.get a).orow (b - a)).2 / ce.QO
  lmat : ∀ (i : Fin 6) (a : Fin ce.coords.length),
    (toProgramme bd ce).Lmat i a = ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL
  dmat : ∀ i l : Fin 6, (toProgramme bd ce).Dmat i l = ((lget 0 (lget [] ce.DDN i) l : ℤ) : ℝ) / ce.QDD
  msq : ∀ nm ∈ ce.norms, nm.kind = 2 → (toProgramme bd ce).msq (kd nm.code) = (nm.pn : ℝ) / nm.qn
def dfltBlock : Block := ⟨0, Kind.mom, 0, 0, 0, 0, 0, [], []⟩
def dB : ℕ := 15
structure StructOK (ce : Cert) : Prop where
  z0 : ce.blocks ≠ [] ∧ (ce.blocks.headD dfltBlock).cls = 0 ∧ isMom (ce.blocks.headD dfltBlock) = true ∧
    (ce.blocks.headD dfltBlock).rest = [] ∧ (ce.blocks.headD dfltBlock).n = ce.coords.length ∧
    ce.Smom = (ce.blocks.headD dfltBlock).k * 2 ^ 64 ∧
    (ce.blocks.headD dfltBlock).groups.map (fun g => (g.lo, g.u.map (fun t => (t.neg, t.A, t.C)), g.rows)) =
      (ce.coords.zip ce.y1m).map (fun x => ((0 : ℕ), [(false, x.1.code, (0 : ℕ))], [x.2])) ∧
    ce.y1m.length = ce.coords.length
  mom : ∀ b ∈ ce.blocks, isMom b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (∀ g ∈ b.groups ++ b.rest, g.lo = 0) ∧
    ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤ OV
  loc : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (lRows b).length ≤ 2 ^ 10 ∧ b.k ≤ 2 ^ 10 ∧
    (b.groups.length + 1) ^ 2 * 2 ^ 1000 ≤ OV
  codes : (∀ b ∈ ce.blocks, ∀ g ∈ b.groups ++ b.rest, ∀ t ∈ g.u, Small dB t.A ∧ Small dB t.C) ∧
    (∀ x ∈ ce.coords, Small dB x.code) ∧ (∀ nm ∈ ce.norms, Small dB nm.code) ∧ (∀ G ∈ ce.Gs, G < 28)
  first : (ce.coords.headD ⟨1, 0, 0, []⟩).code = 0
  orow : OrowOK ce.coords = true
  win : ce.DL % 400 = 0 ∧ 0 < ce.DL ∧ ce.wid.length = 20 ∧ (∀ w ∈ ce.wid, w ≤ 20) ∧ ce.Lint.length = 20 ∧
    (∀ r ∈ ce.Lint, r.length = 20 ∧ ∀ l ∈ r, l.length = ce.Gs.length + 1)
  lam : ∀ x ∈ ce.lam, 0 ≤ x.1
  dims : ce.LN.length = 6 ∧ (∀ r ∈ ce.LN, r.length = ce.coords.length) ∧ ce.DN.length = 6 ∧ (∀ r ∈ ce.DN, r.length = 6) ∧
    ce.DDN.length = 6 ∧ (∀ r ∈ ce.DDN, r.length = 6) ∧ 0 < ce.QO ∧ 0 < ce.QL ∧ 0 < ce.QD ∧ 0 < ce.QDD ∧
    0 < ce.Smom ∧ 0 < ce.Sloc
  even : ∀ nm ∈ ce.norms, nm.kind ≠ 2 →
    (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ia).orow ≠ [] ∧
    (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ib).orow ≠ [] ∧
    (∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ia).code i) ∧
      (∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ib).code i)
  lnb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 350
  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k
  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1
  bq : ce.bq < ce.coords.length
  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)).sum ≤ OV
end Distinct67.WPF
end
end Src_Distinct67_WPF_ProgDef
section Src_Distinct67_WPF_ProgExpand
open MvPolynomial
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
variable (ι : Sym2 K24 → ℝ)
theorem expand_eq_of_subset (p : FPoly 28) (S : Finset ((Fin 28 ⊕ Fin 28) →₀ ℕ)) (h : p.support ⊆ S) :
    FPoly.expand ι p = ∑ m ∈ S, ((p.coeff m : ℚ) : ℝ) * ι (FPoly.pairOf m) := by
  unfold FPoly.expand
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; simp
theorem expand_add (p q : FPoly 28) : FPoly.expand ι (p + q) = FPoly.expand ι p + FPoly.expand ι q := by
  classical
  rw [expand_eq_of_subset ι (p + q) _ support_add, expand_eq_of_subset ι p (p.support ∪ q.support)
    Finset.subset_union_left, expand_eq_of_subset ι q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add]; push_cast; ring
theorem expand_zero : FPoly.expand ι (0 : FPoly 28) = 0 := by simp [FPoly.expand]
theorem expand_monomial (m : (Fin 28 ⊕ Fin 28) →₀ ℕ) (c : ℚ) :
    FPoly.expand ι (monomial m c) = (c : ℝ) * ι (FPoly.pairOf m) := by
  classical
  rw [expand_eq_of_subset ι _ {m} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]
theorem expand_smul (r : ℚ) (p : FPoly 28) : FPoly.expand ι (r • p) = (r : ℝ) * FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [smul_monomial, expand_monomial, expand_monomial, smul_eq_mul]; push_cast; ring
  | add p q hp hq => rw [smul_add, expand_add, expand_add, hp, hq]; ring
theorem expand_sum {α : Type*} (l : List α) (F : α → FPoly 28) :
    FPoly.expand ι (l.map F).sum = (l.map fun a => FPoly.expand ι (F a)).sum := by
  induction l with
  | nil => simp [expand_zero]
  | cons a l ih => simp [expand_add, ih]
theorem swap_inj : Function.Injective (Sum.swap : Fin 28 ⊕ Fin 28 → Fin 28 ⊕ Fin 28) :=
  Sum.swap_leftInverse.injective
theorem pairOf_swap (m : (Fin 28 ⊕ Fin 28) →₀ ℕ) :
    FPoly.pairOf (m.mapDomain Sum.swap) = FPoly.pairOf m := by
  unfold FPoly.pairOf
  rw [Sym2.eq_swap]
  congr 1
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inr i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inl i) from rfl,
      Finsupp.mapDomain_apply_of_injective swap_inj]
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inl i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inr i) from rfl,
      Finsupp.mapDomain_apply_of_injective swap_inj]
theorem expand_conj (p : FPoly 28) : FPoly.expand ι (FPoly.conj p) = FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [FPoly.conj, rename_monomial, expand_monomial, expand_monomial, pairOf_swap]
  | add p q hp hq =>
    rw [show FPoly.conj (p + q) = FPoly.conj p + FPoly.conj q from map_add _ _ _, expand_add, expand_add, hp, hq]
theorem expand_re (p : FPoly 28) : FPoly.expand ι (FPoly.re p) = FPoly.expand ι p := by
  rw [FPoly.re, expand_smul, expand_add, expand_conj]; push_cast; ring
theorem pairOf_monoK (A C : K24) :
    FPoly.pairOf (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) = s(A, C) := by
  unfold FPoly.pairOf; rw [Equiv.apply_symm_apply]
theorem expand_monoK (A C : K24) : FPoly.expand ι (monoK A C) = ι s(A, C) := by
  rw [monoK, expand_monomial, pairOf_monoK]; simp
theorem monoK_mul (A C A' C' : K24) : monoK A C * monoK A' C' = monoK (A + A') (C + C') := by
  unfold monoK
  rw [monomial_mul, one_mul]
  congr 1
  ext x
  rcases x with i | i <;>
    simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
theorem conj_monoK (A C : K24) : FPoly.conj (monoK A C) = monoK C A := by
  unfold FPoly.conj monoK
  rw [rename_monomial]
  have e : Finsupp.mapDomain Sum.swap (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (C, A) := by
    refine Finsupp.ext fun x => ?_
    rcases x with i | i
    · rw [show (Sum.inl i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inr i) from rfl,
        Finsupp.mapDomain_apply_of_injective swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    · rw [show (Sum.inr i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inl i) from rfl,
        Finsupp.mapDomain_apply_of_injective swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [e]
theorem conj_smul (r : ℚ) (p : FPoly 28) : FPoly.conj (r • p) = r • FPoly.conj p := by
  unfold FPoly.conj; exact map_smul _ _ _
theorem conj_sum {α : Type*} (l : List α) (F : α → FPoly 28) :
    FPoly.conj (l.map F).sum = (l.map fun a => FPoly.conj (F a)).sum := by
  unfold FPoly.conj; rw [map_list_sum, List.map_map]; rfl
theorem tsg_mul (a b : UTerm) : tsg a * tsg b = sgn a b := by
  unfold tsg sgn
  rcases Bool.eq_false_or_eq_true a.neg with h | h <;> rcases Bool.eq_false_or_eq_true b.neg with h' | h' <;>
    simp [h, h']
theorem uP_mul_conj (u u' : List UTerm) :
    uP u * FPoly.conj (uP u') = (u.map fun a => (u'.map fun b =>
      ((sgn a b : ℤ) : ℚ) • monoK (kd a.A + kd b.C) (kd a.C + kd b.A)).sum).sum := by
  unfold uP
  rw [conj_sum, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold termP
  rw [conj_smul, conj_monoK, smul_mul_smul_comm, monoK_mul, ← tsg_mul]
  push_cast
  rfl
theorem dp_tcode {a b : UTerm} (ha : Small dB a.A ∧ Small dB a.C) (hb : Small dB b.A ∧ Small dB b.C) :
    dp (tcode a b) = s(kd a.A + kd b.C, kd a.C + kd b.A) := by
  obtain ⟨h1, h1'⟩ := kd_add ha.1 hb.2 (by norm_num [dB])
  obtain ⟨h2, h2'⟩ := kd_add ha.2 hb.1 (by norm_num [dB])
  unfold tcode
  rw [dp_pc h1'.lt_PM h2'.lt_PM, h1, h2]
theorem expand_uEntry (u u' : List UTerm) (hu : ∀ t ∈ u, Small dB t.A ∧ Small dB t.C)
    (hu' : ∀ t ∈ u', Small dB t.A ∧ Small dB t.C) :
    FPoly.expand ι (FPoly.re (uP u * FPoly.conj (uP u'))) = Ent (fun n => ι (dp n)) u u' := by
  rw [expand_re, uP_mul_conj, expand_sum, Ent]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [expand_sum]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [expand_smul, expand_monoK, dp_tcode (hu a ha) (hu' b hb)]
  push_cast
  rfl
end Distinct67.WPF
end
end Src_Distinct67_WPF_ProgExpand
section Src_Distinct67_WPF_SoundEv
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
theorem mergeEv_cons_cons (x : Ev) (xs : List Ev) (y : Ev) (ys : List Ev) :
    mergeEv (x :: xs) (y :: ys) = cond (Nat.ble x.code y.code)
      (cond (Nat.beq x.code y.code) (Ev.comb x y :: mergeEv xs ys) (x :: mergeEv xs (y :: ys)))
      (y :: mergeEv (x :: xs) ys) := rfl
def EvFrom (xs ys : List Ev) (e : Ev) : Prop := e ∈ xs ∨ e ∈ ys ∨ ∃ x ∈ xs, ∃ y ∈ ys, e = Ev.comb x y
theorem EvFrom.lift {xs ys xs' ys' : List Ev} (hx : ∀ x ∈ xs, x ∈ xs') (hy : ∀ y ∈ ys, y ∈ ys') {e : Ev}
    (h : EvFrom xs ys e) : EvFrom xs' ys' e := by
  rcases h with h | h | ⟨x, hx', y, hy', rfl⟩
  · exact Or.inl (hx e h)
  · exact Or.inr (Or.inl (hy e h))
  · exact Or.inr (Or.inr ⟨x, hx x hx', y, hy y hy', rfl⟩)
theorem mergeEv_mem : ∀ (xs ys : List Ev), ∀ e ∈ mergeEv xs ys, EvFrom xs ys e
  | [], ys, e, h => Or.inr (Or.inl h)
  | x :: xs, ys, e, h => by
    induction ys generalizing e with
    | nil => exact Or.inl h
    | cons y ys ihy =>
      have sx : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem _ hz
      have sy : ∀ z ∈ ys, z ∈ y :: ys := fun z hz => List.mem_cons_of_mem _ hz
      have rx : ∀ z ∈ x :: xs, z ∈ x :: xs := fun z hz => hz
      have ry : ∀ z ∈ y :: ys, z ∈ y :: ys := fun z hz => hz
      rw [mergeEv_cons_cons] at h
      cases hb : Nat.ble x.code y.code
      · rw [hb, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact (ihy e h).lift rx sy
      · rw [hb, cond_true] at h
        cases he : Nat.beq x.code y.code
        · rw [he, cond_false] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl List.mem_cons_self
          · exact (mergeEv_mem xs (y :: ys) e h).lift sx ry
        · rw [he, cond_true] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩)
          · exact (mergeEv_mem xs ys e h).lift sx sy
theorem comb_code (e f : Ev) : (Ev.comb e f).code = e.code := rfl
theorem mergeEv_code_left : ∀ (xs ys : List Ev), ∀ x ∈ xs, ∃ e ∈ mergeEv xs ys, e.code = x.code
  | [], ys, x, h => by simp at h
  | x :: xs, ys, z, hz => by
    induction ys with
    | nil => exact ⟨z, hz, rfl⟩
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases hb : Nat.ble x.code y.code
      · obtain ⟨e, he, hc⟩ := ihy
        exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · cases he : Nat.beq x.code y.code
        · simp only [cond_false, cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨z, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs (y :: ys) z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
        · simp only [cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨Ev.comb z y, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs ys z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
theorem alignOK_mem : ∀ (U : List Ev) (l : List Item), alignOK U l = true → ∀ x ∈ l, ∃ u ∈ U, u.code = x.1
  | [], l, h, x, hx => by
    have : l.isEmpty = true := h
    rw [List.isEmpty_iff] at this; subst this; simp at hx
  | u :: U, [], _, x, hx => by simp at hx
  | u :: U, y :: l, h, x, hx => by
    have e : alignOK (u :: U) (y :: l) = cond (Nat.beq y.1 u.code) (alignOK U l)
        (Nat.blt u.code y.1 && alignOK U (y :: l)) := rfl
    rw [e] at h
    cases hb : Nat.beq y.1 u.code
    · rw [hb, cond_false, Bool.and_eq_true] at h
      obtain ⟨v, hv, hc⟩ := alignOK_mem U (y :: l) h.2 x hx
      exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
    · rw [hb, cond_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨u, List.mem_cons_self, (Nat.beq_eq.mp hb).symm⟩
      · obtain ⟨v, hv, hc⟩ := alignOK_mem U l h x hx
        exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
def BT.All {α : Type} (P : α → Prop) : BT α → Prop
  | .leaf a => P a
  | .node l r => BT.All P l ∧ BT.All P r
theorem pairUp_all {α : Type} (P : α → Prop) :
    ∀ (ls : List (BT α)) (o : Option (BT α)), (∀ t ∈ ls, BT.All P t) → (∀ t ∈ o, BT.All P t) →
      ∀ t ∈ (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) o, BT.All P t
  | [], none, _, _, t, ht => by simp at ht
  | [], some a, _, ho, t, ht => by
    have : t = a := by simpa using ht
    exact this ▸ ho a rfl
  | s :: ls, none, hl, _, t, ht =>
    pairUp_all P ls (some s) (fun t' h' => hl t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => by cases h'; exact hl s List.mem_cons_self) t ht
  | s :: ls, some a, hl, ho, t, ht => by
    have ht' : t ∈ BT.node a s :: (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) none := ht
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨ho a rfl, hl s List.mem_cons_self⟩
    · exact pairUp_all P ls none (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) (by simp) t ht'
theorem mkBT_all {α : Type} (P : α → Prop) (d : ℕ) (dflt : α) (l : List α) (hl : ∀ a ∈ l, P a) (hd : P dflt) :
    BT.All P (mkBT d dflt l) := by
  unfold mkBT
  have h : ∀ k, ∀ t ∈ (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) k),
      BT.All P t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp ha with ha | ha
      · exact hl a ha
      · rw [List.eq_of_mem_replicate ha]; exact hd
    | succ k ih => exact pairUp_all P _ none ih (by simp)
  cases hh : (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) d) with
  | nil => exact hd
  | cons t ts => exact h d t (by rw [hh]; exact List.mem_cons_self)
theorem btGet_all {α : Type} (P : α → Prop) (dflt : α) (hd : P dflt) (i : ℕ) :
    ∀ (d : ℕ) (t : BT α), BT.All P t → P (btGet dflt t d i)
  | 0, .leaf a, h => h
  | 0, .node l r, _ => hd
  | k + 1, .leaf a, h => h
  | k + 1, .node l r, h => by
    show P (cond (Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0) (btGet dflt l k i) (btGet dflt r k i))
    cases Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0
    · exact btGet_all P dflt hd i k r h.2
    · exact btGet_all P dflt hd i k l h.1
theorem btGet_mkBT_mem {α : Type} (dflt : α) (l : List α) (d i : ℕ) :
    btGet dflt (mkBT d dflt l) d i ∈ l ∨ btGet dflt (mkBT d dflt l) d i = dflt :=
  btGet_all (fun a => a ∈ l ∨ a = dflt) dflt (Or.inr rfl) i d _
    (mkBT_all _ d dflt l (fun a h => Or.inl h) (Or.inr rfl))
def CPOf (cs : List Coord) (c : CPE) : Prop :=
  ∃ x ∈ cs, ∃ y ∈ cs, c.code = pc x.code y.code ∧ c.ma = x.m ∧ c.ea = x.e ∧ c.mb = y.m ∧ c.eb = y.e
theorem cpRow_mem (cs : List Coord) (x : Coord) (hx : x ∈ cs) : ∀ (ys : List Coord), (∀ y ∈ ys, y ∈ cs) →
    ∀ (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE), (∀ c ∈ tail, CPOf cs c) →
      ∀ c ∈ cpRow x ks ys os tail, CPOf cs c
  | [], _, ks, os, tail, ht, c, hc => ht c hc
  | y :: ys, hy, ks, [], tail, ht, c, hc => ht c hc
  | y :: ys, hy, [], o :: os, tail, ht, c, hc => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) [] os tail ht c hc
  | y :: ys, hy, k :: ks, o :: os, tail, ht, c, hc => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) ks os tail ht c hc
theorem cpList_mem (cs : List Coord) : ∀ (ds : List Coord), (∀ d ∈ ds, d ∈ cs) → ∀ (ks : List (ℤ × ℤ × ℤ)),
    ∀ c ∈ cpList ds ks, CPOf cs c
  | [], _, ks, c, hc => by simp [cpList] at hc
  | x :: ys, h, ks, c, hc => by
    have e : cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) := rfl
    rw [e] at hc
    exact cpRow_mem cs x (h x List.mem_cons_self) (x :: ys) h ks x.orow _
      (cpList_mem cs ys (fun d hd => h d (List.mem_cons_of_mem _ hd)) []) c hc
def CoordFact (QO : ℕ) (c : Coord) : Prop :=
  0 ≤ (c.orow.headD (0, 0)).1 ∧
    (Int.toNat (c.orow.headD (0, 0)).1) * 2 ^ ((c.orow.headD (0, 0)).2 + 2 * c.e) ≤ c.m * c.m * QO ∧
    c.e ≤ 52 ∧ len16 c.code ≤ 20
theorem coordsOK_facts (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 20 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      ∀ x ∈ cs, CoordFact QO x
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, -⟩, h5⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨h0, ?_, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3⟩
      have := Nat.ble_eq.mp h1
      simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact coordsOK_facts QO cs _ h5 x hx
theorem coordsOK_facts' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) : ∀ x ∈ cs, CoordFact QO x :=
  coordsOK_facts QO cs 0 h
def NormFact (QO : ℕ) (ct : BT Coord) (n : NormE) : Prop :=
  n.e ≤ 52 ∧ len16 n.code ≤ 20 ∧
    (n.kind = 2 → 0 ≤ n.pn ∧ Int.toNat n.pn * 2 ^ (2 * n.e) ≤ n.m * n.m * n.qn) ∧
    (n.kind ≠ 2 → n.kind = 4 ∧ 2 * n.code = (btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).code + (btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).code ∧
      len16 (btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).code ≤ 20 ∧ len16 (btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).code ≤ 20 ∧
      (Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).orow.headD (0, 0)).1 *
        Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).orow.headD (0, 0)).1) *
        2 ^ (((btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).orow.headD (0, 0)).2 +
          ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).orow.headD (0, 0)).2 + 4 * n.e) ≤ n.m * n.m * (n.m * n.m) * (QO * QO))
theorem normsOK_facts (QO : ℕ) (ct : BT Coord) : ∀ ns : List NormE, normsOK QO ct ns = true →
    ∀ n ∈ ns, NormFact QO ct n
  | [], _ => by simp
  | n :: ns, h => by
    have e : normsOK QO ct (n :: ns) = (Nat.ble n.e 52 && Nat.ble (len16 n.code) 20 &&
      cond (Nat.beq n.kind 2)
        (decide ((0 : Int) ≤ n.pn) && Nat.ble (Nat.mul (Int.toNat n.pn) (Nat.shiftLeft 1 (Nat.mul 2 n.e)))
          (Nat.mul (Nat.mul n.m n.m) n.qn))
        (let a := btGet ⟨0, 1, 0, []⟩ ct 10 n.ia
         let b := btGet ⟨0, 1, 0, []⟩ ct 10 n.ib
         Nat.beq n.kind 4 && Nat.beq (Nat.mul 2 n.code) (Nat.add a.code b.code) &&
         Nat.ble (len16 a.code) 20 && Nat.ble (len16 b.code) 20 &&
         Nat.ble (Nat.shiftLeft (Nat.mul (Int.toNat (a.orow.headD (0, 0)).1) (Int.toNat (b.orow.headD (0, 0)).1))
             (Nat.add (Nat.add (a.orow.headD (0, 0)).2 (b.orow.headD (0, 0)).2) (Nat.mul 4 n.e)))
           (Nat.mul (Nat.mul (Nat.mul n.m n.m) (Nat.mul n.m n.m)) (Nat.mul QO QO))) && normsOK QO ct ns) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, fun hk => ?_, fun hk => ?_⟩
      · rw [show Nat.beq x.kind 2 = true from Nat.beq_eq.mpr hk, cond_true, Bool.and_eq_true,
          decide_eq_true_eq] at h3
        refine ⟨h3.1, ?_⟩
        have := Nat.ble_eq.mp h3.2
        simp only [shiftLeft_one, Nat.mul_eq] at this; exact this
      · rw [show Nat.beq x.kind 2 = false from by
          rcases h' : Nat.beq x.kind 2 with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hk, cond_false] at h3
        simp only [Bool.and_eq_true] at h3
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h3
        refine ⟨Nat.beq_eq.mp g1, ?_, Nat.ble_eq.mp g3, Nat.ble_eq.mp g4, ?_⟩
        · have := Nat.beq_eq.mp g2; rwa [Nat.mul_eq, Nat.add_eq] at this
        · have := Nat.ble_eq.mp g5
          simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact normsOK_facts QO ct ns h4 x hx
def TS (u : List UTerm) : Prop := ∀ t ∈ u, Small 15 t.A ∧ Small 15 t.C
theorem PSmall.mono {d d' n : ℕ} (h : PSmall d n) (hd : d ≤ d') : PSmall d' n := by
  obtain ⟨a, c, ha, hc, rfl⟩ := h
  exact ⟨a, c, ha.mono hd, hc.mono hd, rfl⟩
theorem tcode_small {a b : UTerm} (ha : Small 15 a.A ∧ Small 15 a.C) (hb : Small 15 b.A ∧ Small 15 b.C) :
    PSmall 45 (tcode a b) :=
  ⟨_, _, ((kd_add ha.1 hb.2 (by norm_num)).2).mono (by norm_num),
    ((kd_add ha.2 hb.1 (by norm_num)).2).mono (by norm_num), rfl⟩
theorem momItems_codes {mk t : ℕ} {uX uY : List UTerm} (hX : TS uX) (hY : TS uY) {tail : List Item}
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ momItems mk t uX uY tail, PSmall 45 x.1 := by
  have hi : ∀ a ∈ uX, ∀ b ∈ uY, PSmall 45 (itm mk t a b).1 := fun a ha b hb => tcode_small (hX a ha) (hY b hb)
  rcases uX with _ | ⟨a, _ | ⟨a2, ux⟩⟩
  · exact ht
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: tail := hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact ht x hx'
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a2 b :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact hi a2 (by simp) b2 (by simp)
      · exact ht x hx'
theorem momRest_codes (bc : BConst) (mk2 : ℕ) (u : List UTerm) (hu : TS u) (r : PRow) :
    ∀ (Ys : List PGroup), (∀ Y ∈ Ys, TS Y.u) → ∀ (tail : List Item), (∀ x ∈ tail, PSmall 45 x.1) →
      ∀ x ∈ momRest bc mk2 u r Ys tail, PSmall 45 x.1
  | [], _, tail, ht => ht
  | Y :: Ys, hY, tail, ht => by
    have ih := momRest_codes bc mk2 u hu r Ys (fun Y' h' => hY Y' (List.mem_cons_of_mem _ h')) tail ht
    have hY0 := hY Y List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momRest bc mk2 u r Ys tail)
      (fun s _ ih2 => momItems mk2 (zoff bc r.A r.dsO s.B s.dsO) u Y.u ih2) Y.rows), PSmall 45 x.1
    induction Y.rows with
    | nil => exact ih
    | cons s rows ih2 => exact momItems_codes hu hY0 ih2
theorem momGroups_codes (bc : BConst) (k : ℕ) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momGroups bc k Xs, PSmall 45 x.1
  | [], _ => by simp [momGroups]
  | X :: Ys, hX => by
    have ih := momGroups_codes bc k Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momGroups bc k Ys)
      (fun r _ ih2 => momItems k (zoff bc r.A r.dsO r.B r.dsO) X.u X.u (momRest bc (Nat.mul 2 k) X.u r Ys ih2))
      X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momItems_codes hX0 hX0 (momRest_codes bc _ X.u hX0 r Ys hYs _ ih2)
theorem momCross_codes (bc : BConst) (k : ℕ) (Ys : List PGroup) (hYs : ∀ Y ∈ Ys, TS Y.u) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momCross bc k Xs Ys, PSmall 45 x.1
  | [], _ => by simp [momCross]
  | X :: Xs, hX => by
    have ih := momCross_codes bc k Ys hYs Xs (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momCross bc k Xs Ys)
      (fun r _ ih2 => momRest bc (Nat.mul 2 k) X.u r Ys ih2) X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momRest_codes bc _ X.u hX0 r Ys hYs _ ih2
theorem prepGroups_u (bc : BConst) (PW : List (List ℕ)) : ∀ (gs : List Group), (∀ g ∈ gs, TS g.u) →
    ∀ X ∈ prepGroups bc PW gs, TS X.u
  | [], _, X, h => by simp [prepGroups] at h
  | g :: gs, hg, X, h => by
    have h' : X ∈ (⟨g.lo, g.u, prepRows bc g.rows (PW.drop g.lo)⟩ : PGroup) :: prepGroups bc PW gs := h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hg g List.mem_cons_self
    · exact prepGroups_u bc PW gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) X h'
theorem momOut_codes (blk : Block) (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ momOut blk, PSmall 45 x.1 := by
  have hC := prepGroups_u (bconst blk.n) [[0]] blk.groups (fun g h => hg g (List.mem_append_left _ h))
  have hR := prepGroups_u (bconst blk.n) [[0]] blk.rest (fun g h => hg g (List.mem_append_right _ h))
  intro x hx
  unfold momOut at hx
  refine merge_codes _ _ _ (momGroups_codes _ _ _ hC)
    (msort_codes _ _ fun y hy => ?_) x (dropZero_sub _ x hx)
  rcases List.mem_append.mp hy with hy | hy
  · exact momCross_codes _ _ _ hR _ hC y hy
  · exact momGroups_codes _ _ _ hR y hy
theorem small_pow (G : ℕ) (hG : G < 28) : Small 1 (257 ^ G) := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 28)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e]
  refine ⟨enc_lt _ hK, fun i => ?_⟩
  rw [kd_enc _ hK, Finsupp.single_apply]; split_ifs <;> norm_num
theorem uA_small {u : List UTerm} (hu : TS u) : Small 15 (uA u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).1
theorem uC_small {u : List UTerm} (hu : TS u) : Small 15 (uC u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).2
theorem locSlots_small (Gs : List ℕ) (hG : ∀ G ∈ Gs, G < 28) : ∀ g ∈ locSlots Gs, Small 1 g.1 ∧ Small 1 g.2 := by
  intro g hg
  unfold locSlots at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨small_zero _, small_zero _⟩
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_pow G (hG G hG'), small_zero _⟩
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_zero _, small_pow G (hG G hG')⟩
theorem mem_cond {b : Bool} {l1 l2 : List Item} {x : Item} (h : x ∈ cond b l1 l2) : x ∈ l1 ∨ x ∈ l2 := by
  cases b
  · exact Or.inr h
  · exact Or.inl h
theorem locItems_codes (mk HA HC : ℕ) (acc : Acc) (tail : List Item) :
    ∀ (slots : List (ℕ × ℕ)) (a p : ℕ), ∀ x ∈ (List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
      (fun g _ ih a p =>
        let v := Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc))
            (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
          (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))
        cond (Nat.beq v OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
          ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) ::
            ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots) a p,
      x ∈ tail ∨ ∃ g ∈ slots, x.1 = pc (g.1 + HA) (g.2 + HC)
  | [], a, p, x, hx => Or.inl hx
  | g :: slots, a, p, x, hx => by
    have ih := locItems_codes mk HA HC acc tail slots
    rcases mem_cond hx with hx | hx
    · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
      · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
theorem locItems_small {mk HA HC : ℕ} {acc : Acc} {slots : List (ℕ × ℕ)} {tail : List Item}
    (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) (hA : Small 30 HA) (hC : Small 30 HC)
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ locItems mk HA HC acc slots tail, PSmall 45 x.1 := by
  intro x hx
  rcases locItems_codes mk HA HC acc tail slots acc.a acc.p x hx with h | ⟨g, hg, h⟩
  · exact ht x h
  · rw [h]
    exact ⟨_, _, ((kd_add (hs g hg).1 hA (by norm_num)).2).mono (by norm_num),
      ((kd_add (hs g hg).2 hC (by norm_num)).2).mono (by norm_num), rfl⟩
theorem locGroups_codes (bc : BConst) (k : ℕ) (slots : List (ℕ × ℕ)) (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ locGroups bc k slots Xs, PSmall 45 x.1
  | [], _ => by simp [locGroups]
  | X :: Ys, hX => by
    have ih := locGroups_codes bc k slots hs Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    have hin : ∀ (Zs : List PGroup), (∀ Y ∈ Zs, TS Y.u) → ∀ x ∈ (List.rec (motive := fun _ => List Item)
        (locGroups bc k slots Ys) (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u))
          (Nat.add (uC X.u) (uA Y.u)) (accXY bc X Y) slots ih2) Zs), PSmall 45 x.1 := by
      intro Zs
      induction Zs with
      | nil => intro _; exact ih
      | cons Y Zs ih2 =>
        intro hZ
        have hY := hZ Y List.mem_cons_self
        exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hY) (by norm_num)).2)
          ((kd_add (uC_small hX0) (uA_small hY) (by norm_num)).2)
          (ih2 fun Y' h' => hZ Y' (List.mem_cons_of_mem _ h'))
    exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hX0) (by norm_num)).2)
      ((kd_add (uC_small hX0) (uA_small hX0) (by norm_num)).2) (hin Ys hYs)
theorem locOut_codes (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block)
    (hG : ∀ G ∈ Gs, G < 28) (hg : ∀ g ∈ blk.groups, TS g.u) : ∀ x ∈ locOut DL wid Lint Gs blk, PSmall 45 x.1 :=
  msort_codes _ _ (locGroups_codes _ _ _ (locSlots_small Gs hG) _
    (prepGroups_u _ _ blk.groups hg))
theorem blockOut_codes (ce : Cert) (blk : Block) (hG : ∀ G ∈ ce.Gs, G < 28)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ blockOut ce blk, PSmall 45 x.1 := by
  unfold blockOut
  cases blk.kind
  · exact momOut_codes blk hg
  · exact locOut_codes _ _ _ _ blk hG fun g h => hg g (List.mem_append_left _ h)
end Distinct67.WPF
end Src_Distinct67_WPF_SoundEv
section Src_Distinct67_WPF_SoundDefs
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
theorem gram_psd {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → κ → ℝ) :
    (Matrix.of fun i j => ∑ k, v i k * v j k).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of v)
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
variable (ce : Cert)
def Tsc : ℕ := Nat.shiftLeft ce.S KB
def cmS : ℕ := Nat.div (Tsc ce) ce.Smom
def clS : ℕ := Nat.div (Tsc ce) ce.Sloc
def outsC : List (List Item) := ce.blocks.map (blockOut ce)
def Xc (c : ℕ) : List Item := classList c false ce.blocks (outsC ce)
def Yc (c : ℕ) : List Item := classList c true ce.blocks (outsC ce)
def valAt (l : List Item) (n : ℕ) : ℤ := ((l.filter fun x => x.1 = n).map iv).sum
def cpsC : List CPE := cpList ce.coords (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq)
def kOf (c : ℕ) (e : CPE) : ℤ := if c = 0 then e.k0 else if c = 1 then e.k1 else e.k2
def corrAt (c n : ℕ) : ℤ := (((cpsC ce).filter fun e => e.code = n).map (kOf c)).sum
def Vc (c n : ℕ) : ℤ := corrAt ce c n - cmS ce * valAt (Xc ce c) n - clS ce * valAt (Yc ce c) n
def codesC : Finset ℕ :=
  (((Xc ce 0 ++ Xc ce 1 ++ Xc ce 2 ++ Yc ce 0 ++ Yc ce 1 ++ Yc ce 2).map Prod.fst) ++ (cpsC ce).map CPE.code).toFinset
def cpCodes : Finset ℕ := ((cpsC ce).map CPE.code).toFinset
def kapN (c n : ℕ) : ℝ := ((Vc ce c n : ℝ) - if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) else 0) / Tsc ce
def cpc (a b : Fin ce.coords.length) : ℕ := pc (ce.coords.get a).code (ce.coords.get b).code
noncomputable def ctC : BT Coord := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
noncomputable def ntC : BT NormE := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
noncomputable def UC : List Ev := mergeEv ((cpsC ce).map evCP) (ce.splits.map (evSplit (ctC ce) (ntC ce)))
def bndE (e : Ev) : ℝ := (e.bnd : ℝ) / 2 ^ EB
variable (bd : Base)
def Z0W : Matrix (Fin ce.coords.length) (Fin ce.coords.length) ℝ :=
  Matrix.of fun a b => ∑ d : Fin ce.coords.length,
    ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) * ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)
def uVec (r : URow) (x : Fin ce.blocks.length × Fin 1000) : ℝ :=
  if (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n then Real.sqrt (r.k / ce.Smom) * fint r.r.2 x.2 else 0
def ZuW (c : Fin 3) : Matrix (Fin (uRows ce c).length) (Fin (uRows ce c).length) ℝ :=
  Matrix.of fun i l => ∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x
def lVec (blk : Block) (r : LRow) (d : Fin 1000) : ℝ :=
  if (d : ℕ) < blk.n then Real.sqrt (blk.k * ce.DL / ce.Sloc) * fint r.A d else 0
def HW (c : Fin 3) : (b : Fin ((locB ce c).length + 1)) → Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ :=
  Fin.cases (motive := fun b => Matrix (Fin (nlC ce c b)) (Fin (nlC ce c b)) ℝ)
    (Matrix.of fun _ _ => dy (lget (0, 0) ce.lam c) / 2)
    fun b => Matrix.of fun p q => ∑ d : Fin 1000,
      lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get p) d * lVec ce (locB ce c)[b] ((lRows (locB ce c)[b]).get q) d
def sW (a b : Fin ce.coords.length) : ℝ := (Vc ce 2 (cpc ce a b) : ℝ) / Tsc ce
def kapW (c : Fin 3) : Sym2 K24 →₀ ℝ := ∑ n ∈ codesC ce, Finsupp.single (dp n) (kapN ce c n)
open Classical in
def BW (_c : Fin 3) (t : Sym2 K24) : ℝ :=
  if h : ∃ e ∈ UC ce, dp e.code = t ∧ PSmall 45 e.code then bndE (Classical.choose h) else 0
def betaW : ℝ :=
  (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
    ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0
theorem Z0W_psd : (Z0W ce).PosSemidef := gram_psd _
theorem ZuW_psd (c : Fin 3) : (ZuW ce c).PosSemidef := gram_psd (fun i => uVec ce ((uRows ce c).get i))
theorem HW_psd (hs : StructOK ce) (c : Fin 3) (b : Fin ((locB ce c).length + 1)) : (HW ce c b).PosSemidef := by
  refine Fin.cases ?_ (fun b => ?_) b
  · have hl : 0 ≤ dy (lget (0, 0) ce.lam c) / 2 := by
      have h0 : 0 ≤ (lget (0, 0) ce.lam c).1 := by
        have : ∀ (l : List (ℤ × ℕ)) (k : ℕ), (∀ x ∈ l, 0 ≤ x.1) → 0 ≤ (lget (0, 0) l k).1 := by
          intro l
          induction l with
          | nil => intro k _; cases k <;> simp [lget]
          | cons x l ih =>
            intro k hl
            cases k with
            | zero => exact hl x List.mem_cons_self
            | succ k => exact ih k fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact this _ _ hs.lam
      unfold dy; positivity
    have := gram_psd (ι := Fin (nlC ce c 0)) (κ := Fin 1)
      (fun _ _ => Real.sqrt (dy (lget (0, 0) ce.lam c) / 2))
    have hl' : (0 : ℝ) ≤ (dy (lget (0, 0) ce.lam c) : ℝ) / 2 := by exact_mod_cast hl
    have e : HW ce c 0 = Matrix.of fun (i j : Fin (nlC ce c 0)) => ∑ _k : Fin 1,
        Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) * Real.sqrt ((dy (lget (0, 0) ce.lam c) : ℝ) / 2) := by
      ext i j
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt hl']
      rfl
    rw [e]; exact this
  · exact gram_psd _
theorem check_coordsOK (hc : check ce = true) : coordsOK ce.QO ce.coords = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2
theorem cpCodes_eq (hs : StructOK ce) : cpCodes ce = (pairCodes ce.coords).toFinset := by
  unfold cpCodes cpsC; rw [cpList_codes _ _ hs.orow]
theorem cpCodes_sub : cpCodes ce ⊆ codesC ce := by
  intro n hn
  unfold cpCodes at hn; unfold codesC
  rw [List.mem_toFinset] at hn ⊢
  exact List.mem_append_right _ hn
theorem coef_split (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)
        else 0) + ∑ c, (kapW ce c).sum fun t k => k * ι c t := by
  have hA : ∀ c : Fin 3, ((kapW ce c).sum fun t k => k * ι c t) =
      ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) := by
    intro c
    unfold kapW
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
  simp only [hA]
  have hB : ∀ c : Fin 3, ∑ n ∈ codesC ce, kapN ce c n * ι c (dp n) =
      ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    intro c
    have e : ∀ n, kapN ce c n * ι c (dp n) = (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) -
        (if n ∈ cpCodes ce then (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) else 0) := by
      intro n; unfold kapN; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (cpCodes_sub ce)]
  simp only [hB, Finset.sum_sub_distrib]
  have hsorted := coordsOK_sorted' (check_coordsOK ce hc)
  have hP : ∀ x ∈ ce.coords, x.code < PM := fun x hx => (hs.codes.2.1 x hx).lt_PM
  have hC : ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, if a ≤ b then
        sW ce a b * ∑ c : Fin 3, ι c s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) else 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [cpCodes_eq ce hs, List.sum_toFinset _ (pairCodes_nodup _ hsorted hP), pairCodes, List.map_map]
    refine (Eq.trans ?_ (pairs_sum (fun x y => (Vc ce 2 (pc x.code y.code) : ℝ) / Tsc ce *
      ∑ c : Fin 3, ι c (dp (pc x.code y.code))) ce.coords)).trans ?_
    · rfl
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a ≤ b
    · rw [if_pos hab, if_pos hab, dp_pc (hP _ (List.get_mem _ _)) (hP _ (List.get_mem _ _))]
      rfl
    · rw [if_neg hab, if_neg hab]
  have hS : (∑ a, ∑ b, if a ≤ b then sW ce a b * ∑ c : Fin 3,
      ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0) =
      ∑ c : Fin 3, ∑ n ∈ cpCodes ce, (Vc ce 2 n : ℝ) / Tsc ce * ι c (dp n) := by
    rw [hC]; rfl
  rw [hS]
  ring
end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundDefs
section Src_Distinct67_WPF_SoundBounds
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
variable (ce : Cert) (bd : Base)
theorem check_parts (hc : check ce = true) :
    (UC ce).all evOK = true ∧ alignOK (UC ce) (Xc ce 0) = true ∧ alignOK (UC ce) (Xc ce 1) = true ∧
      alignOK (UC ce) (Xc ce 2) = true ∧ alignOK (UC ce) (Yc ce 0) = true ∧ alignOK (UC ce) (Yc ce 1) = true ∧
      alignOK (UC ce) (Yc ce 2) = true ∧ normsOK ce.QO (ctC ce) ce.norms = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2⟩
theorem TS_of (hs : StructOK ce) : ∀ b ∈ ce.blocks, ∀ g ∈ b.groups ++ b.rest, TS g.u :=
  fun b hb g hg t ht => hs.codes.1 b hb g hg t ht
theorem outs_codes (hs : StructOK ce) : ∀ o ∈ outsC ce, ∀ x ∈ o, PSmall 45 x.1 := by
  intro o ho
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
  exact blockOut_codes ce b hs.codes.2.2.2 (TS_of ce hs b hb)
theorem cps_code_small (hs : StructOK ce) : ∀ c ∈ cpsC ce, PSmall 45 c.code := by
  intro c hc
  obtain ⟨x, hx, y, hy, h, -⟩ := cpList_mem ce.coords ce.coords (fun d hd => hd) _ c hc
  rw [h]
  exact ⟨x.code, y.code, (hs.codes.2.1 x hx).mono (by norm_num [dB]), (hs.codes.2.1 y hy).mono (by norm_num [dB]), rfl⟩
theorem codes_props (hc : check ce = true) (hs : StructOK ce) :
    ∀ n ∈ codesC ce, PSmall 45 n ∧ ∃ e ∈ UC ce, e.code = n := by
  obtain ⟨-, a0, a1, a2, b0, b1, b2, -⟩ := check_parts ce hc
  have hX : ∀ (c : ℕ) (l : Bool), ∀ x ∈ classList c l ce.blocks (outsC ce), PSmall 45 x.1 :=
    fun c l => classList_codes _ c l _ _ (outs_codes ce hs)
  intro n hn
  unfold codesC at hn
  rw [List.mem_toFinset] at hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    simp only [List.mem_append] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · exact ⟨hX 0 false x hx, alignOK_mem _ _ a0 x hx⟩
    · exact ⟨hX 1 false x hx, alignOK_mem _ _ a1 x hx⟩
    · exact ⟨hX 2 false x hx, alignOK_mem _ _ a2 x hx⟩
    · exact ⟨hX 0 true x hx, alignOK_mem _ _ b0 x hx⟩
    · exact ⟨hX 1 true x hx, alignOK_mem _ _ b1 x hx⟩
    · exact ⟨hX 2 true x hx, alignOK_mem _ _ b2 x hx⟩
  · obtain ⟨c, hcp, rfl⟩ := List.mem_map.mp hn
    refine ⟨cps_code_small ce hs c hcp, ?_⟩
    exact mergeEv_code_left _ _ (evCP c) (List.mem_map_of_mem hcp)
theorem support_sub (c : Fin 3) {t : Sym2 K24} (ht : t ∈ (kapW ce c).support) : ∃ n ∈ codesC ce, dp n = t := by
  by_contra hne
  push_neg at hne
  apply Finsupp.mem_support_iff.mp ht
  unfold kapW
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finsupp.single_apply, if_neg (hne n hn)]
theorem keyKern_zero : (toProgramme bd ce).keyKern 0 = 1 := by
  unfold Programme.keyKern; exact Finsupp.prod_zero_index
theorem msq_zero : (toProgramme bd ce).msq 0 = 1 := by
  unfold Programme.msq; rw [keyKern_zero]; exact pairing_one_one
theorem keyLen_kd (n : ℕ) : (toProgramme bd ce).keyLen (kd n) = (len16 n : ℝ) / 20 := by
  unfold Programme.keyLen
  rw [len16_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (kd n i : ℝ) * (((flen16 i : ℚ) / 20 : ℚ) : ℝ) = _
  push_cast; ring
theorem keyLen_le (n : ℕ) (h : len16 n ≤ 20) : (toProgramme bd ce).keyLen (kd n) ≤ 1 := by
  rw [keyLen_kd]
  have : (len16 n : ℝ) ≤ 20 := by exact_mod_cast h
  linarith
theorem lget_zero_headD {α : Type} (d : α) (l : List α) : lget d l 0 = l.headD d := by cases l <;> rfl
theorem msq_coord (hm : MomentHyp bd ce) {x : Coord} (hx : x ∈ ce.coords) :
    (toProgramme bd ce).msq (kd x.code) =
      ((x.orow.headD (0, 0)).1 : ℝ) * 2 ^ (x.orow.headD (0, 0)).2 / ce.QO := by
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hx
  have h := hm.oval a a le_rfl
  rw [Nat.sub_self, lget_zero_headD] at h
  exact h
theorem le_sq_of_fact {QO : ℕ} (hQO : 0 < QO) {p : ℤ} {t m e : ℕ} (hp : 0 ≤ p)
    (h : Int.toNat p * 2 ^ (t + 2 * e) ≤ m * m * QO) : (p : ℝ) * 2 ^ t / QO ≤ ((m : ℝ) / 2 ^ e) ^ 2 := by
  have h' : (p : ℝ) * 2 ^ t * 4 ^ e ≤ (m : ℝ) * m * QO := by
    have : ((Int.toNat p * 2 ^ (t + 2 * e) : ℕ) : ℝ) ≤ ((m * m * QO : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [show ((p.toNat : ℕ) : ℝ) = (p : ℝ) by exact_mod_cast Int.toNat_of_nonneg hp, pow_add, pow_mul] at this
    norm_num at this
    linarith
  have hq : (0 : ℝ) < QO := by exact_mod_cast hQO
  rw [div_le_iff₀ hq, div_pow, ← pow_mul, show (2 : ℝ) ^ (e * 2) = 4 ^ e by rw [pow_mul']; norm_num]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith
theorem side_coord (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {x : Coord}
    (hx : x ∈ ce.coords) : (toProgramme bd ce).SideOK (kd x.code) (((x.m : ℝ) / 2 ^ x.e) ^ 2) := by
  obtain ⟨h0, h1, -, h3⟩ := coordsOK_facts' (check_coordsOK ce hc) x hx
  refine ⟨by positivity, keyLen_le ce bd _ h3, Or.inl ?_⟩
  rw [msq_coord ce bd hm hx]
  exact le_sq_of_fact hs.dims.2.2.2.2.2.2.1 h0 h1
theorem side_empty {m e : ℕ} (h : 2 ^ e ≤ m) : (toProgramme bd ce).SideOK (kd 0) (((m : ℝ) / 2 ^ e) ^ 2) := by
  have hk : kd 0 = 0 := by ext i; simp [kd, dg]
  have hk2 : (kd 0 : Key (toProgramme bd ce).nF) = 0 := hk
  rw [hk2]
  refine ⟨by positivity, ?_, Or.inl ?_⟩
  · show (toProgramme bd ce).keyLen 0 ≤ 1
    unfold Programme.keyLen
    exact by simp
  · have : (1 : ℝ) ≤ (m : ℝ) / 2 ^ e := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h
    calc (toProgramme bd ce).msq 0 = 1 := msq_zero ce bd
      _ ≤ ((m : ℝ) / 2 ^ e) ^ 2 := by nlinarith
def halfK (K : K24) : K24 := Finsupp.equivFunOnFinite.symm fun i => K i / 2
theorem halfK_apply (K : K24) (i : Fin 28) : halfK K i = K i / 2 := rfl
theorem halfK_add {K : K24} (h : ∀ i, 2 ∣ K i) : halfK K + halfK K = K := by
  ext i; rw [Finsupp.add_apply, halfK_apply]
  obtain ⟨k, hk⟩ := h i; rw [hk]; omega
theorem side_norm (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {nm : NormE}
    (hn : nm ∈ ce.norms) : (toProgramme bd ce).SideOK (kd nm.code) (((nm.m : ℝ) / 2 ^ nm.e) ^ 2) := by
  have hf := normsOK_facts _ _ ce.norms (check_parts ce hc).2.2.2.2.2.2.2 nm hn
  obtain ⟨-, hl, h2, h4⟩ := hf
  refine ⟨by positivity, keyLen_le ce bd _ hl, ?_⟩
  by_cases hk : nm.kind = 2
  · left
    obtain ⟨hp, hle⟩ := h2 hk
    rw [hm.msq nm hn hk]
    rcases Nat.eq_zero_or_pos nm.qn with hq | hq
    · rw [hq]; simp; positivity
    · have h' := le_sq_of_fact (t := 0) hq hp (by simpa using hle)
      simpa using h'
  · right
    obtain ⟨-, hcode, hla, hlb, hprod⟩ := h4 hk
    obtain ⟨hia, hib, hea, heb⟩ := hs.even nm hn hk
    have hia' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia).orow ≠ [] := hia
    have hib' : (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib).orow ≠ [] := hib
    have hea' : ∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia).code i := hea
    have heb' : ∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib).code i := heb
    have hamem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 nm.ia with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hia'
    have hbmem : btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib ∈ ce.coords := by
      rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 nm.ib with h | h
      · exact h
      · exact absurd (by unfold ctC; rw [h]) hib'
    clear hia hib hea heb
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ia = a at hcode hla hprod hia' hea' hamem
    generalize btGet ⟨0, 1, 0, []⟩ (ctC ce) 10 nm.ib = b at hcode hlb hprod hib' heb' hbmem
    have hea := hea'
    have heb := heb'
    have sa := hs.codes.2.1 a hamem
    have sb := hs.codes.2.1 b hbmem
    have sg := hs.codes.2.2.1 nm hn
    have e1 := (kd_add sg sg (by norm_num [dB])).1
    have e2 := (kd_add sa sb (by norm_num [dB])).1
    have hsum : kd nm.code + kd nm.code = kd a.code + kd b.code := by
      rw [← e1, ← e2, ← hcode, two_mul]
    have hG : (kd nm.code : K24) = halfK (kd a.code) + halfK (kd b.code) := by
      ext i
      have := congrArg (fun K : K24 => K i) hsum
      simp only [Finsupp.add_apply] at this
      rw [Finsupp.add_apply, halfK_apply, halfK_apply]
      obtain ⟨k, hk⟩ := hea i; obtain ⟨k', hk'⟩ := heb i
      omega
    refine ⟨halfK (kd a.code), halfK (kd b.code), hG, ?_, ?_, ?_⟩
    · have h1 := keyLen_le ce bd _ hla
      have h2 : (toProgramme bd ce).keyLen ((halfK (kd a.code) + halfK (kd a.code) : K24)) =
          (toProgramme bd ce).keyLen (halfK (kd a.code)) + (toProgramme bd ce).keyLen (halfK (kd a.code)) :=
        (toProgramme bd ce).keyLen_add _ _
      rw [halfK_add hea] at h2; linarith
    · have h1 := keyLen_le ce bd _ hlb
      have h2 : (toProgramme bd ce).keyLen ((halfK (kd b.code) + halfK (kd b.code) : K24)) =
          (toProgramme bd ce).keyLen (halfK (kd b.code)) + (toProgramme bd ce).keyLen (halfK (kd b.code)) :=
        (toProgramme bd ce).keyLen_add _ _
      rw [halfK_add heb] at h2; linarith
    · show (toProgramme bd ce).msq ((halfK (kd a.code) + halfK (kd a.code) : K24)) *
        (toProgramme bd ce).msq ((halfK (kd b.code) + halfK (kd b.code) : K24)) ≤ _
      rw [halfK_add hea, halfK_add heb, msq_coord ce bd hm hamem, msq_coord ce bd hm hbmem]
      obtain ⟨ha0, -, -, -⟩ := coordsOK_facts' (check_coordsOK ce hc) a hamem
      obtain ⟨hb0, -, -, -⟩ := coordsOK_facts' (check_coordsOK ce hc) b hbmem
      have hQO : (0 : ℝ) < ce.QO := by exact_mod_cast hs.dims.2.2.2.2.2.2.1
      have h' : ((a.orow.headD (0, 0)).1 : ℝ) * ((b.orow.headD (0, 0)).1 : ℝ) *
          2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) * 16 ^ nm.e ≤
          (nm.m : ℝ) * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) := by
        have hN : Int.toNat (a.orow.headD (0, 0)).1 * Int.toNat (b.orow.headD (0, 0)).1 *
            2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) * 16 ^ nm.e ≤
            nm.m * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) := by
          have e16 : (16 : ℕ) ^ nm.e = 2 ^ (4 * nm.e) := by rw [pow_mul]; norm_num
          rw [e16, mul_assoc _ (2 ^ _), ← pow_add]; exact hprod
        have := (Nat.cast_le (α := ℝ)).mpr hN
        push_cast at this
        rwa [show ((Int.toNat (a.orow.headD (0, 0)).1 : ℕ) : ℝ) = ((a.orow.headD (0, 0)).1 : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg ha0,
          show ((Int.toNat (b.orow.headD (0, 0)).1 : ℕ) : ℝ) = ((b.orow.headD (0, 0)).1 : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg hb0] at this
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      calc ((a.orow.headD (0, 0)).1 : ℝ) * 2 ^ (a.orow.headD (0, 0)).2 * (((b.orow.headD (0, 0)).1 : ℝ) *
            2 ^ (b.orow.headD (0, 0)).2) = ((a.orow.headD (0, 0)).1 : ℝ) * ((b.orow.headD (0, 0)).1 : ℝ) *
            2 ^ ((a.orow.headD (0, 0)).2 + (b.orow.headD (0, 0)).2) := by rw [pow_add]; ring
        _ ≤ (nm.m : ℝ) * nm.m * (nm.m * nm.m) * (ce.QO * ce.QO) / 16 ^ nm.e := by
            rw [le_div_iff₀ (by positivity)]; exact h'
        _ = (((nm.m : ℝ) / 2 ^ nm.e) ^ 2) ^ 2 * (ce.QO * ce.QO) := by
            rw [show (16 : ℝ) ^ nm.e = ((2 : ℝ) ^ nm.e) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            field_simp
theorem side_of (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) (k i : ℕ) :
    Small 15 (sideOf (ctC ce) (ntC ce) k i).1 ∧
      (toProgramme bd ce).SideOK (kd (sideOf (ctC ce) (ntC ce) k i).1)
        ((((sideOf (ctC ce) (ntC ce) k i).2.1 : ℕ) / 2 ^ (sideOf (ctC ce) (ntC ce) k i).2.2 : ℝ) ^ 2) := by
  unfold sideOf
  by_cases h0 : k = 0
  · rw [show Nat.beq k 0 = true from Nat.beq_eq.mpr h0, cond_true]
    exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
  rw [show Nat.beq k 0 = false from by
    rcases h' : Nat.beq k 0 with _ | _
    · rfl
    · exact absurd (Nat.beq_eq.mp h') h0, cond_false]
  by_cases h1 : k = 1
  · rw [show Nat.beq k 1 = true from Nat.beq_eq.mpr h1, cond_true]
    dsimp only
    rcases btGet_mkBT_mem ⟨0, 1, 0, []⟩ ce.coords 10 i with h | h
    · exact ⟨hs.codes.2.1 _ h, side_coord ce bd hs hm hc h⟩
    · unfold ctC; rw [h]; exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
  · rw [show Nat.beq k 1 = false from by
      rcases h' : Nat.beq k 1 with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h1, cond_false]
    dsimp only
    rcases btGet_mkBT_mem ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms 10 i with h | h
    · exact ⟨hs.codes.2.2.1 _ h, side_norm ce bd hs hm hc h⟩
    · unfold ntC; rw [h]; exact ⟨small_zero _, side_empty ce bd (by norm_num)⟩
theorem bnd_eq (m1 e1 m2 e2 : ℕ) (h : e1 + e2 ≤ EB) :
    ((Nat.mul (Nat.mul m1 m2) (Nat.shiftLeft 1 (Nat.sub EB (Nat.add e1 e2))) : ℕ) : ℝ) / 2 ^ EB =
      ((m1 : ℝ) / 2 ^ e1) * ((m2 : ℝ) / 2 ^ e2) := by
  rw [shiftLeft_one, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  have e : (2 : ℝ) ^ EB = 2 ^ (EB - (e1 + e2)) * 2 ^ e1 * 2 ^ e2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp
theorem bound_cp (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {c : CPE} (hcp : c ∈ cpsC ce)
    {e : Ev} (hcode : e.code = c.code) (hcpe : e.cp = true) (hma : e.ma = c.ma) (hea : e.ea = c.ea)
    (hmb : e.mb = c.mb) (heb : e.eb = c.eb) (hok : evOK e = true) :
    (toProgramme bd ce).BoundOK (dp e.code) (bndE e) := by
  obtain ⟨x, hx, y, hy, h, h1, h2, h3, h4⟩ := cpList_mem ce.coords ce.coords (fun d hd => hd) _ c hcp
  unfold evOK at hok
  rw [hcpe, cond_true, Nat.ble_eq, Nat.add_eq] at hok
  have hb : bndE e = ((x.m : ℝ) / 2 ^ x.e) * ((y.m : ℝ) / 2 ^ y.e) := by
    unfold bndE Ev.bnd
    rw [hcpe, cond_true, hma, hmb, hea, heb, ← h1, ← h2, ← h3, ← h4]
    exact bnd_eq _ _ _ _ (by first | exact hok | (rw [hea, heb] at hok; exact hok))
  rw [hb, hcode, h, dp_pc ((hs.codes.2.1 x hx).lt_PM) ((hs.codes.2.1 y hy).lt_PM)]
  refine ⟨by positivity, kd x.code, kd y.code, kd x.code, kd y.code, _, _, rfl, rfl,
    side_coord ce bd hs hm hc hx, side_coord ce bd hs hm hc hy, ?_⟩
  exact le_of_eq (mul_pow _ _ _).symm
theorem bound_split (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {p : Split}
    (hP : PSmall 45 (evSplit (ctC ce) (ntC ce) p).code) (hok : evOK (evSplit (ctC ce) (ntC ce) p) = true) :
    (toProgramme bd ce).BoundOK (dp (evSplit (ctC ce) (ntC ce) p).code) (bndE (evSplit (ctC ce) (ntC ce) p)) := by
  obtain ⟨s1, o1⟩ := side_of ce bd hs hm hc p.k1 p.i1
  obtain ⟨s2, o2⟩ := side_of ce bd hs hm hc p.k2 p.i2
  set g1 := sideOf (ctC ce) (ntC ce) p.k1 p.i1
  set g2 := sideOf (ctC ce) (ntC ce) p.k2 p.i2
  have hcode : (evSplit (ctC ce) (ntC ce) p).code = p.code := rfl
  have hcp : (evSplit (ctC ce) (ntC ce) p).cp = false := rfl
  unfold evOK at hok
  rw [hcp, cond_false] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨-, hsum⟩, hle⟩ := hok
  have hsum' : p.code / PM + p.code % PM = g1.1 + g2.1 := Nat.beq_eq.mp hsum
  have hle' : g1.2.2 + g2.2.2 ≤ EB := Nat.ble_eq.mp hle
  have hb : bndE (evSplit (ctC ce) (ntC ce) p) = ((g1.2.1 : ℝ) / 2 ^ g1.2.2) * ((g2.2.1 : ℝ) / 2 ^ g2.2.2) :=
    bnd_eq _ _ _ _ hle'
  rw [hb]
  rw [hcode] at hP ⊢
  obtain ⟨a, c', ha, hc', hpc⟩ := hP
  obtain ⟨hmod, hdiv⟩ := pc_mod_div ha.lt_PM hc'.lt_PM
  have hdp : dp p.code = s(kd (max a c'), kd (min a c')) := by unfold dp; rw [hpc, hmod, hdiv]
  have hmx : Small 45 (max a c') := by rcases le_total a c' with h | h <;> simp [h, ha, hc']
  have hmn : Small 45 (min a c') := by rcases le_total a c' with h | h <;> simp [h, ha, hc']
  have hkey : kd (max a c') + kd (min a c') = kd g1.1 + kd g2.1 := by
    rw [← (kd_add hmx hmn (by norm_num)).1, ← (kd_add s1 s2 (by norm_num)).1]
    congr 1
    rw [← hsum', hpc, hmod, hdiv, Nat.add_comm]
  rw [hdp]
  refine ⟨by positivity, kd (max a c'), kd (min a c'), kd g1.1, kd g2.1, _, _, rfl, hkey, o1, o2, ?_⟩
  exact le_of_eq (mul_pow _ _ _).symm
theorem bound_event (hs : StructOK ce) (hm : MomentHyp bd ce) (hc : check ce = true) {e : Ev} (he : e ∈ UC ce)
    (hP : PSmall 45 e.code) : (toProgramme bd ce).BoundOK (dp e.code) (bndE e) := by
  have hok : evOK e = true := List.all_eq_true.mp (check_parts ce hc).1 e he
  rcases mergeEv_mem _ _ e he with h | h | ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h
    exact bound_cp ce bd hs hm hc hc' rfl rfl rfl rfl rfl rfl hok
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact bound_split ce bd hs hm hc hP hok
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    exact bound_cp ce bd hs hm hc hc' rfl rfl rfl rfl rfl rfl hok
theorem bounds_ok (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) (c : Fin 3) :
    ∀ t ∈ (kapW ce c).support, (toProgramme bd ce).BoundOK t (BW ce c t) := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := support_sub ce c ht
  obtain ⟨hP, e, he, hcode⟩ := codes_props ce hc hs n hn
  have h : ∃ e ∈ UC ce, dp e.code = dp n ∧ PSmall 45 e.code := ⟨e, he, by rw [hcode], by rw [hcode]; exact hP⟩
  unfold BW
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  have key := bound_event ce bd hs hm hc h1 h3
  rw [h2] at key
  exact key
end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundBounds
section Src_Distinct67_WPF_SoundTr
open Finset
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ
theorem lget_eq {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by rw [lget, lget_eq d l k]; rfl
theorem dotI_nil (v : List ℤ) : dotI [] v = 0 := rfl
theorem dotI_cons_nil (x : ℤ) (u : List ℤ) : dotI (x :: u) [] = 0 := rfl
theorem dotI_cons (x y : ℤ) (u v : List ℤ) : dotI (x :: u) (y :: v) = x * y + dotI u v := rfl
theorem dotI_eq_sum : ∀ (u v : List ℤ), dotI u v = ∑ k ∈ range u.length, u.getD k 0 * v.getD k 0
  | [], v => by simp [dotI_nil]
  | x :: u, [] => by simp [dotI_cons_nil]
  | x :: u, y :: v => by
    rw [dotI_cons, dotI_eq_sum u v, List.length_cons, sum_range_succ']
    simp [add_comm]
theorem dotI_append : ∀ (a b a' b' : List ℤ), a.length = b.length →
    dotI (a ++ a') (b ++ b') = dotI a b + dotI a' b'
  | [], [], a', b', _ => by simp [dotI_nil]
  | x :: a, y :: b, a', b', h => by
    simp only [List.cons_append, dotI_cons]
    rw [dotI_append a b a' b' (by simpa using h)]; ring
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
theorem dotI_flatten : ∀ (A B : List (List ℤ)), A.length = B.length →
    (∀ i < A.length, (A.getD i []).length = (B.getD i []).length) →
    dotI A.flatten B.flatten = ∑ i ∈ range A.length, dotI (A.getD i []) (B.getD i [])
  | [], [], _, _ => by simp [dotI_nil]
  | r :: A, s :: B, h1, h2 => by
    simp only [List.flatten_cons, List.length_cons]
    have h0 : r.length = s.length := by simpa using h2 0 (by simp)
    rw [dotI_append _ _ _ _ h0, dotI_flatten A B (by simpa using h1)
      (fun i hi => by simpa using h2 (i + 1) (by simp; omega)), sum_range_succ']
    simp [add_comm]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
theorem dotI_map_range (n : ℕ) (f g : ℕ → ℤ) :
    dotI ((List.range n).map f) ((List.range n).map g) = ∑ k ∈ range n, f k * g k := by
  rw [dotI_eq_sum]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp
theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (e : β) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
theorem WG_eq : WG = 400 := rfl
theorem dg_succ (B x k : ℕ) : dg B x (k + 1) = dg B (x / B) k := by
  unfold dg; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
theorem spread_state (B : ℕ) : ∀ j : ℕ,
    (Nat.rec (motive := fun _ => ℕ × ℕ) (B, 0)
      (fun _ p => (Nat.shiftRight p.1 wF, Nat.add (Nat.shiftLeft p.2 WG) (Nat.mod p.1 (Nat.shiftLeft 1 wF)))) j) =
      (B / BF ^ j, ∑ k ∈ range j, dg BF B k * (2 ^ WG) ^ (j - 1 - k))
  | 0 => by simp
  | j + 1 => by
    simp only
    rw [spread_state B j]
    refine Prod.ext ?_ ?_
    · show Nat.shiftRight (B / BF ^ j) wF = B / BF ^ (j + 1)
      rw [shr_eq, Nat.div_div_eq_div_mul, pow_succ BF j]; rfl
    · show Nat.add (Nat.shiftLeft (∑ k ∈ range j, dg BF B k * (2 ^ WG) ^ (j - 1 - k)) WG)
        (Nat.mod (B / BF ^ j) (Nat.shiftLeft 1 wF)) = _
      rw [shl_eq, shiftLeft_one, nmod, Nat.add_eq, sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, dg]
        rfl
theorem spread_eq (n B : ℕ) : spread n B = ∑ k ∈ range n, dg BF B k * (2 ^ WG) ^ (n - 1 - k) := by
  unfold spread; rw [spread_state]
theorem dg_rev {n A k : ℕ} (hk : k < n) : dg BF (rev wF n A) k = dg BF A (n - 1 - k) := by
  rw [rev_eq, wF_eq]
  have e : ∑ i ∈ range n, dg (2 ^ 78) A i * (2 ^ 78) ^ (n - 1 - i) =
      ∑ j ∈ range n, dg BF A (n - 1 - j) * BF ^ j := by
    refine (sum_range_reflect (fun i => dg BF A i * BF ^ (n - 1 - i)) n).symm.trans ?_
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    show dg BF A (n - 1 - j) * BF ^ (n - 1 - (n - 1 - j)) = _
    congr 2
    omega
  rw [e, dg_sum (B := BF) (by norm_num) (fun j => dg BF A (n - 1 - j)) n k hk
    (fun i _ => Nat.mod_lt _ (by norm_num))]
theorem spread_rev (n A : ℕ) : spread n (rev wF n A) = ∑ k ∈ range n, dg BF A k * (2 ^ WG) ^ k := by
  rw [spread_eq]
  refine Eq.trans ?_ (sum_range_reflect (fun k => dg BF A k * (2 ^ WG) ^ k) n)
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [dg_rev hk]
theorem dg_slot {W n m : ℕ} (hW : 0 < W) (c : ℕ → ℕ) (d : ℕ → ℕ → ℕ)
    (hc : ∀ k < n, ∑ a ∈ range m, c a * d a k < W) {k : ℕ} (hk : k < n) :
    dg W (∑ a ∈ range m, c a * ∑ j ∈ range n, d a j * W ^ j) k = ∑ a ∈ range m, c a * d a k := by
  have e : ∑ a ∈ range m, c a * ∑ j ∈ range n, d a j * W ^ j =
      ∑ j ∈ range n, (∑ a ∈ range m, c a * d a j) * W ^ j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  rw [e, dg_sum hW _ n k hk hc]
theorem gPack_eq : ∀ (Ss : List ℕ) (li : List ℤ), Ss.length = li.length →
    gPack Ss li = (∑ a ∈ range li.length, (li.getD a 0).toNat * Ss.getD a 0,
      ∑ a ∈ range li.length, (-(li.getD a 0)).toNat * Ss.getD a 0, ∑ a ∈ range li.length, li.getD a 0)
  | [], [], _ => rfl
  | S :: Ss, c :: li, h => by
    have ih := gPack_eq Ss li (by simpa using h)
    show (Int.casesOn (motive := fun _ => ℕ × ℕ × ℤ) c
        (fun m => (Nat.add (Nat.mul m S) (gPack Ss li).1, (gPack Ss li).2.1,
          Int.add (Int.ofNat m) (gPack Ss li).2.2))
        (fun m => ((gPack Ss li).1, Nat.add (Nat.mul (Nat.add m 1) S) (gPack Ss li).2.1,
          Int.add (Int.negSucc m) (gPack Ss li).2.2))) = _
    rw [ih]
    simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    cases c with
    | ofNat m =>
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Int.toNat_natCast]; ring
      · simp
      · simp only [Int.add_def, Int.ofNat_eq_natCast]; ring
    | negSucc m =>
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only [Nat.add_eq, Nat.mul_eq, Int.neg_negSucc]
        rw [show (((m + 1 : ℕ) : ℤ)).toNat = m + 1 from Int.toNat_natCast _]; ring
      · simp only [Int.add_def]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
theorem gInts_aux (s : ℤ) (w : ℕ) : ∀ (n P M : ℕ),
    (Nat.rec (motive := fun _ => ℕ → ℕ → List ℤ) (fun _ _ => [])
      (fun _ ih P M => Int.sub (Int.subNatNat (Nat.mod P (Nat.shiftLeft 1 w)) (Nat.mod M (Nat.shiftLeft 1 w)))
        (Int.mul (Int.ofNat offF) s) :: ih (Nat.shiftRight P w) (Nat.shiftRight M w)) n P M) =
      (List.range n).map fun k => ((dg (2 ^ w) P k : ℕ) : ℤ) - (dg (2 ^ w) M k : ℕ) - 2 ^ 33 * s
  | 0, _, _ => rfl
  | n + 1, P, M => by
    simp only
    rw [gInts_aux s w n, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [show ∀ a b : ℤ, Int.sub a b = a - b from fun _ _ => rfl,
        show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, Int.subNatNat_eq_coe,
        show Int.ofNat offF = ((2 ^ 33 : ℕ) : ℤ) by rw [offF_eq]; rfl]
      simp only [dg, pow_zero, Nat.div_one, nmod, shiftLeft_one]
      push_cast; ring
    · refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, dg_succ, shr_eq]
theorem gInts_eq (n : ℕ) (g : ℕ × ℕ × ℤ) : gInts n g = (List.range n).map fun k =>
    ((dg (2 ^ WG) g.1 k : ℕ) : ℤ) - (dg (2 ^ WG) g.2.1 k : ℕ) - 2 ^ 33 * g.2.2 :=
  gInts_aux g.2.2 WG n g.1 g.2.1
def gv (rows : List ℕ) (n : ℕ) (li : List ℤ) (k : ℕ) : ℤ := ∑ a ∈ range n, li.getD a 0 * fint (rows.getD a 0) k
theorem gRow_eq {n : ℕ} {rows : List ℕ} {li : List ℤ} (hn : n ≤ 1000) (hrl : rows.length = n)
    (hr : ∀ A ∈ rows, rowOK n A = true) (hll : li.length = n) (hlb : ∀ x ∈ li, x.natAbs < 2 ^ 350) :
    gInts n (gPack (rows.map fun A => spread n (rev wF n A)) li) = (List.range n).map (gv rows n li) := by
  rw [gPack_eq _ _ (by simp [hrl, hll]), gInts_eq]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [hll]
  have hS : ∀ a ∈ range n, (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j := by
    intro a ha
    rw [mem_range] at ha
    rw [getD_map_lt _ _ 0 0 (by omega), spread_rev]
  have hd : ∀ a < n, ∀ j < n, dg BF (rows.getD a 0) j < 2 ^ 34 := fun a ha j hj =>
    (rowOK_digits (hr _ (getD_mem _ _ (by omega)))).2 j hj
  have hab : ∀ a < n, (li.getD a 0).natAbs < 2 ^ 350 := fun a ha => hlb _ (getD_mem _ _ (by omega))
  have hbound : ∀ c : ℕ → ℕ, (∀ a < n, c a < 2 ^ 350) →
      ∀ j < n, ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j < 2 ^ WG := by
    intro c hc j hj
    calc ∑ a ∈ range n, c a * dg BF (rows.getD a 0) j ≤ ∑ _a ∈ range n, 2 ^ 350 * 2 ^ 34 := by
          refine sum_le_sum fun a ha => ?_
          rw [mem_range] at ha
          exact Nat.mul_le_mul (hc a ha).le (hd a ha j hj).le
      _ = n * 2 ^ 384 := by rw [sum_const, card_range, smul_eq_mul, ← pow_add]
      _ ≤ 1000 * 2 ^ 384 := Nat.mul_le_mul_right _ hn
      _ < 2 ^ 16 * 2 ^ 384 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ WG := by rw [← pow_add, WG_eq]
  have hP : ∑ a ∈ range n, (li.getD a 0).toNat * (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ a ∈ range n, (li.getD a 0).toNat * ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j :=
    sum_congr rfl fun a ha => by rw [hS a ha]
  have hM : ∑ a ∈ range n, (-(li.getD a 0)).toNat * (rows.map fun A => spread n (rev wF n A)).getD a 0 =
      ∑ a ∈ range n, (-(li.getD a 0)).toNat * ∑ j ∈ range n, dg BF (rows.getD a 0) j * (2 ^ WG) ^ j :=
    sum_congr rfl fun a ha => by rw [hS a ha]
  rw [hP, hM, dg_slot (by positivity) _ _ (hbound _ fun a ha => by have := hab a ha; omega) hk,
    dg_slot (by positivity) _ _ (hbound _ fun a ha => by have := hab a ha; omega) hk]
  unfold gv fint
  push_cast
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := Int.toNat_sub_toNat_neg (li.getD a 0)
  linear_combination ((dg BF (rows.getD a 0) k : ℕ) : ℤ) * h
theorem trN2_eq {n : ℕ} {rows : List ℕ} {LN DN : List (List ℤ)} (hn : n ≤ 1000) (hrl : rows.length = n)
    (hr : ∀ A ∈ rows, rowOK n A = true) (hLl : LN.length = 6) (hLr : ∀ r ∈ LN, r.length = n)
    (hLb : ∀ r ∈ LN, ∀ x ∈ r, x.natAbs < 2 ^ 350) (hDl : DN.length = 6) (hDr : ∀ r ∈ DN, r.length = 6) :
    trN2 n rows LN DN = ∑ i ∈ range 6, ∑ j ∈ range 6, (DN.getD i []).getD j 0 *
      ∑ k ∈ range n, gv rows n (LN.getD i []) k * gv rows n (LN.getD j []) k := by
  unfold trN2
  simp only
  have hG : (LN.map fun li => gInts n (gPack (rows.map fun A => spread n (rev wF n A)) li)) =
      LN.map fun li => (List.range n).map (gv rows n li) :=
    List.map_congr_left fun li hli => gRow_eq hn hrl hr (hLr li hli) (hLb li hli)
  rw [hG, List.map_map]
  have hGG : ((fun gi => (LN.map fun li => (List.range n).map (gv rows n li)).map fun gj => dotI gi gj) ∘
      fun li => (List.range n).map (gv rows n li)) =
      fun li => LN.map fun lj => ∑ k ∈ range n, gv rows n li k * gv rows n lj k := by
    funext li
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun lj _ => ?_
    simp only [Function.comp_apply, dotI_map_range]
  rw [hGG, dotI_flatten _ _ (by simp [hDl, hLl]) ?_, hDl]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [getD_map_lt _ _ [] [] (by omega), dotI_eq_sum, hDr _ (getD_mem _ _ (by omega))]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [getD_map_lt _ _ [] 0 (by omega)]
  · intro i hi
    rw [getD_map_lt _ _ [] [] (by omega), hDr _ (getD_mem _ _ hi), List.length_map, hLl]
theorem sum_rev3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun a _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := sum_congr rfl fun c _ => sum_comm
theorem sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := sum_comm
theorem trace_alg {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ] (F : ι → δ → ℝ) (L : κ → ι → ℝ)
    (E : κ → κ → ℝ) :
    ∑ a, ∑ b, (∑ d, F a d * F b d) * ∑ l, (∑ i, L i a * E i l) * L l b =
      ∑ i, ∑ l, E i l * ∑ d, (∑ a, L i a * F a d) * (∑ b, L l b * F b d) := by
  have h1 : ∀ a b, (∑ d, F a d * F b d) * ∑ l, (∑ i, L i a * E i l) * L l b =
      ∑ l, ∑ i, (∑ d, F a d * F b d) * (L i a * E i l * L l b) := by
    intro a b
    generalize (∑ d, F a d * F b d) = Z
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul, mul_sum]
  have h2 : ∀ i l, E i l * ∑ d, (∑ a, L i a * F a d) * (∑ b, L l b * F b d) =
      ∑ a, ∑ b, (∑ d, F a d * F b d) * (L i a * E i l * L l b) := by
    intro i l
    simp only [sum_mul, mul_sum]
    rw [sum_rev3]
    refine sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun d _ => ?_
    ring
  simp only [h1, h2]
  exact sum_comm4 _
variable (ce : Cert) (bd : Base)
theorem check_blocks (hc : check ce = true) : ce.blocks.all (blockOK ce) = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
theorem check_dinv (hc : check ce = true) : dinvOK ce.QDD ce.QD ce.DDN ce.DN = true := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2
theorem y1m_facts (hc : check ce = true) (hs : StructOK ce) :
    ce.coords.length ≤ 1000 ∧ ∀ A ∈ ce.y1m, rowOK ce.coords.length A = true := by
  obtain ⟨hne, -, hmom, -, hn, -, hg, hyl⟩ := hs.z0
  have hb0 : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    cases h : ce.blocks with
    | nil => exact absurd h hne
    | cons b l => simp
  have hok : blockOK ce (ce.blocks.headD dfltBlock) = true := List.all_eq_true.mp (check_blocks ce hc) _ hb0
  refine ⟨?_, ?_⟩
  · have := (hs.mom _ hb0 hmom).2.1
    omega
  · intro A hA
    have hA' : A ∈ (ce.coords.zip ce.y1m).map Prod.snd := by
      rw [List.map_snd_zip (by omega)]; exact hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA'
    have hmem : ((0 : ℕ), [(false, p.1.code, (0 : ℕ))], [p.2]) ∈ (ce.blocks.headD dfltBlock).groups.map
        (fun g => (g.lo, g.u.map (fun t => (t.neg, t.A, t.C)), g.rows)) := by
      rw [hg]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨g, hgm, hgeq⟩ := List.mem_map.mp hmem
    have hrows : g.rows = [p.2] := congrArg (fun x => x.2.2) hgeq
    unfold blockOK at hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    have := (hok.1.1 g (List.mem_append_left _ hgm)).1 p.2 (by rw [hrows]; simp)
    rwa [hn] at this
theorem dinvOK_spec {QDD QD : ℕ} {DDN DN : List (List ℤ)} (h : dinvOK QDD QD DDN DN = true) {i j : ℕ}
    (hi : i < 6) (hj : j < 6) :
    dotI (DDN.getD i []) (DN.map fun r => r.getD j 0) = if i = j then ((QDD * QD : ℕ) : ℤ) else 0 := by
  unfold dinvOK at h
  rw [List.all_eq_true] at h
  have h1 := h i (by simp; omega)
  rw [List.all_eq_true] at h1
  have h2 := h1 j (by simp; omega)
  rw [decide_eq_true_eq] at h2
  rw [h2]
  cases hb : Nat.beq i j
  · rw [if_neg (Nat.ne_of_beq_eq_false hb)]; rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true hb)]; rfl
theorem dinv_eq (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce) :
    (toProgramme bd ce).Dmat⁻¹ = Matrix.of fun i l : Fin (toProgramme bd ce).K =>
      ((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD := by
  obtain ⟨-, -, hDl, hDr, hDDl, hDDr, -, -, hQD, hQDD, -, -⟩ := hs.dims
  have hD : (toProgramme bd ce).Dmat = Matrix.of fun i l : Fin (toProgramme bd ce).K =>
      ((lget 0 (lget [] ce.DDN i) l : ℤ) : ℝ) / ce.QDD := by
    ext i l; exact hm.dmat i l
  rw [hD]
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, lget_eq]
  have hi : (i : ℕ) < 6 := i.2
  have hj : (j : ℕ) < 6 := j.2
  have h := dinvOK_spec (check_dinv ce hc) hi hj
  rw [dotI_eq_sum, hDDr _ (getD_mem _ _ (by omega))] at h
  have h' : ∑ k : Fin (toProgramme bd ce).K, (ce.DDN.getD i []).getD k 0 * (ce.DN.getD k []).getD j 0 =
      if (i : ℕ) = j then ((ce.QDD * ce.QD : ℕ) : ℤ) else 0 := by
    rw [← h, Finset.sum_range]
    exact sum_congr rfl fun k _ => by
      have hk : (k : ℕ) < 6 := k.2
      rw [getD_map_lt _ _ [] 0 (by omega)]
  have hQ : (ce.QDD : ℝ) * ce.QD ≠ 0 := by positivity
  have e : ∑ k : Fin (toProgramme bd ce).K, (((ce.DDN.getD i []).getD k 0 : ℤ) : ℝ) / ce.QDD *
      ((((ce.DN.getD k []).getD j 0 : ℤ) : ℝ) / ce.QD) =
      ((∑ k : Fin (toProgramme bd ce).K, (ce.DDN.getD i []).getD k 0 * (ce.DN.getD k []).getD j 0 : ℤ) : ℝ) /
        (ce.QDD * ce.QD) := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [e, h']
  by_cases hij : i = j
  · rw [if_pos (congrArg Fin.val hij), if_pos hij]
    push_cast
    exact div_self hQ
  · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
    simp
theorem tr_eq_of (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce)
    (hLb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 350) :
    ((trN2 ce.coords.length ce.y1m ce.LN ce.DN : ℤ) : ℝ) /
      ((Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64) : ℕ) : ℝ) =
      ∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b := by
  obtain ⟨hLl, hLr, hDl, hDr, -, -, -, hQL, hQD, -, -, -⟩ := hs.dims
  obtain ⟨hn, hr⟩ := y1m_facts ce hc hs
  have hyl : ce.y1m.length = ce.coords.length := hs.z0.2.2.2.2.2.2.2
  rw [trN2_eq hn hyl hr hLl hLr hLb hDl hDr]
  have hL : (toProgramme bd ce).Lmat =
      Matrix.of fun (i : Fin (toProgramme bd ce).K) (a : Fin (toProgramme bd ce).N) =>
        ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL := by
    ext i a; exact hm.lmat i a
  have hMt' : ∀ a b : Fin (toProgramme bd ce).N, (toProgramme bd ce).Mtap a b =
      ∑ l : Fin (toProgramme bd ce).K, (∑ i : Fin (toProgramme bd ce).K,
        ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL * (((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD)) *
          (((lget 0 (lget [] ce.LN l) b : ℤ) : ℝ) / ce.QL) := by
    intro a b
    rw [Programme.Mtap, hL, dinv_eq ce bd hc hs hm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hMt : ∀ a b : Fin ce.coords.length, (toProgramme bd ce).Mtap a b =
      ∑ l : Fin 6, (∑ i : Fin 6, ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL *
        (((lget 0 (lget [] ce.DN i) l : ℤ) : ℝ) / ce.QD)) * (((lget 0 (lget [] ce.LN l) b : ℤ) : ℝ) / ce.QL) :=
    hMt'
  simp only [hMt, Z0W, Matrix.of_apply]
  rw [trace_alg]
  simp only [lget_eq, Finset.sum_range, Nat.mul_eq, shiftLeft_one, gv]
  push_cast
  have hQL' : (ce.QL : ℝ) ≠ 0 := by positivity
  have hQD' : (ce.QD : ℝ) ≠ 0 := by positivity
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun l _ => ?_
  have e1 : ∀ (i : Fin 6) (d : Fin ce.coords.length), ∑ a : Fin ce.coords.length,
      (((ce.LN.getD i []).getD a 0 : ℤ) : ℝ) / ce.QL * ((fint (ce.y1m.getD a 0) d : ℝ) / 2 ^ 32) =
      (∑ a : Fin ce.coords.length, (((ce.LN.getD i []).getD a 0 : ℤ) : ℝ) * (fint (ce.y1m.getD a 0) d : ℝ)) /
        (ce.QL * 2 ^ 32) := by
    intro i d
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    field_simp
  simp only [e1]
  rw [mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun d _ => ?_
  field_simp
  ring
end Distinct67.WPF
end
end Src_Distinct67_WPF_SoundTr
section Src_Distinct67_WPF_SoundBP
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.WPF
attribute [local irreducible] PM OV OZ OVB OV96 OV64
section Offset
variable (O : ℕ)
def ivO (x : Item) : ℤ := (x.2 : ℤ) - (O : ℤ)
def lfO (f : ℕ → ℤ) (l : List Item) : ℤ := (l.map fun x => ivO O x * f x.1).sum
def massO (l : List Item) : ℕ := (l.map fun x => (ivO O x).natAbs).sum
variable {O}
@[simp] theorem lfO_nil (f : ℕ → ℤ) : lfO O f [] = 0 := rfl
@[simp] theorem lfO_cons (f : ℕ → ℤ) (x : Item) (l : List Item) :
    lfO O f (x :: l) = ivO O x * f x.1 + lfO O f l := by simp [lfO]
@[simp] theorem lfO_append (f : ℕ → ℤ) (l l' : List Item) : lfO O f (l ++ l') = lfO O f l + lfO O f l' := by
  simp [lfO]
@[simp] theorem massO_nil : massO O [] = 0 := rfl
@[simp] theorem massO_cons (x : Item) (l : List Item) : massO O (x :: l) = (ivO O x).natAbs + massO O l := by
  simp [massO]
@[simp] theorem massO_append (l l' : List Item) : massO O (l ++ l') = massO O l + massO O l' := by
  simp [massO]
theorem mergeO_nil (ys : List Item) : mergeO O [] ys = ys := rfl
theorem mergeO_cons_nil (x : Item) (xs : List Item) : mergeO O (x :: xs) [] = x :: xs := rfl
theorem mergeO_cons_cons (x : Item) (xs : List Item) (y : Item) (ys : List Item) :
    mergeO O (x :: xs) (y :: ys) = cond (Nat.ble x.1 y.1)
      (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) O) :: mergeO O xs ys) (x :: mergeO O xs (y :: ys)))
      (y :: mergeO O (x :: xs) ys) := rfl
theorem mergeO_lf (f : ℕ → ℤ) :
    ∀ (xs ys : List Item), massO O xs + massO O ys ≤ O →
      lfO O f (mergeO O xs ys) = lfO O f xs + lfO O f ys ∧ massO O (mergeO O xs ys) ≤ massO O xs + massO O ys ∧
        (mergeO O xs ys).length ≤ xs.length + ys.length
  | [], ys, _ => by simp [mergeO_nil]
  | x :: xs, ys, h => by
    induction ys with
    | nil => simp [mergeO_cons_nil]
    | cons y ys ihy =>
      rw [mergeO_cons_cons]
      simp only [massO_cons] at h
      by_cases hle : x.1 ≤ y.1
      · rw [show Nat.ble x.1 y.1 = true from Nat.ble_eq.mpr hle, cond_true]
        by_cases heq : x.1 = y.1
        · rw [show Nat.beq x.1 y.1 = true from Nat.beq_eq.mpr heq, cond_true]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs ys (by omega)
          have hc : ivO O (x.1, Nat.sub (Nat.add x.2 y.2) O) = ivO O x + ivO O y := by
            have e : Nat.sub (Nat.add x.2 y.2) O = x.2 + y.2 - O := rfl
            unfold ivO at h ⊢
            dsimp only
            rw [e]
            omega
          refine ⟨?_, ?_, ?_⟩
          · rw [lfO_cons, hc, h1]; simp only [lfO_cons, heq]; ring
          · rw [massO_cons, hc, massO_cons, massO_cons]
            have := Int.natAbs_add_le (ivO O x) (ivO O y)
            omega
          · simp only [List.length_cons]; omega
        · rw [show Nat.beq x.1 y.1 = false from by
            rcases h' : Nat.beq x.1 y.1 with _ | _
            · rfl
            · exact absurd (Nat.beq_eq.mp h') heq, cond_false]
          obtain ⟨h1, h2, h3⟩ := mergeO_lf f xs (y :: ys) (by rw [massO_cons]; omega)
          refine ⟨?_, ?_, ?_⟩
          · simp only [lfO_cons, h1]; ring
          · simp only [massO_cons] at h2 ⊢; omega
          · simp only [List.length_cons] at h3 ⊢; omega
      · rw [show Nat.ble x.1 y.1 = false from by
          rcases h' : Nat.ble x.1 y.1 with _ | _
          · rfl
          · exact absurd (Nat.ble_eq.mp h') hle, cond_false]
        obtain ⟨h1, h2, h3⟩ := ihy (by rw [massO_cons]; omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [lfO_cons] at h1 ⊢; rw [h1]; ring
        · simp only [massO_cons] at h2 ⊢; omega
        · simp only [List.length_cons] at h3 ⊢; omega
def lfsO (f : ℕ → ℤ) (ls : List (List Item)) : ℤ := (ls.map (lfO O f)).sum
def masssO (ls : List (List Item)) : ℕ := (ls.map (massO O)).sum
def lensO (ls : List (List Item)) : ℕ := (ls.map List.length).sum
@[simp] theorem lfsO_nil (f : ℕ → ℤ) : lfsO (O := O) f [] = 0 := rfl
@[simp] theorem lfsO_cons (f : ℕ → ℤ) (l : List Item) (ls : List (List Item)) :
    lfsO (O := O) f (l :: ls) = lfO O f l + lfsO (O := O) f ls := by simp [lfsO]
@[simp] theorem masssO_nil : masssO (O := O) [] = 0 := rfl
@[simp] theorem masssO_cons (l : List Item) (ls : List (List Item)) :
    masssO (O := O) (l :: ls) = massO O l + masssO (O := O) ls := by simp [masssO]
@[simp] theorem lensO_nil : lensO [] = 0 := rfl
@[simp] theorem lensO_cons (l : List Item) (ls : List (List Item)) : lensO (l :: ls) = l.length + lensO ls := by
  simp [lensO]
def mpO (O : ℕ) (ls : List (List Item)) : Option (List Item) → List (List Item) :=
  List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO O a l :: ih none) o) ls
theorem mpO_lf (f : ℕ → ℤ) :
    ∀ (ls : List (List Item)) (o : Option (List Item)), masssO (O := O) (optL o) + masssO (O := O) ls ≤ O →
      lfsO (O := O) f (mpO O ls o) = lfsO (O := O) f (optL o) + lfsO (O := O) f ls ∧
        masssO (O := O) (mpO O ls o) ≤ masssO (O := O) (optL o) + masssO (O := O) ls ∧
        lensO (mpO O ls o) ≤ lensO (optL o) + lensO ls
  | [], none, _ => by simp [mpO, optL]
  | [], some a, _ => by simp [mpO, optL]
  | l :: ls, none, h => by
    have := mpO_lf f ls (some l) (by simpa [optL] using h)
    have e : mpO O (l :: ls) none = mpO O ls (some l) := rfl
    rw [e]
    simpa [optL, add_assoc] using this
  | l :: ls, some a, h => by
    simp only [optL, Option.elim, masssO_cons, masssO_nil, add_zero] at h
    obtain ⟨h1, h2, h5⟩ := mergeO_lf (O := O) f a l (by omega)
    obtain ⟨h3, h4, h6⟩ := mpO_lf f ls none (by simp [optL]; omega)
    have e : mpO O (l :: ls) (some a) = mergeO O a l :: mpO O ls none := rfl
    rw [e]
    simp only [optL, Option.elim, lfsO_cons, lfsO_nil, masssO_cons, masssO_nil, lensO_cons, lensO_nil, zero_add,
      add_zero] at h3 h4 h6 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h3]; ring
    · omega
    · omega
theorem iterO_lf (f : ℕ → ℤ) : ∀ (k : ℕ) (ls : List (List Item)), masssO (O := O) ls ≤ O →
    lfsO (O := O) f (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) =
        lfsO (O := O) f ls ∧
      masssO (O := O) (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤
        masssO (O := O) ls ∧
      lensO (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) ≤ lensO ls
  | 0, ls, _ => ⟨rfl, le_rfl, le_rfl⟩
  | k + 1, ls, h => by
    obtain ⟨h1, h2, h3⟩ := iterO_lf f k ls h
    obtain ⟨h4, h5, h6⟩ := mpO_lf f
      (Nat.rec (motive := fun _ => List (List Item)) ls (fun _ ls => mpO O ls none) k) none
      (by simp [optL]; omega)
    simp only [optL, Option.elim, lfsO_nil, masssO_nil, lensO_nil, zero_add] at h4 h5 h6
    exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩
theorem singles_lfO (f : ℕ → ℤ) : ∀ l : List Item,
    lfsO (O := O) f (singles l) = lfO O f l ∧ masssO (O := O) (singles l) = massO O l ∧ lensO (singles l) = l.length
  | [] => by simp [singles]
  | x :: l => by
    obtain ⟨h1, h2, h3⟩ := singles_lfO f l
    have e : singles (x :: l) = [x] :: singles l := rfl
    rw [e, lfsO_cons, masssO_cons, lensO_cons, h1, h2, h3]
    simp [add_comm]
theorem flat_lfO (f : ℕ → ℤ) : ∀ ls : List (List Item),
    lfO O f (flat ls) = lfsO (O := O) f ls ∧ massO O (flat ls) = masssO (O := O) ls ∧ (flat ls).length = lensO ls
  | [] => by simp [flat]
  | l :: ls => by
    obtain ⟨h1, h2, h3⟩ := flat_lfO f ls
    have e : flat (l :: ls) = l ++ flat ls := rfl
    rw [e, lfO_append, massO_append, List.length_append, h1, h2, h3]
    simp
theorem msortO_eq (l : List Item) :
    msortO O l = flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20) :=
  rfl
theorem msortO_lf (f : ℕ → ℤ) (l : List Item) (h : massO O l ≤ O) :
    lfO O f (msortO O l) = lfO O f l ∧ (msortO O l).length ≤ l.length := by
  obtain ⟨s1, s2, s3⟩ := singles_lfO (O := O) f l
  obtain ⟨r1, r2, r3⟩ := iterO_lf f 20 (singles l) (by rw [s2]; exact h)
  obtain ⟨f1, f2, f3⟩ := flat_lfO (O := O) f
    (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => mpO O ls none) 20)
  rw [msortO_eq]
  exact ⟨by rw [f1, r1, s1], by rw [f3]; omega⟩
end Offset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
