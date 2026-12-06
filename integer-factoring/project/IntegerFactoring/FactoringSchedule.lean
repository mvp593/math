/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

/-- Recover the remaining high-to-low digits of a floor root in a base
interval of size 2^bits. -/
def floorRootDigits (n degree : Nat) : Nat → Nat → Nat
  | 0, low => low
  | bits + 1, low =>
    let mid := low + 2 ^ bits
    if mid ^ degree ≤ n then floorRootDigits n degree bits mid
    else floorRootDigits n degree bits low

theorem floorRootDigits_spec {n degree bits low : Nat}
    (hlo : low ^ degree ≤ n) (hhi : n < (low + 2 ^ bits) ^ degree) :
    let r := floorRootDigits n degree bits low
    r ^ degree ≤ n ∧ n < (r + 1) ^ degree ∧ r < low + 2 ^ bits := by
  induction bits generalizing low with
  | zero =>
    simp only [floorRootDigits, Nat.pow_zero] at hhi ⊢
    exact ⟨hlo, hhi, by omega⟩
  | succ bits ih =>
    have hs : low + 2 ^ bits + 2 ^ bits = low + 2 ^ (bits + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [floorRootDigits]
    dsimp only
    split
    · rename_i h
      have htop : n < (low + 2 ^ bits + 2 ^ bits) ^ degree := by rwa [hs]
      simpa only [hs] using ih h htop
    · rename_i h
      obtain ⟨ha, hb, hc⟩ := ih hlo (Nat.lt_of_not_ge h)
      rw [Nat.pow_succ]
      exact ⟨ha, hb, by omega⟩

/-- One digit comparison. The stride starts at the size of the search
interval and is halved for each emitted digit. -/
def floorRootStep (n degree : Nat) (state : Nat × Nat) : Nat × Nat :=
  let stride := state.2 / 2
  let mid := state.1 + stride
  (if mid ^ degree ≤ n then mid else state.1, stride)

theorem floorRootStep_bound (n degree : Nat) (state : Nat × Nat) :
    (floorRootStep n degree state).1 + (floorRootStep n degree state).2 ≤ state.1 + state.2 := by
  have h := Nat.mod_add_div state.2 2
  unfold floorRootStep
  dsimp only
  split <;> omega

/-- The search interval stays inside the original interval at every
prefix of the unary schedule. -/
theorem floorRootStep_fold_bound {α : Type} (n degree : Nat) (slots : List α) (state : Nat × Nat) :
    let out := slots.foldl (fun s _ => floorRootStep n degree s) state
    out.1 + out.2 ≤ state.1 + state.2 := by
  induction slots generalizing state with
  | nil => exact Nat.le_refl _
  | cons slot slots ih =>
    exact Nat.le_trans (ih (floorRootStep n degree state)) (floorRootStep_bound n degree state)

theorem floorRootStep_fold_spec {α : Type} (n degree : Nat) (slots : List α) (low : Nat) :
    slots.foldl (fun s _ => floorRootStep n degree s) (low, 2 ^ slots.length) =
      (floorRootDigits n degree slots.length low, 1) := by
  induction slots generalizing low with
  | nil => rfl
  | cons slot slots ih =>
    have hhalf : 2 ^ (slots.length + 1) / 2 = 2 ^ slots.length := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    have hstep : floorRootStep n degree (low, 2 ^ (slots.length + 1)) =
        (if (low + 2 ^ slots.length) ^ degree ≤ n then low + 2 ^ slots.length else low, 2 ^ slots.length) := by
      simp only [floorRootStep, Prod.fst, Prod.snd, hhalf]
    simp only [List.length_cons, List.foldl_cons, hstep, floorRootDigits]
    by_cases h : (low + 2 ^ slots.length) ^ degree ≤ n
    · simpa only [if_pos h] using ih (low + 2 ^ slots.length)
    · simpa only [if_neg h] using ih low

def factoringLog (bits : Nat) : Nat := bits.log2 + 1

def factoringDegree (bits : Nat) : Nat :=
  floorRootDigits (bits / factoringLog bits) 3 (factoringLog bits) 0

def factoringHeight (bits : Nat) : Nat := factoringDegree bits * factoringLog bits
def factoringScale (bits : Nat) : Nat := factoringDegree bits * factoringHeight bits
def factoringWidth (bits : Nat) : Nat := 2 ^ (10000 * factoringHeight bits)
def factoringTargetBits (bits : Nat) : Nat := 1000 * factoringHeight bits
def factoringGuard (bits : Nat) : Nat := 2 ^ (100 * factoringHeight bits)
def factoringBoxScale (bits : Nat) : Nat := 2 ^ (100000 * factoringScale bits)
def factoringBracketBits (bits : Nat) : Nat := 95 * factoringHeight bits
def factoringBracketBudget (bits : Nat) : Nat := bits ^ 2 * factoringBoxScale bits * factoringWidth bits

theorem factoringDegree_floor (bits : Nat) :
    (factoringDegree bits) ^ 3 * factoringLog bits ≤ bits ∧
      bits < (factoringDegree bits + 1) ^ 3 * factoringLog bits := by
  have hlog : 0 < factoringLog bits := by simp [factoringLog]
  have hbits : bits < 2 ^ factoringLog bits := by
    exact Nat.lt_log2_self
  have hpow : 2 ^ factoringLog bits ≤ (2 ^ factoringLog bits) ^ (3 : Nat) :=
    Nat.le_self_pow (by decide) _
  have hquot : bits / factoringLog bits < (2 ^ factoringLog bits) ^ (3 : Nat) :=
    Nat.lt_of_le_of_lt (Nat.div_le_self bits (factoringLog bits)) (Nat.lt_of_lt_of_le hbits hpow)
  have htop : bits / factoringLog bits < (0 + 2 ^ factoringLog bits) ^ (3 : Nat) := by
    simpa only [Nat.zero_add] using hquot
  obtain ⟨hl, hh, _⟩ := floorRootDigits_spec
    (n := bits / factoringLog bits) (degree := 3) (bits := factoringLog bits) (low := 0) (by simp) htop
  exact ⟨(Nat.le_div_iff_mul_le hlog).mp hl, (Nat.div_lt_iff_lt_mul hlog).mp hh⟩

theorem factoringDegree_le_bits (bits : Nat) : factoringDegree bits ≤ bits := by
  have hd := (factoringDegree_floor bits).1
  have hlog : 0 < factoringLog bits := by simp [factoringLog]
  exact Nat.le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hlog) hd)

theorem factoringDegree_pos {bits : Nat} (hb : 0 < bits) : 0 < factoringDegree bits := by
  have hlog : factoringLog bits ≤ bits := by
    have h := (Nat.log2_lt (Nat.ne_of_gt hb)).mpr (Nat.lt_two_pow_self (n := bits))
    exact h
  have h := (factoringDegree_floor bits).2
  by_cases hz : factoringDegree bits = 0
  · simp [hz] at h
    omega
  · omega

private theorem square_le_two_pow (n : Nat) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have hsq : n * n ≤ 2 ^ n := by simpa only [Nat.pow_two] using ih h
      have hlarge : 4 * n ≤ n * n := Nat.mul_le_mul_right n h
      have hnext : (n + 1) ^ 2 = n * n + (2 * n + 1) := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hnext, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add hsq (by omega)
    · have hn' : n = 3 := by omega
      subst n
      decide

/-- The cube-root schedule eventually meets every fixed lower bound on
the degree, as required by the analytic coverage theorem. -/
theorem factoringDegree_grows (k : Nat) : ∃ cutoff, ∀ bits ≥ cutoff, k ≤ factoringDegree bits := by
  let cut := max 4 (2 * k ^ 3)
  refine ⟨2 ^ cut, fun bits hbits => ?_⟩
  have hb : 0 < bits := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hbits
  have hcut : cut ≤ bits.log2 := (Nat.le_log2 (Nat.ne_of_gt hb)).mpr hbits
  have h4 : 4 ≤ bits.log2 := Nat.le_trans (Nat.le_max_left _ _) hcut
  have hk : 2 * k ^ 3 ≤ bits.log2 := Nat.le_trans (Nat.le_max_right _ _) hcut
  have hz : factoringLog bits ≤ 2 * bits.log2 := by unfold factoringLog; omega
  have hsize : k ^ 3 * factoringLog bits ≤ bits := by
    calc
      _ ≤ k ^ 3 * (2 * bits.log2) := Nat.mul_le_mul_left _ hz
      _ = (2 * k ^ 3) * bits.log2 := by ac_rfl
      _ ≤ bits.log2 ^ 2 := by simpa only [Nat.pow_two] using Nat.mul_le_mul_right bits.log2 hk
      _ ≤ 2 ^ bits.log2 := square_le_two_pow _ h4
      _ ≤ bits := Nat.log2_self_le (Nat.ne_of_gt hb)
  by_cases h : k ≤ factoringDegree bits
  · exact h
  · have hi : factoringDegree bits + 1 ≤ k := by omega
    have hcontra := Nat.lt_of_lt_of_le (factoringDegree_floor bits).2
      (Nat.le_trans (Nat.mul_le_mul_right (factoringLog bits) (Nat.pow_le_pow_left hi 3)) hsize)
    omega

theorem factoringHeight_cubed_le (bits : Nat) :
    factoringHeight bits ^ 3 ≤ bits * factoringLog bits ^ 2 := by
  calc
    _ = (factoringDegree bits ^ 3 * factoringLog bits) * factoringLog bits ^ 2 := by
      rw [factoringHeight, Nat.mul_pow, Nat.pow_succ (factoringLog bits) 2]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (factoringDegree_floor bits).1

theorem factoringScale_cubed_le (bits : Nat) :
    factoringScale bits ^ 3 ≤ bits ^ 2 * factoringLog bits := by
  have h := (factoringDegree_floor bits).1
  calc
    _ = ((factoringDegree bits) ^ 3 * factoringLog bits) ^ 2 * factoringLog bits := by
      let d := factoringDegree bits
      let z := factoringLog bits
      change (d * (d * z)) ^ 3 = (d ^ 3 * z) ^ 2 * z
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      calc
        _ = (d ^ 3 * d ^ 3) * z ^ 3 := by ac_rfl
        _ = _ := by rw [← Nat.pow_add d 3 3, Nat.pow_succ z 2, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

/-- A single budget at the original input length covers the schedule of
every smaller cofactor, even when the rounded degree changes at a bit boundary. -/
theorem factoringScale_le_of_le {m b : Nat} (hmb : m ≤ b) :
    factoringScale m ≤ 4 * factoringScale b := by
  by_cases hb : b = 0
  · obtain rfl : m = 0 := by omega
    subst b
    decide
  let d := factoringDegree b
  let z := factoringLog b
  have hd : 0 < d := factoringDegree_pos (Nat.pos_of_ne_zero hb)
  have hlog : factoringLog m ≤ z := by
    change m.log2 + 1 ≤ b.log2 + 1
    apply Nat.add_le_add_right
    by_cases hm : m = 0
    · simp [hm]
    · exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le hm) hmb)
  have hupper : b ≤ (d + 1) ^ 3 * z := Nat.le_of_lt (factoringDegree_floor b).2
  have hcubed : factoringScale m ^ 3 ≤ ((d + 1) ^ 2 * z) ^ 3 := calc
    _ ≤ m ^ 2 * factoringLog m := factoringScale_cubed_le m
    _ ≤ b ^ 2 * z := Nat.mul_le_mul (Nat.pow_le_pow_left hmb _) hlog
    _ ≤ ((d + 1) ^ 3 * z) ^ 2 * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hupper _)
    _ = ((d + 1) ^ 2 * z) ^ 3 := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      change (d + 1) ^ 6 * z ^ 2 * z = (d + 1) ^ 6 * z ^ 3
      rw [Nat.mul_assoc, ← Nat.pow_succ z 2]
  calc
    _ ≤ (d + 1) ^ 2 * z := (Nat.pow_le_pow_iff_left (by decide : (3 : Nat) ≠ 0)).mp hcubed
    _ ≤ (2 * d) ^ 2 * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4 * factoringScale b := by
      rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_assoc]
      change 4 * (d ^ 2 * z) = 4 * (d * (d * z))
      rw [Nat.pow_two, Nat.mul_assoc]

def factoringRootBase (n : Nat) : Nat :=
  let bits := n.log2 + 1
  floorRootDigits (n - 1) (factoringDegree bits) bits 0 + 1

theorem factoringRootBase_spec (n : Nat) (hn : 0 < n) :
    (factoringRootBase n - 1) ^ factoringDegree (n.log2 + 1) < n ∧
      n ≤ (factoringRootBase n) ^ factoringDegree (n.log2 + 1) ∧ factoringRootBase n ≤ 2 ^ (n.log2 + 1) := by
  let bits := n.log2 + 1
  let degree := factoringDegree bits
  let r := floorRootDigits (n - 1) degree bits 0
  have hd : 0 < degree := factoringDegree_pos (by simp [bits])
  have hfit : n - 1 < (0 + 2 ^ bits) ^ degree := by
    simpa only [Nat.zero_add] using Nat.lt_of_le_of_lt (Nat.sub_le n 1)
      (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := n)) (Nat.le_self_pow (Nat.ne_of_gt hd) _))
  obtain ⟨hl, hh, hc⟩ := floorRootDigits_spec (n := n - 1) (degree := degree) (bits := bits) (low := 0)
    (by simp [Nat.zero_pow hd]) hfit
  change r ^ degree ≤ n - 1 at hl
  change n - 1 < (r + 1) ^ degree at hh
  change r < 0 + 2 ^ bits at hc
  simp only [Nat.zero_add] at hc
  change (r + 1 - 1) ^ degree < n ∧ n ≤ (r + 1) ^ degree ∧ r + 1 ≤ 2 ^ bits
  simp only [Nat.add_sub_cancel]
  exact ⟨by omega, by omega, by omega⟩

theorem factoringBracket_scale {bits : Nat} (hb : 0 < bits) :
    4 * factoringDegree bits < 2 ^ factoringBracketBits bits ∧
      2 ^ factoringBracketBits bits * (4 * factoringDegree bits) ^ (factoringDegree bits - 1) <
        factoringGuard bits := by
  let d := factoringDegree bits
  let z := factoringLog bits
  let h := factoringHeight bits
  have hd : 0 < d := factoringDegree_pos hb
  have hz : 0 < z := by simp [z, factoringLog]
  have hh : 0 < h := Nat.mul_pos hd hz
  have hzh : z ≤ h := Nat.le_mul_of_pos_left _ hd
  have hbound : d ≤ 2 ^ z := Nat.le_trans (factoringDegree_le_bits bits) (Nat.le_of_lt Nat.lt_log2_self)
  have hbase : 4 * d ≤ 2 ^ (2 + z) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left 4 hbound
  have hpow : (4 * d) ^ (d - 1) ≤ 2 ^ (3 * h) := by
    refine Nat.le_trans (Nat.pow_le_pow_left hbase _) ?_
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      (2 + z) * (d - 1) ≤ (3 * z) * d := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      _ = 3 * h := by dsimp [h, factoringHeight, d, z]; ac_rfl
  change 4 * d < 2 ^ (95 * h) ∧ 2 ^ (95 * h) * (4 * d) ^ (d - 1) < 2 ^ (100 * h)
  constructor
  · exact Nat.lt_of_le_of_lt hbase (Nat.pow_lt_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2 ^ (95 * h) * 2 ^ (3 * h) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (95 * h + 3 * h) := (Nat.pow_add ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem factoringBracketBudget_eval (bits : Nat) :
    factoringDegree bits * (factoringWidth bits) ^ (factoringDegree bits - 1) ≤ factoringBracketBudget bits := by
  have hp : (factoringWidth bits) ^ (factoringDegree bits - 1) ≤ factoringBoxScale bits := by
    unfold factoringWidth factoringBoxScale
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (100000 * factoringHeight bits) * factoringDegree bits :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.sub_le _ _)
      _ = _ := by unfold factoringScale; ac_rfl
  have hd : factoringDegree bits ≤ bits ^ 2 :=
    Nat.le_trans (factoringDegree_le_bits bits) (Nat.le_self_pow (by decide) _)
  refine Nat.le_trans (Nat.mul_le_mul hd hp) ?_
  unfold factoringBracketBudget
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem factoringWidth_four_le_rootBase {n : Nat} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n)) :
    4 * factoringWidth (factoringLog n) ≤ factoringRootBase n := by
  let bits := factoringLog n
  let d := factoringDegree bits
  let h := factoringHeight bits
  let z := factoringLog bits
  have hd : 0 < d := by change 10004 ≤ d at hlarge; omega
  have hh : 0 < h := Nat.mul_pos hd (by simp [z, factoringLog])
  have hdiff : 2 + 10000 * h < d * h := by
    have hc : 10004 * h ≤ d * h := Nat.mul_le_mul_right _ hlarge
    omega
  have hv : d * h * d = d ^ 3 * z := by
    change d * (d * z) * d = d ^ 3 * z
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  have hcount : (2 + 10000 * h) * d < bits := by
    have hx := Nat.mul_lt_mul_of_pos_right hdiff hd
    rw [hv] at hx
    exact Nat.lt_of_lt_of_le hx (factoringDegree_floor bits).1
  have hbits : (2 + 10000 * h) * d ≤ n.log2 := by
    change (2 + 10000 * h) * d < n.log2 + 1 at hcount
    omega
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hd)).mp
  calc
    (4 * factoringWidth bits) ^ d = 2 ^ ((2 + 10000 * h) * d) := by
      rw [Nat.pow_mul, Nat.pow_add] <;> rfl
    _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) hbits
    _ ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
    _ ≤ factoringRootBase n ^ d := (factoringRootBase_spec n hn).2.1

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
