/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

/-- The fraction for `1/(2j+1) + (a/b)^2 * tail`, stored without reduction. -/
def oddLogStep (a b j : Nat) (tail : Nat × Nat) : Nat × Nat :=
  let odd := 2 * j + 1
  (b ^ 2 * tail.2 + odd * a ^ 2 * tail.1, odd * b ^ 2 * tail.2)

/-- The finite odd-reciprocal series evaluated by backward Horner steps. -/
def oddLogHorner (a b : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 1)
  | n + 1, j => oddLogStep a b j (oddLogHorner a b n (j + 1))

theorem oddLogHorner_den_pos (a b n j : Nat) (hb : 0 < b) : 0 < (oddLogHorner a b n j).2 := by
  induction n generalizing j with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < (2 * j + 1) * b ^ 2 * (oddLogHorner a b n (j + 1)).2
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hb)) (ih (j + 1))

theorem oddLogHorner_bitBound (a b n j w v : Nat) (ha : a ≤ 2 ^ w) (hb : b ≤ 2 ^ w)
    (hj : 2 * (j + n) + 1 ≤ 2 ^ v) :
    let out := oddLogHorner a b n j
    out.1 ≤ 2 ^ ((v + w * 2 + 1) * n) ∧ out.2 ≤ 2 ^ ((v + w * 2 + 1) * n) := by
  have ha2 : a ^ 2 ≤ 2 ^ (w * 2) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left ha _
  have hb2 : b ^ 2 ≤ 2 ^ (w * 2) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hb _
  induction n generalizing j with
  | zero => simp [oddLogHorner]
  | succ n ih =>
    let q := oddLogHorner a b n (j + 1)
    let E := (v + w * 2 + 1) * n
    let T := (2 : Nat) ^ (v + w * 2 + E)
    obtain ⟨hnum, hden⟩ := ih (j + 1) (by omega)
    have hodd : 2 * j + 1 ≤ 2 ^ v := by omega
    have hp (x : Nat) (hx : x ≤ 2 ^ (w * 2)) (y : Nat) (hy : y ≤ 2 ^ E) :
        (2 * j + 1) * x * y ≤ T := by
      dsimp only [T]
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hodd hx) hy
    have hleft : b ^ 2 * q.2 ≤ T := by
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * j + 1))
        (by rw [← Nat.mul_assoc]; exact hp _ hb2 _ hden)
    have hr : 2 ^ ((v + w * 2 + 1) * (n + 1)) = 2 * T := by
      rw [Nat.mul_succ, show E + (v + w * 2 + 1) = (v + w * 2 + E) + 1 by omega,
        Nat.pow_succ, Nat.mul_comm]
    change b ^ 2 * q.2 + (2 * j + 1) * a ^ 2 * q.1 ≤ _ ∧ (2 * j + 1) * b ^ 2 * q.2 ≤ _
    rw [hr, Nat.two_mul T]
    have hright : (2 * j + 1) * a ^ 2 * q.1 ≤ T := hp _ ha2 _ hnum
    have hden' : (2 * j + 1) * b ^ 2 * q.2 ≤ T := hp _ hb2 _ hden
    exact ⟨Nat.add_le_add hleft hright, Nat.le_trans hden' (Nat.le_add_right _ _)⟩

def oddLogCountdownStep (a b : Nat) (state : Nat × (Nat × Nat)) : Nat × (Nat × Nat) :=
  let j := state.1 - 1
  (j, oddLogStep a b j state.2)

private theorem oddLogHorner_foldr (a b j : Nat) (slots : List Bool) :
    slots.foldr (fun _ s => oddLogCountdownStep a b s) (j + slots.length, (0, 1)) =
      (j, oddLogHorner a b slots.length j) := by
  induction slots generalizing j with
  | nil => rfl
  | cons _ rest ih =>
    change oddLogCountdownStep a b (rest.foldr (fun _ s => oddLogCountdownStep a b s)
      (j + (rest.length + 1), (0, 1))) = (j, oddLogHorner a b (rest.length + 1) j)
    rw [show j + (rest.length + 1) = (j + 1) + rest.length by omega, ih (j + 1)]
    simp [oddLogCountdownStep, oddLogHorner]

theorem oddLogHorner_foldl (a b j : Nat) (slots : List Bool) :
    slots.foldl (fun s _ => oddLogCountdownStep a b s) (j + slots.length, (0, 1)) =
      (j, oddLogHorner a b slots.length j) := by
  have h := oddLogHorner_foldr a b j slots.reverse
  rwa [← List.foldl_reverse, List.reverse_reverse, List.length_reverse] at h

/-- Apply the odd series with `a/b = (numerator - denominator)/(numerator + denominator)`.
The mantissa is in `[1, 2]` in every valid call. -/
def logMantissa (numerator denominator terms : Nat) : Nat × Nat :=
  let a := numerator - denominator
  let b := numerator + denominator
  let s := oddLogHorner a b terms 0
  (2 * a * s.1, b * s.2)

theorem logMantissa_den_pos (num den terms : Nat) (hd : 0 < den) : 0 < (logMantissa num den terms).2 := by
  have h : 0 < num + den := by omega
  exact Nat.mul_pos h (oddLogHorner_den_pos _ _ _ _ h)

theorem log2_mantissa_range {n : Nat} (hn : n ≠ 0) :
    2 ^ n.log2 ≤ n ∧ n < 2 * 2 ^ n.log2 := by
  constructor
  · by_cases h : n < 2 ^ n.log2
    · have hh := (Nat.log2_lt hn).mpr h
      omega
    · omega
  · rw [Nat.mul_comm, ← Nat.pow_succ]
    exact (Nat.log2_lt hn).mp (by omega)

/-- Approximate `log(num/den)` by evaluating two mantissas and `log 2`.
The output is a signed numerator with a positive natural denominator. -/
def logRatio (num den terms : Nat) : Int × Nat :=
  let hnum := num.log2
  let hden := den.log2
  let n := logMantissa num (2 ^ hnum) terms
  let d := logMantissa den (2 ^ hden) terms
  let two := logMantissa 2 1 terms
  let k := Int.ofNat hnum - Int.ofNat hden
  (k * Int.ofNat (two.1 * n.2 * d.2) + Int.ofNat (n.1 * two.2 * d.2) -
    Int.ofNat (d.1 * two.2 * n.2), two.2 * n.2 * d.2)

theorem logRatio_den_pos (num den terms : Nat) : 0 < (logRatio num den terms).2 :=
  Nat.mul_pos (Nat.mul_pos (logMantissa_den_pos 2 1 terms (by decide))
    (logMantissa_den_pos num _ terms (Nat.two_pow_pos _)))
    (logMantissa_den_pos den _ terms (Nat.two_pow_pos _))

/-- Signed floor division by a natural denominator, implemented via one
natural division. Lean's zero-denominator convention is preserved. -/
def floorDivNat (num : Int) (den : Nat) : Int :=
  if den = 0 then 0 else
  if num < 0 then -Int.ofNat ((num.natAbs - 1) / den + 1)
  else Int.ofNat (num.natAbs / den)

theorem floorDivNat_spec (num : Int) (den : Nat) : floorDivNat num den = num / Int.ofNat den := by
  cases den with
  | zero => simp [floorDivNat]
  | succ d =>
    cases num with
    | ofNat m =>
      have h : ¬Int.ofNat m < 0 := Int.not_lt.mpr (Int.ofNat_nonneg _)
      unfold floorDivNat
      rw [if_neg (Nat.succ_ne_zero _), if_neg h]
      rfl
    | negSucc m =>
      have h : Int.negSucc m < 0 := Int.negSucc_lt_zero _
      simp only [floorDivNat, Nat.succ_ne_zero, if_false, h, if_true, Int.natAbs_negSucc,
        Nat.succ_sub_one, Int.ediv]
      rfl

/-- Round a rational at binary precision `bits`, rounding ties toward positive infinity. -/
def roundDyadic (num : Int) (den bits : Nat) : Int :=
  (2 * num * (2 : Int) ^ bits + Int.ofNat den) / (2 * Int.ofNat den)

theorem roundDyadic_spec (num : Int) (den bits : Nat) (hd : 0 < den) :
    let rounded := roundDyadic num den bits
    let offset := 2 * num * (2 : Int) ^ bits - 2 * Int.ofNat den * rounded
    (-Int.ofNat den) ≤ offset ∧ offset < Int.ofNat den := by
  let d := Int.ofNat den
  let p := 2 * num * (2 : Int) ^ bits
  have hd' : 0 < 2 * d := by
    change 0 < 2 * (den : Int)
    omega
  have hr := Int.emod_add_mul_ediv (p + d) (2 * d)
  have hl := Int.emod_nonneg (p + d) (show 2 * d ≠ 0 from by omega)
  have hh := Int.emod_lt_of_pos (p + d) hd'
  change -d ≤ p - (2 * d) * ((p + d) / (2 * d)) ∧ p - (2 * d) * ((p + d) / (2 * d)) < d
  omega

/-- Signed integer observation at the requested binary scale. -/
def dyadicLogObservation (num den terms bits : Nat) : Int :=
  let q := logRatio num den terms
  roundDyadic q.1 q.2 bits

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
