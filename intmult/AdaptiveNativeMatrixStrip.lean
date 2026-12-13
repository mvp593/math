/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord
import AdaptiveNativeGatePhase

/-!
# Explicit bounded `p`-stripping iteration (chapter 03 §2, chapter 04 §3)

Chapter 03 §2 writes a stage length as `b = p^e * h` with `p ∤ h`
(`h = AdaptiveTape.NativeLarge.strippedRadix p b`, from
`AdaptiveNativeGatePhase`).  This file realizes that stripping by an
explicit bounded iteration, with no `padicValNat` oracle inside the
algorithm itself:

* one step is `stripStep p x = if p ∣ x then x / p else x`;
* `stripIter p b n` applies the step `n` times starting from `b`;
* `stripTrace p b` is the explicit list of all `b + 1` intermediates
  `stripIter p b 0, …, stripIter p b b`.

We prove `stripIter p b b = strippedRadix p b` for prime `p` and
`0 < b`: the first `e = padicValNat p b` steps each divide by `p`
(reaching exactly `b / p^e`), and every later step fixes the result
since `p ∤ strippedRadix p b`.  All intermediates are positive and
at most `b`.  Chapter 04 §3 uses the same decomposition
(`b = p^e * h`, `p ∤ h`) for the clock/factor split.

No downstream or WalshVisit imports are used.
-/

namespace AdaptiveTape.NativeMatrix

open AdaptiveTape.NativeLarge

/-- One explicit stripping step: divide by `p` when possible. -/
def stripStep (p x : ℕ) : ℕ :=
  if p ∣ x then x / p else x

/-- Apply `stripStep p` exactly `n` times to the starting value `x`. -/
def stripIter (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => stripStep p (stripIter p x n)

/-- The explicit list of bounded intermediates of the `b`-step
iteration from `b`: `stripIter p b 0, …, stripIter p b b`. -/
def stripTrace (p b : ℕ) : List ℕ :=
  (List.range (b + 1)).map (stripIter p b)

/-- The step never exceeds its input. -/
theorem stripStep_le (p x : ℕ) : stripStep p x ≤ x := by
  unfold stripStep
  split
  · exact Nat.div_le_self _ _
  · exact le_refl _

/-- The step preserves positivity for prime `p` and positive input. -/
theorem stripStep_pos {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    0 < stripStep p x := by
  unfold stripStep
  split_ifs with hdvd
  · exact Nat.div_pos (Nat.le_of_dvd hx hdvd) hp.pos
  · exact hx

/-- A value not divisible by `p` is fixed by the step. -/
theorem stripStep_of_not_dvd {p x : ℕ} (h : ¬ p ∣ x) :
    stripStep p x = x := by
  simp [stripStep, h]

/-- A divisible value is divided by the step. -/
theorem stripStep_of_dvd {p x : ℕ} (h : p ∣ x) :
    stripStep p x = x / p := by
  simp [stripStep, h]

theorem stripIter_zero (p x : ℕ) : stripIter p x 0 = x := rfl

theorem stripIter_succ (p x n : ℕ) :
    stripIter p x (n + 1) = stripStep p (stripIter p x n) := rfl

/-- Iterating splits over a sum of counts. -/
theorem stripIter_add (p x : ℕ) (m : ℕ) :
    ∀ n : ℕ, stripIter p x (m + n) = stripIter p (stripIter p x m) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := by omega
    rw [h1, stripIter_succ, ih, stripIter_succ]

/-- Every iterate is at most the starting value. -/
theorem stripIter_le_start (p x : ℕ) :
    ∀ n : ℕ, stripIter p x n ≤ x := by
  intro n
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans (stripStep_le p _) ih

/-- Every iterate of a positive start is positive, for prime `p`. -/
theorem stripIter_pos {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    ∀ n : ℕ, 0 < stripIter p x n := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact stripStep_pos hp ih

/-- A value not divisible by `p` is fixed by every iterate. -/
theorem stripIter_of_not_dvd {p x : ℕ} (h : ¬ p ∣ x) :
    ∀ n : ℕ, stripIter p x n = x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [stripIter_succ, ih, stripStep_of_not_dvd h]

/-- `n ≤ 2 ^ n`, by elementary induction (used for `padicValNat p b ≤ b`). -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    omega

/-- The `p`-adic valuation of a positive `b` is at most `b`: since
`p ^ padicValNat p b ∣ b`, we have `padicValNat p b ≤ p ^ e ≤ b`. -/
theorem padicValNat_le {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    padicValNat p b ≤ b := by
  have hpe : p ^ padicValNat p b ≤ b :=
    Nat.le_of_dvd hb pow_padicValNat_dvd
  have h2p : 2 ^ padicValNat p b ≤ p ^ padicValNat p b :=
    Nat.pow_le_pow_left hp.two_le _
  exact le_trans (le_trans (le_two_pow _) h2p) hpe

/-- Before the valuation is exhausted, the current quotient is still
divisible by `p`: if `k < padicValNat p b` then `p ∣ b / p ^ k`. -/
theorem dvd_div_pow_of_lt {p b k : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hk : k < padicValNat p b) : p ∣ b / p ^ k := by
  have h1 : p ^ (k + 1) ∣ b :=
    dvd_trans (pow_dvd_pow p hk) pow_padicValNat_dvd
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, ?_⟩
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  rw [hm, pow_succ, mul_assoc]
  exact Nat.mul_div_cancel_left _ hpos

/-- The first `k` steps (for `k ≤ padicValNat p b`) compute exactly
`b / p ^ k`. -/
theorem stripIter_eq_div_pow {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ∀ k : ℕ, k ≤ padicValNat p b →
      stripIter p b k = b / p ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [stripIter_zero]
  | succ k ih =>
    intro hk
    have hk' : k ≤ padicValNat p b := by omega
    have hlt : k < padicValNat p b := by omega
    rw [stripIter_succ, ih hk', stripStep_of_dvd (dvd_div_pow_of_lt hp hb hlt),
      Nat.div_div_eq_div_mul, ← pow_succ]

/-- After exactly `padicValNat p b` steps the iteration reaches
`strippedRadix p b = b / p ^ padicValNat p b`. -/
theorem stripIter_at_val {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    stripIter p b (padicValNat p b) = strippedRadix p b := by
  rw [stripIter_eq_div_pow hp hb _ le_rfl]
  rfl

/-- **Main theorem.** The explicit bounded iteration of
`if p ∣ x then x / p else x`, run `b` times from `b`, outputs exactly
`strippedRadix p b` (for prime `p` and positive `b`). -/
theorem stripIter_self_eq_strippedRadix {p b : ℕ}
    (hp : p.Prime) (hb : 0 < b) :
    stripIter p b b = strippedRadix p b := by
  have he : padicValNat p b ≤ b := padicValNat_le hp hb
  have hadd : padicValNat p b + (b - padicValNat p b) = b := by omega
  have h := stripIter_add p b (padicValNat p b) (b - padicValNat p b)
  rw [hadd] at h
  rw [h, stripIter_at_val hp hb]
  exact stripIter_of_not_dvd (not_dvd_strippedRadix hp hb) _

/-- The trace has exactly `b + 1` entries. -/
theorem stripTrace_length (p b : ℕ) :
    (stripTrace p b).length = b + 1 := by
  simp [stripTrace]

/-- The `n`-th intermediate (for `n ≤ b`) is `stripIter p b n`. -/
theorem stripTrace_getElem (p b n : ℕ) (hn : n ≤ b) :
    (stripTrace p b)[n]'(by
      simp [stripTrace_length]; omega) = stripIter p b n := by
  simp [stripTrace]

/-- Bounded intermediates: every entry of the trace lies in the
positive range up to `b`. -/
theorem stripTrace_bounded {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ∀ x ∈ stripTrace p b, 0 < x ∧ x ≤ b := by
  intro x hx
  simp only [stripTrace, List.mem_map, List.mem_range] at hx
  obtain ⟨n, -, rfl⟩ := hx
  exact ⟨stripIter_pos hp hb n, stripIter_le_start p b n⟩

/-- The last trace entry (index `b`, of `b + 1` entries) is `strippedRadix p b`. -/
theorem stripTrace_getLast {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    (stripTrace p b)[b]'(by simp [stripTrace_length]) = strippedRadix p b := by
  rw [stripTrace_getElem p b b le_rfl, stripIter_self_eq_strippedRadix hp hb]

/-- Package: the `b`-fold bounded iteration outputs the stripped
radix, which is positive, not divisible by `p`, coprime to `p`, and
satisfies `b = strippedRadix p b * p ^ padicValNat p b`, with all
intermediates bounded between `1` and `b`. -/
theorem strip_package {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    stripIter p b b = strippedRadix p b ∧
      0 < strippedRadix p b ∧
      ¬ p ∣ strippedRadix p b ∧
      Nat.Coprime p (strippedRadix p b) ∧
      b = strippedRadix p b * p ^ padicValNat p b ∧
      (∀ x ∈ stripTrace p b, 0 < x ∧ x ≤ b) := by
  refine ⟨stripIter_self_eq_strippedRadix hp hb,
    strippedRadix_pos hp hb, not_dvd_strippedRadix hp hb,
    coprime_strippedRadix hp hb, eq_stripped_mul_pow p b,
    stripTrace_bounded hp hb⟩

#print axioms stripIter_self_eq_strippedRadix
#print axioms stripTrace_bounded
#print axioms stripTrace_getLast
#print axioms strip_package

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
