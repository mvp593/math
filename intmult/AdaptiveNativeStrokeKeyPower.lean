/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace AdaptiveTape.NativeSite.AstraMint.StrokeKeyPower
open NativeSite.AstraMint

/-- Exact key exponent `EK` from slim17/cap lines 423--424. -/
def keyExponentEK (p k : ℕ) : ℕ :=
  (2 * p - 1) + p * ((2 * p - 1) + (2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
      + k * (2 * p - 1 - p)))
    + k * (2 * p - 1) * (2 * p - 1 - p)

/-- Product of two powers of two. -/
private theorem mul_two_pow_le {a b A B : ℕ} (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) :
    a * b ≤ 2 ^ (A + B) := by
  calc a * b ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul ha hb
    _ = 2 ^ (A + B) := by rw [← pow_add]

/-- Pure Nat arithmetic: the explicit RHS of `card_key_le`
(`AdaptiveNativeStrokeKeyCount.lean`, RHS with `choose (2p-1) p`,
the inner factor raised to `p`, and the outer word factor) is at most
`2 ^ keyExponentEK p k`, for general `p, k`. No Hamming types used. -/
theorem card_key_rhs_le_two_pow_keyExponentEK (p k : ℕ) :
    (2 * p - 1).choose p
        * ((2 * p - 1).choose p
            * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p)
      ≤ 2 ^ keyExponentEK p k := by
  have hchoose : (2 * p - 1).choose p ≤ 2 ^ (2 * p - 1) := Nat.choose_le_two_pow _ _
  have hinner : (2 * p - 1).choose p
        * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))
      ≤ 2 ^ ((2 * p - 1) + (2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
          + k * (2 * p - 1 - p))) := by
    have h1 : (2 * p - 1).choose p ≤ 2 ^ (2 * p - 1) := hchoose
    have h2 : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul]; congr 1; ring
    have h3 : (k * 2 ^ k) ^ (p - 1)
        ≤ 2 ^ ((Nat.clog 2 (k + 1) + k) * (p - 1)) := by
      calc (k * 2 ^ k) ^ (p - 1)
          ≤ (2 ^ Nat.clog 2 (k + 1) * 2 ^ k) ^ (p - 1) := by
            apply Nat.pow_le_pow_left
            exact Nat.mul_le_mul_right _
              (le_trans (Nat.le_succ k) (Nat.le_pow_clog (by decide : 1 < 2) (k + 1)))
        _ = 2 ^ ((Nat.clog 2 (k + 1) + k) * (p - 1)) := by
              rw [← pow_add, ← pow_mul]
    have h4 : (2 ^ k) ^ (2 * p - 1 - p) = 2 ^ (k * (2 * p - 1 - p)) := by
      rw [← pow_mul]
    have h5 := mul_two_pow_le (mul_two_pow_le h1 h2.le) h3
    have h6 := mul_two_pow_le h5 h4.le
    calc (2 * p - 1).choose p
          * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))
        = (2 * p - 1).choose p * (2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1)
            * (2 ^ k) ^ (2 * p - 1 - p) := by ring
      _ ≤ 2 ^ ((2 * p - 1) + 2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
            + k * (2 * p - 1 - p)) := h6
      _ = 2 ^ ((2 * p - 1) + (2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
            + k * (2 * p - 1 - p))) := by congr 1; ring
  have houterword : ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p)
      = 2 ^ (k * (2 * p - 1) * (2 * p - 1 - p)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hstep : ((2 * p - 1).choose p
        * ((2 * p - 1).choose p
            * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p))
      ≤ 2 ^ (2 * p - 1)
          * (2 ^ ((2 * p - 1) + (2 * k + (Nat.clog 2 (k + 1) + k) * (p - 1)
              + k * (2 * p - 1 - p)))) ^ p
          * 2 ^ (k * (2 * p - 1) * (2 * p - 1 - p)) := by
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul hchoose
      exact Nat.pow_le_pow_left hinner _
    · rw [houterword]
  refine hstep.trans_eq ?_
  unfold keyExponentEK
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

#print axioms card_key_rhs_le_two_pow_keyExponentEK

end AdaptiveTape.NativeSite.AstraMint.StrokeKeyPower
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
