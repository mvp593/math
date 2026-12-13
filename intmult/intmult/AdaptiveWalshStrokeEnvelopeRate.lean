/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-! Explicit envelope rate for a Walsh stroke.

For every `k,m,n,b,V,setup,q` with `1 ≤ V`, `setup ≤ V`, `q ≤ V`,
`b ≤ 16 * (walshBatchWidth k + 1)^3`, and `n ≤ walshBatchWidth k`, the
stroke time `setup + 2*q + 1000000*(b+1)*V*(n+1)` is at most
`17000003 * (walshBatchWidth k + 1)^9 * V`, and the stroke space
`setup + 2*q + 1000000*V` is at most `17000003 * V`.
The repair-check instantiation takes `n = walshRepairChecks k`.
-/

namespace AdaptiveTape.NativeSite.AstraMint.WalshStrokeEnvelopeRate

open NativeSite.AstraMint

/-- The explicit absolute constant for the Walsh stroke envelope rate. -/
def walshStrokeEnvelopeRateK : ℕ := 17000003

theorem walshBatchWidth_pos' (k : ℕ) : 0 < walshBatchWidth k := by
  unfold walshBatchWidth walshShiftCount
  positivity

/-- The repair-check count is at most the batch width, directly from the
definitions: dividing the shift count can only decrease it, and the batch
width is the shift count times a positive factor. -/
theorem walshRepairChecks_le_batch' (k : ℕ) :
    walshRepairChecks k ≤ walshBatchWidth k := by
  unfold walshRepairChecks walshBatchWidth
  calc
    walshShiftCount k / walshQueryCount k ^ 3
        ≤ walshShiftCount k := Nat.div_le_self _ _
    _ ≤ walshShiftCount k *
          (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) :=
      Nat.le_mul_of_pos_right _
        (show 0 < (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) by
          positivity)

/-- Time and space envelope rate for a Walsh stroke, with all of
`k, m, n, b, V, setup, q` universally quantified. -/
theorem walshStrokeEnvelopeRate
    (k m n b V setup q : ℕ)
    (hV : 1 ≤ V)
    (hsetup : setup ≤ V)
    (hq : q ≤ V)
    (hb : b ≤ 16 * (walshBatchWidth k + 1) ^ 3)
    (hn : n ≤ walshBatchWidth k) :
    setup + 2 * q + 1000000 * (b + 1) * V * (n + 1)
        ≤ walshStrokeEnvelopeRateK * (walshBatchWidth k + 1) ^ 9 * V ∧
    setup + 2 * q + 1000000 * V
        ≤ walshStrokeEnvelopeRateK * V := by
  set W := walshBatchWidth k with hWdef
  set A := W + 1 with hAdef
  have hW : 1 ≤ W := walshBatchWidth_pos' k
  have hA : 1 ≤ A := by omega
  have hA3 : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A hA
  have hb1 : b + 1 ≤ 17 * A ^ 3 := by omega
  have hn1 : n + 1 ≤ A := by omega
  -- The main time term is at most `17000000 * A^9 * V`.
  have hprod : (b + 1) * (n + 1) ≤ 17 * A ^ 3 * A :=
    Nat.mul_le_mul hb1 hn1
  have hA49 : A ^ 3 * A ≤ A ^ 9 := by
    have heq : A ^ 3 * A = A ^ 4 := by ring
    rw [heq]
    exact Nat.pow_le_pow_right hA (by norm_num)
  have h17 : 17 * A ^ 3 * A ≤ 17 * A ^ 9 := by
    calc
      17 * A ^ 3 * A = 17 * (A ^ 3 * A) := by ring
      _ ≤ 17 * A ^ 9 := Nat.mul_le_mul_left 17 hA49
  have hprod9 : (b + 1) * (n + 1) ≤ 17 * A ^ 9 := le_trans hprod h17
  have hmain : 1000000 * (b + 1) * V * (n + 1) ≤ 17000000 * A ^ 9 * V := by
    calc
      1000000 * (b + 1) * V * (n + 1)
          = (1000000 * V) * ((b + 1) * (n + 1)) := by ring
      _ ≤ (1000000 * V) * (17 * A ^ 9) :=
          Nat.mul_le_mul_left _ hprod9
      _ = 17000000 * A ^ 9 * V := by ring
  -- The setup part is at most `3 * A^9 * V`.
  have hA9 : 1 ≤ A ^ 9 := Nat.one_le_pow 9 A hA
  have hsetup' : setup + 2 * q ≤ 3 * A ^ 9 * V := by
    calc
      setup + 2 * q ≤ V + 2 * V := by omega
      _ = 3 * V := by ring
      _ ≤ 3 * A ^ 9 * V :=
          Nat.mul_le_mul_right V
            (Nat.le_mul_of_pos_right 3 (show 0 < A ^ 9 by omega))
  constructor
  · calc
      setup + 2 * q + 1000000 * (b + 1) * V * (n + 1)
          ≤ 3 * A ^ 9 * V + 17000000 * A ^ 9 * V :=
            Nat.add_le_add hsetup' hmain
      _ = walshStrokeEnvelopeRateK * A ^ 9 * V := by
          unfold walshStrokeEnvelopeRateK; ring
  · calc
      setup + 2 * q + 1000000 * V ≤ 3 * V + 1000000 * V := by omega
      _ = 1000003 * V := by ring
      _ ≤ walshStrokeEnvelopeRateK * V := by
          unfold walshStrokeEnvelopeRateK
          exact Nat.mul_le_mul_right V (by norm_num)

/-- The envelope rate instantiated at `n = walshRepairChecks k`. -/
theorem walshStrokeEnvelopeRate_repairChecks
    (k m b V setup q : ℕ)
    (hV : 1 ≤ V)
    (hsetup : setup ≤ V)
    (hq : q ≤ V)
    (hb : b ≤ 16 * (walshBatchWidth k + 1) ^ 3) :
    setup + 2 * q + 1000000 * (b + 1) * V * (walshRepairChecks k + 1)
        ≤ walshStrokeEnvelopeRateK * (walshBatchWidth k + 1) ^ 9 * V ∧
    setup + 2 * q + 1000000 * V
        ≤ walshStrokeEnvelopeRateK * V :=
  walshStrokeEnvelopeRate k m (walshRepairChecks k) b V setup q
    hV hsetup hq hb (walshRepairChecks_le_batch' k)

#print axioms walshStrokeEnvelopeRate
#print axioms walshStrokeEnvelopeRate_repairChecks

end AdaptiveTape.NativeSite.AstraMint.WalshStrokeEnvelopeRate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
