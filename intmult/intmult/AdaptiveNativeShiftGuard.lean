/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntry

/-! # Explicit eventual gate for the dyadic shift factor

For a wide input of width `n`, put `m = interchangeArity parameter n`
and `d = Nat.clog 2 m` (the ceiling binary logarithm of `m`).  The
shift factor used downstream is `R = 2 ^ (6 * d * d)`.  This file proves:

* the pure arithmetic gate: if `6 * d ≤ m` and a positive `C` satisfies
  `Nat.clog 2 C ≤ (2 + m) ^ 89999`, then
  `Nat.clog 2 (R * C) ≤ (2 + m) ^ 90000` — exactly the `small`
  hypothesis shape required by `Radices` in `AdaptiveNativeEntry`;
* the eventually-true side condition `6 * d ≤ m`: as soon as
  `m ≥ 65` one has `6 * Nat.clog 2 m ≤ m` (for `d = Nat.clog 2 m ≥ 7`,
  `6 * d ≤ 2 ^ (d - 1) < m`), and the unbounded arity lemma
  `interchangeArity_ge_of_width_ge` supplies `m ≥ 65` above an explicit
  width threshold.

The cutoff chosen here depends on `parameter` and dominates both
`2 ^ 200010` and `adaptiveCutoffAt parameter` (in the form
`adaptiveCutoffAt parameter ≤ cutoff + 1` used downstream).
-/

namespace AdaptiveTape.NativeShiftGuard

open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeStepLedger

/-- Exponential domination: `6 * (k + 7) ≤ 2 ^ (k + 6)` for all `k`. -/
theorem six_mul_add_seven_le_two_pow (k : ℕ) : 6 * (k + 7) ≤ 2 ^ (k + 6) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc 6 * (k + 1 + 7) = 6 * (k + 7) + 6 := by ring
      _ ≤ 2 ^ (k + 6) + 2 ^ (k + 6) :=
        Nat.add_le_add ih ((by norm_num : (6 : ℕ) ≤ 2 ^ 6).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ = 2 ^ (k + 1 + 6) := by rw [pow_succ]; ring

/-- Once `m ≥ 65`, six times its ceiling binary logarithm fits in `m`. -/
theorem six_clog_le_of_ge_65 {m : ℕ} (hm : 65 ≤ m) :
    6 * Nat.clog 2 m ≤ m := by
  set d := Nat.clog 2 m with hddef
  have hd7 : 7 ≤ d := by
    by_contra h
    rw [not_le] at h
    have hle : m ≤ 2 ^ 6 :=
      (Nat.le_pow_clog (by norm_num) m).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    norm_num at hle
    omega
  have h2le : 2 ^ (d - 1) ≤ m := by
    by_contra h
    rw [not_le] at h
    have hclog := Nat.clog_le_of_le_pow (le_of_lt h)
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d = k + 7 := ⟨d - 7, by omega⟩
  have h6 : 6 * d ≤ 2 ^ (d - 1) := by
    rw [hk]
    have h := six_mul_add_seven_le_two_pow k
    have e : k + 7 - 1 = k + 6 := by omega
    rw [e]
    exact h
  exact h6.trans h2le

/-- **Pure arithmetic gate.**  With `d = Nat.clog 2 m`, `6 * d ≤ m`,
`R = 2 ^ (6 * d * d)`, and any positive `C` with
`Nat.clog 2 C ≤ (2 + m) ^ 89999`, the product `R * C` satisfies
`Nat.clog 2 (R * C) ≤ (2 + m) ^ 90000`. -/
theorem clog_shift_mul_le {m d C : ℕ} (hd : Nat.clog 2 m = d)
    (h6d : 6 * d ≤ m) (_hC : 0 < C)
    (hCsmall : Nat.clog 2 C ≤ (2 + m) ^ 89999) :
    Nat.clog 2 ((2 ^ (6 * d * d)) * C) ≤ (2 + m) ^ 90000 := by
  -- `C ≤ 2 ^ (2 + m) ^ 89999` from the smallness hypothesis.
  have hCle : C ≤ 2 ^ ((2 + m) ^ 89999) :=
    (Nat.le_pow_clog (by norm_num) C).trans
      (Nat.pow_le_pow_right (by norm_num) hCsmall)
  -- The product is at most the corresponding power of two.
  have hprod : (2 ^ (6 * d * d)) * C ≤ 2 ^ (6 * d * d + (2 + m) ^ 89999) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hCle
  -- `6 * d * d ≤ (1 + m) * (2 + m) ^ 89999`: use `6 * d ≤ m` and `d ≤ m`,
  -- and `(2 + m) ^ 89999 ≥ 2 + m`.
  have hdle : d ≤ m :=
    (Nat.le_mul_of_pos_left d (by norm_num : 0 < 6)).trans h6d
  have hpow1 : (2 + m) ^ 1 ≤ (2 + m) ^ 89999 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdd : 6 * d * d ≤ (1 + m) * (2 + m) ^ 89999 := by
    calc 6 * d * d = (6 * d) * d := by ring
      _ ≤ m * m := Nat.mul_le_mul h6d hdle
      _ ≤ (1 + m) * (2 + m) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (1 + m) * (2 + m) ^ 89999 :=
          Nat.mul_le_mul_left _ (by simpa using hpow1)
  -- Hence the exponent fits: `6dd + (2+m)^89999 ≤ (2+m)^90000`.
  have hgen : ∀ X a : ℕ, X * (2 + a) = X + (1 + a) * X := fun X a => by ring
  have hexp : 6 * d * d + (2 + m) ^ 89999 ≤ (2 + m) ^ 90000 := by
    calc 6 * d * d + (2 + m) ^ 89999
        ≤ (1 + m) * (2 + m) ^ 89999 + (2 + m) ^ 89999 :=
          Nat.add_le_add_right hdd _
      _ = (2 + m) ^ 89999 * (2 + m) := by rw [hgen]; exact Nat.add_comm _ _
      _ = (2 + m) ^ 90000 := (pow_succ (2 + m) 89999).symm
  exact Nat.clog_le_of_le_pow
    (hprod.trans (Nat.pow_le_pow_right (by norm_num) hexp))

/-- The explicit parameter-dependent cutoff: it dominates `2 ^ 200010`,
the width threshold forcing `interchangeArity parameter n ≥ 65`, and
`adaptiveCutoffAt parameter`. -/
def shiftGateCutoff (parameter : ℕ) : ℕ :=
  max (max (2 ^ 200010) (2 ^ ((2 ^ parameter * 7) ^ 2)))
    (adaptiveCutoffAt parameter)

theorem two_pow_200010_le_shiftGateCutoff (parameter : ℕ) :
    2 ^ 200010 ≤ shiftGateCutoff parameter :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem adaptiveCutoffAt_le_shiftGateCutoff_succ (parameter : ℕ) :
    adaptiveCutoffAt parameter ≤ shiftGateCutoff parameter + 1 :=
  Nat.le_succ_of_le (le_max_right _ _)

theorem arity_threshold_le_shiftGateCutoff (parameter : ℕ) :
    2 ^ ((2 ^ parameter * 7) ^ 2) ≤ shiftGateCutoff parameter :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- Above `shiftGateCutoff parameter`, the arity is at least `65` (by the
unbounded lemma `interchangeArity_ge_of_width_ge` at target `65`, whose
ceiling logarithm is `7`), hence `6 * Nat.clog 2 m ≤ m`. -/
theorem six_clog_interchangeArity_le {parameter n : ℕ}
    (hn : shiftGateCutoff parameter < n) :
    6 * Nat.clog 2 (interchangeArity parameter n)
      ≤ interchangeArity parameter n := by
  have hclog65 : Nat.clog 2 65 = 7 := by decide
  have htarget : 65 ≤ interchangeArity parameter n := by
    apply interchangeArity_ge_of_width_ge (b := parameter) (w := n) (target := 65)
    rw [hclog65]
    exact (arity_threshold_le_shiftGateCutoff parameter).trans (le_of_lt hn)
  exact six_clog_le_of_ge_65 htarget

/-- **Eventual shift gate for all wide inputs.**  For every parameter
(and in particular every `parameter ≥ 40000`), every width
`n > shiftGateCutoff parameter`, with `m = interchangeArity parameter n`
and `d = Nat.clog 2 m`, every positive `C` with
`Nat.clog 2 C ≤ (2 + m) ^ 89999` satisfies
`Nat.clog 2 ((2 ^ (6 * d * d)) * C) ≤ (2 + m) ^ 90000`. -/
theorem shiftGate_of_wide {parameter n C : ℕ}
    (hn : shiftGateCutoff parameter < n) (hC : 0 < C)
    (hCsmall : Nat.clog 2 C ≤ (2 + interchangeArity parameter n) ^ 89999) :
    Nat.clog 2 ((2 ^ (6 * Nat.clog 2 (interchangeArity parameter n)
        * Nat.clog 2 (interchangeArity parameter n))) * C)
      ≤ (2 + interchangeArity parameter n) ^ 90000 :=
  clog_shift_mul_le rfl (six_clog_interchangeArity_le hn) hC hCsmall

/-- Existential packaging of the eventual gate, with the cutoff kept
above `2 ^ 200010` and (in the downstream `≤ cutoff + 1` shape) above
`adaptiveCutoffAt parameter`. -/
theorem exists_shiftGateCutoff {parameter : ℕ} (_hpar : 40000 ≤ parameter) :
    ∃ cutoff : ℕ,
      2 ^ 200010 ≤ cutoff ∧
      adaptiveCutoffAt parameter ≤ cutoff + 1 ∧
      ∀ n : ℕ, cutoff < n → ∀ C : ℕ, 0 < C →
        Nat.clog 2 C ≤ (2 + interchangeArity parameter n) ^ 89999 →
        Nat.clog 2 ((2 ^ (6 * Nat.clog 2 (interchangeArity parameter n)
            * Nat.clog 2 (interchangeArity parameter n))) * C)
          ≤ (2 + interchangeArity parameter n) ^ 90000 :=
  ⟨shiftGateCutoff parameter,
   two_pow_200010_le_shiftGateCutoff parameter,
   adaptiveCutoffAt_le_shiftGateCutoff_succ parameter,
   fun n hn C hC hsmall => shiftGate_of_wide hn hC hsmall⟩

#print axioms six_clog_le_of_ge_65
#print axioms clog_shift_mul_le
#print axioms six_clog_interchangeArity_le
#print axioms shiftGate_of_wide
#print axioms exists_shiftGateCutoff

end AdaptiveTape.NativeShiftGuard
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
