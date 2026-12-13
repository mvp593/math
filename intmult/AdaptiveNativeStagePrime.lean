/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose
import AdaptiveNativeHalfMint
import AdaptiveNativeLedgerGeometry
import Mathlib.Data.Nat.Log

/-! # Staged prime word for the native ledger frame

`NativeLedger.framePrime parameter n` is, by definition in
`AdaptiveNativeLedgerGeometry`, the selected prime
`adaptivePrimeForArity (interchangeArity parameter n)` of
`InterchangeAdaptiveTemplate`.  That file proves (for every arity `m ≥ 2`)

* `adaptivePrimeForArity_spec`: the value is prime and exceeds its scale
  `s = max 3 (adaptiveScaleRoot (t / log₂(2+t))) ≥ 3`, where
  `t = log₂(2+m)`; hence the prime is `> 3`, in particular odd;
* `adaptivePrimeForArity_le_four_log`: the value is `≤ 4 * log₂(2+m)`.

For a sufficiently large stage arity `A = interchangeArity parameter n`
(concretely `A ≥ 14`, so `t = log₂(2+A) ≥ 4`), we have
`4t ≤ 2^t ≤ 2 + A`, hence `framePrime ≤ 2 + A` and
`Nat.clog 2 (framePrime) ≤ Nat.clog 2 (2 + A)`.
The binary word `born (framePrime parameter n)` therefore has length
`≤ Nat.clog 2 (framePrime) + 1 ≤ Nat.clog 2 (A + 2) + 1`, and
`halfMint` of it has length at most one more, i.e. `≤ Nat.clog 2 (A+2) + 2`.
-/

namespace AdaptiveNativeStagePrime

open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLedger
open AdaptiveTape.NativePairLoop.Path

noncomputable section

/-- The binary word coding the frame prime of the native ledger stage. -/
def stagePrimeWord (parameter n : ℕ) : Word :=
  OAI.Computability.IntegerMultiplication.Carry.born (framePrime parameter n)

/-- The half-inverse mint of the frame-prime word. -/
def stageHalfMint (parameter n : ℕ) : Word :=
  halfMint (stagePrimeWord parameter n)

/-! ## Auxiliary bounds on `born` -/

theorem pow_length_sub_one_le_born {N : ℕ} (hN : 0 < N) :
    2 ^ ((OAI.Computability.IntegerMultiplication.Carry.born N).length - 1) ≤ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h2 : N / 2 = 0
    · have hN1 : N = 1 := by omega
      subst hN1
      simp [OAI.Computability.IntegerMultiplication.Carry.birth (by decide : 0 < 1)]
    · have hpos : 0 < N / 2 := Nat.pos_of_ne_zero h2
      have hlt : N / 2 < N := Nat.div_lt_self hN (by decide)
      have hih := ih (N / 2) hlt hpos
      have hbirth := OAI.Computability.IntegerMultiplication.Carry.birth hN
      have hbirth2 := OAI.Computability.IntegerMultiplication.Carry.birth hpos
      have hlen2 : 0 < (OAI.Computability.IntegerMultiplication.Carry.born (N / 2)).length := by
        rw [hbirth2]
        simp
      have hlen : (OAI.Computability.IntegerMultiplication.Carry.born N).length
          = (OAI.Computability.IntegerMultiplication.Carry.born (N / 2)).length + 1 := by
        rw [hbirth]
        simp
      rw [hlen]
      have hexp : (OAI.Computability.IntegerMultiplication.Carry.born (N / 2)).length + 1 - 1
          = ((OAI.Computability.IntegerMultiplication.Carry.born (N / 2)).length - 1) + 1 := by
        omega
      rw [hexp, pow_succ]
      have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      omega

theorem born_length_le_clog_add_one (N : ℕ) :
    (OAI.Computability.IntegerMultiplication.Carry.born N).length ≤ Nat.clog 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 := pow_length_sub_one_le_born hN
    have h2 := Nat.le_pow_clog (by decide : 1 < 2) N
    have hle : (OAI.Computability.IntegerMultiplication.Carry.born N).length - 1
        ≤ Nat.clog 2 N :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
    omega

theorem four_mul_le_two_pow {t : ℕ} (ht : 4 ≤ t) : 4 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h4 : 4 ≤ 2 ^ t := by
      calc
        4 ≤ 4 * t := by omega
        _ ≤ 2 ^ t := ih
    calc
      4 * (t + 1) = 4 * t + 4 := by ring
      _ ≤ 2 ^ t + 2 ^ t := by omega
      _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

/-! ## The frame prime is odd and `> 2` (for every parameter) -/

theorem framePrime_prime_gt_two (parameter n : ℕ) :
    (framePrime parameter n).Prime ∧ 2 < framePrime parameter n := by
  have hspec := OAI.Computability.NearSquareRoot.AdaptiveTape.adaptivePrimeForArity_spec
    (frameArity parameter n)
  simp only [framePrime]
  refine ⟨hspec.2.2, ?_⟩
  have hs : 3 ≤ max 3 (OAI.Computability.NearSquareRoot.AdaptiveTape.adaptiveScaleRoot
      (Nat.log 2 (2 + frameArity parameter n)
        / Nat.log 2 (2 + Nat.log 2 (2 + frameArity parameter n)))) :=
    le_max_left 3 _
  omega

theorem framePrime_odd (parameter n : ℕ) : framePrime parameter n % 2 = 1 := by
  obtain ⟨hp, hgt⟩ := framePrime_prime_gt_two parameter n
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem value_stagePrimeWord (parameter n : ℕ) :
    value (stagePrimeWord parameter n) = framePrime parameter n := by
  simp [stagePrimeWord, OAI.Computability.IntegerMultiplication.Carry.birthValue]

/-! ## Length bounds for sufficiently large stage arity -/

theorem framePrime_le_two_add_arity {parameter n : ℕ}
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter n) :
    framePrime parameter n ≤ AdaptiveTape.interchangeArity parameter n + 2 := by
  have hA2 : 2 ≤ AdaptiveTape.interchangeArity parameter n := by omega
  have ht : 4 ≤ Nat.log 2 (2 + AdaptiveTape.interchangeArity parameter n) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      (2 : ℕ) ^ 4 = 16 := by norm_num
      _ ≤ 2 + AdaptiveTape.interchangeArity parameter n := by omega
  have hle4 := OAI.Computability.NearSquareRoot.AdaptiveTape.adaptivePrimeForArity_le_four_log
    (m := frameArity parameter n) (by
      simp only [frameArity]
      omega)
  have h4t : 4 * Nat.log 2 (2 + AdaptiveTape.interchangeArity parameter n)
      ≤ 2 + AdaptiveTape.interchangeArity parameter n := by
    calc
      4 * Nat.log 2 (2 + AdaptiveTape.interchangeArity parameter n)
          ≤ 2 ^ Nat.log 2 (2 + AdaptiveTape.interchangeArity parameter n) :=
        four_mul_le_two_pow ht
      _ ≤ 2 + AdaptiveTape.interchangeArity parameter n :=
        Nat.pow_log_le_self 2 (by omega)
  simp only [framePrime, frameArity] at hle4 ⊢
  omega

theorem stagePrimeWord_length_le {parameter n : ℕ}
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter n) :
    (stagePrimeWord parameter n).length
      ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter n + 2) + 1 := by
  have h1 := born_length_le_clog_add_one (framePrime parameter n)
  have h2 : Nat.clog 2 (framePrime parameter n)
      ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter n + 2) :=
    Nat.clog_mono_right 2 (by
      have h := framePrime_le_two_add_arity hA
      omega)
  simp only [stagePrimeWord]
  omega

theorem stageHalfMint_length_le {parameter n : ℕ}
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter n) :
    (stageHalfMint parameter n).length
      ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter n + 2) + 2 := by
  have h1 := length_halfMint (stagePrimeWord parameter n)
  have h2 := stagePrimeWord_length_le hA
  simp only [stageHalfMint]
  omega

/-! ## Combined staged-prime specification -/

theorem stagePrimeWord_spec (parameter n : ℕ)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter n) :
    (stagePrimeWord parameter n).length
        ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter n + 2) + 1 ∧
      (stageHalfMint parameter n).length
        ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter n + 2) + 2 ∧
      (value (stagePrimeWord parameter n)).Prime ∧
      2 < value (stagePrimeWord parameter n) ∧
      value (stagePrimeWord parameter n) % 2 = 1 ∧
      value (stagePrimeWord parameter n) = framePrime parameter n := by
  obtain ⟨hp, hgt⟩ := framePrime_prime_gt_two parameter n
  have hv := value_stagePrimeWord parameter n
  refine ⟨stagePrimeWord_length_le hA, stageHalfMint_length_le hA, ?_, ?_, ?_, hv⟩
  · rw [hv]; exact hp
  · rw [hv]; exact hgt
  · rw [hv]; exact framePrime_odd parameter n

end

end AdaptiveNativeStagePrime

#print axioms AdaptiveNativeStagePrime.pow_length_sub_one_le_born
#print axioms AdaptiveNativeStagePrime.born_length_le_clog_add_one
#print axioms AdaptiveNativeStagePrime.framePrime_prime_gt_two
#print axioms AdaptiveNativeStagePrime.stagePrimeWord_length_le
#print axioms AdaptiveNativeStagePrime.stageHalfMint_length_le
#print axioms AdaptiveNativeStagePrime.stagePrimeWord_spec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
