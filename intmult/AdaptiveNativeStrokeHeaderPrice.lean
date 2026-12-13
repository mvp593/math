/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCount

/-! # Compact header price for deterministic label/anchor generation

For a varying `StrokeRank.PlanJob` (its own `m ≥ 2`, slot width `f`, bias
and moves), at the *actually selected* `p = adaptivePrimeForArity m` and
`k = adaptiveLabelRadixExponent p m` (chapters 03–04), the size of the
compact tally header tuple

`(tally p, tally (2p-1), tally (2^k), tally (card (Word p (2^k))),
  tally (card (Lbl p k)))`

is `Dom` in `R = StrokeRank.R m`.  The size is
`2·(p + (2p-1) + 2^k + cardWord + cardLbl) + 9`; the sharp selected-label
exponent bounds (`StrokeLabels.selected_labels_bounds`,
`StrokeLabels.selected_exponents`) bound every component by
`2^(64t²+3204t+6912)`, `t = log₂(2+m)`, which is absorbed by
`2^(600000·(t+1)²)` (`StrokeLogDom.planJob_two_pow_log_dom`), hence by a
fixed power of `R+1`.  All parameters vary; nothing is hardcoded.
No downstream imports. -/

namespace AdaptiveTape.StrokeMinor.HeaderPrice31

open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot.Interchange
  OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape
open AdaptiveTape.AstraPivot

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
set_option maxRecDepth 6000

/-- **Exact header size, all parameters varying.**  For every `p k`, the
codec `size` of the five-tally header tuple is
`2·(p + (2p-1) + 2^k + card (Word p (2^k)) + card (Lbl p k)) + 9`. -/
theorem header_size_eq (p k : ℕ) :
    size (tally p, tally (2 * p - 1), tally (2 ^ k),
      tally (Fintype.card (Word p (2 ^ k))), tally (Fintype.card (Lbl p k))) =
      2 * (p + (2 * p - 1) + 2 ^ k + Fintype.card (Word p (2 ^ k)) +
        Fintype.card (Lbl p k)) + 9 := by
  simp only [size_prod, size_tally, tally_length]
  ring

/-- **Main statement.**  The size of the compact tally header at the
actually selected `p, k` for the job's own `m` is `Dom` in
`StrokeRank.R m`, uniformly over all varying plan jobs. -/
theorem header_price_dom :
    Dom (fun j : StrokeRank.PlanJob => StrokeRank.R j.m)
      (fun j : StrokeRank.PlanJob =>
        size (tally (adaptivePrimeForArity j.m),
          tally (2 * adaptivePrimeForArity j.m - 1),
          tally (2 ^ adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m),
          tally (Fintype.card
            (Word (adaptivePrimeForArity j.m)
              (2 ^ adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m))),
          tally (Fintype.card
            (Lbl (adaptivePrimeForArity j.m)
              (adaptiveLabelRadixExponent (adaptivePrimeForArity j.m) j.m))))) := by
  refine StrokeLogDom.planJob_two_pow_log_dom.mono (fun j => ?_)
  set p := adaptivePrimeForArity j.m with hp_def
  set k := adaptiveLabelRadixExponent p j.m with hk_def
  set t := Nat.log 2 (2 + j.m) with ht_def
  set E := 64 * t ^ 2 + 3204 * t + 6912 with hE_def
  set A := 2 ^ E with hA_def
  obtain ⟨hp4, hcardLbl, -⟩ := StrokeLabels.selected_labels_bounds j.hm
  obtain ⟨-, -, hkexp⟩ := StrokeLabels.selected_exponents j.hm
  have hp_pos : 0 < p := by
    have h := (adaptivePrimeForArity_spec j.m).2.2
    exact h.pos
  have hp1 : 1 ≤ 2 * p - 1 := by omega
  -- Every component is at most `A = 2^E`.
  have hEleA : E ≤ A := Nat.le_of_lt Nat.lt_two_pow_self
  have h4tE : 4 * t ≤ E := by rw [hE_def]; omega
  have hpA : p ≤ A := (hp4.trans h4tE).trans hEleA
  have h2pA : 2 * p - 1 ≤ 2 * A := by omega
  have hk_le : k ≤ E := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * (2 * p - 1) ^ 2 :=
          Nat.mul_le_mul_left k (Nat.one_le_pow 2 _ hp1)
      _ ≤ E := hkexp
  have h2kA : 2 ^ k ≤ A := Nat.pow_le_pow_right (by norm_num) hk_le
  have hwordA : Fintype.card (Word p (2 ^ k)) ≤ A := by
    have hle : k * (2 * p - 1) ≤ E := by
      calc k * (2 * p - 1) = k * ((2 * p - 1) * 1) := by ring
        _ ≤ k * ((2 * p - 1) * (2 * p - 1)) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ hp1)
        _ = k * (2 * p - 1) ^ 2 := by ring
        _ ≤ E := hkexp
    calc Fintype.card (Word p (2 ^ k)) = (2 ^ k) ^ (2 * p - 1) :=
          OAI.Computability.NearSquareRoot.Interchange.card_word p (2 ^ k)
      _ = 2 ^ (k * (2 * p - 1)) := by rw [pow_mul]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hle
      _ = A := rfl
  have hlblA : Fintype.card (Lbl p k) ≤ A := hcardLbl
  -- The tuple size is at most `10A + 9 ≤ 16A = 2^(E+4)`.
  have hA2 : 2 ≤ A := by
    have hE1 : 1 ≤ E := by rw [hE_def]; omega
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE1
  have hsize : size (tally p, tally (2 * p - 1), tally (2 ^ k),
        tally (Fintype.card (Word p (2 ^ k))), tally (Fintype.card (Lbl p k))) ≤
      2 ^ (600000 * (t + 1) ^ 2) := by
    rw [header_size_eq]
    have h1 : 2 * (p + (2 * p - 1) + 2 ^ k + Fintype.card (Word p (2 ^ k)) +
          Fintype.card (Lbl p k)) + 9 ≤ 16 * A := by omega
    have h2 : 16 * A = 2 ^ (E + 4) := by
      conv_rhs => rw [show E + 4 = 4 + E by ring, pow_add]
      rw [hA_def]; norm_num
    have hX1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hXt : t ≤ (t + 1) ^ 2 := by
      calc t ≤ t + 1 := by omega
        _ = (t + 1) ^ 1 := by ring
        _ ≤ (t + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hXt2 : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hE4 : E + 4 ≤ 600000 * (t + 1) ^ 2 := by
      have hle : E ≤ 10180 * (t + 1) ^ 2 := by
        rw [hE_def]
        calc 64 * t ^ 2 + 3204 * t + 6912
            ≤ 64 * (t + 1) ^ 2 + 3204 * (t + 1) ^ 2 + 6912 * (t + 1) ^ 2 := by
              exact Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_left 64 hXt2) (Nat.mul_le_mul_left 3204 hXt))
                (Nat.mul_le_mul_left 6912 hX1)
          _ = 10180 * (t + 1) ^ 2 := by ring
      omega
    refine h1.trans ?_
    rw [h2]
    exact Nat.pow_le_pow_right (by norm_num) hE4
  exact hsize

#print axioms header_size_eq
#print axioms header_price_dom

end

end AdaptiveTape.StrokeMinor.HeaderPrice31
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
