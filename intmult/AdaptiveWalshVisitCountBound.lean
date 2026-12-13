/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalCore
import AdaptiveWalshVisitSize
import AdaptiveWalshKernelFactorization
import AdaptiveWalshHermite
import AdaptiveWalshParameters

set_option maxHeartbeats 1000000

/-! # All-`k` visit-count bound for `physicalCore`

Goal: `(physicalCore k).length ≤ 112 * (W k + 1) ^ 9` for **every** `k`,
with no eventual hypothesis and no polynomial in `k` on the right side.

Proof route. `physicalCore_erasure` identifies the length with
`scheduledCoreChildLedger k`, and `scheduledCoreChildLedger_splitBudget`
splits that length into a predictor invoice and a conversion invoice:

* predictors `≤ 4 * walshWindowDegree k * (commonAxes k * W k *
  (2 * freeDegree k + 1))`, where (by the definitions in
  `AdaptiveWalshCoreRequestBudget`)
  `commonAxes k = 2 * (walshRoutingGeometry (walshHalfLabels k)
  (walshAlphabetExponent k)).D` — the query/routing geometry — and
  `freeDegree k = (1 + walshAlphabetExponent k) ^
  (2 * walshHalfLabels k)`;
* conversions `* walshQueryCount k ^ 3 ≤ 4 * A k * W k`.

Each factor is then bounded by a fixed power of the batch width
`W k = walshBatchWidth k`:

* `walshWindowDegree k ≤ W k ^ 5` (the unconditional chain reproved
  from `AdaptiveWalshFenceBound.walshWindowDegree_le_batch_pow_five`);
* `commonAxes k ≤ 8 * W k ^ 2`: the routing geometry satisfies
  `D ≤ 1 + (1 + (2d) * 2^b) ^ (2 - 1)` (`BitRoutingGeometry.dim_bound`),
  and both `d = walshHalfLabels k ≤ W k` and `2^b ≤ W k` hold;
* `freeDegree k ≤ W k`: `1 + b ≤ 2 ^ b`, so
  `freeDegree k ≤ (2 ^ b) ^ (2 * d)`, the alphabet factor of `W k`
  (the free-incidence label count);
* conversions `≤ 16 * W k ^ 2` since `walshQueryCount k ≥ 1` and
  `A k ≤ 4 * W k` (`VisitSplice.A_le_W`).

Hence predictors `≤ 96 * W k ^ 9`, conversions `≤ 16 * W k ^ 9`, and
`(physicalCore k).length ≤ 112 * (W k + 1) ^ 9` for all `k`. -/

namespace AdaptiveTape.SharedExecution.VisitCountBound

open OAI.Computability.NearSquareRoot PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion

/-- The batch width is positive. -/
theorem W_pos (k : ℕ) : 0 < W k := by
  unfold W walshBatchWidth walshShiftCount
  positivity

theorem one_le_W (k : ℕ) : 1 ≤ W k := W_pos k

/-- `2 ^ (walshQueryExponent k + 1) ≤ W k`: the shift count is
`(2 ^ (e+1)) ^ (6 * (e+1))` and `W k` is a multiple of it. -/
theorem two_pow_succ_le_W (k : ℕ) :
    2 ^ (walshQueryExponent k + 1) ≤ W k := by
  have hstep : 2 ^ (walshQueryExponent k + 1) ≤
      (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
    conv_lhs => rw [← pow_one (2 ^ (walshQueryExponent k + 1))]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) (by omega)
  have hshiftEq : walshShiftCount k =
      (2 ^ (walshQueryExponent k + 1)) ^ (6 * (walshQueryExponent k + 1)) := by
    unfold walshShiftCount walshShiftMoment walshShiftDegree
    rw [walshQueryCount_clog]
  have hshiftLe : walshShiftCount k ≤ W k := by
    unfold W walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [hshiftEq] at hshiftLe
  exact hstep.trans hshiftLe

/-- `walshQueryExponent k ≤ W k` (in fact `e + 1 ≤ 2 ^ (e+1) ≤ W k`). -/
theorem queryExponent_le_W (k : ℕ) : walshQueryExponent k ≤ W k :=
  (by omega : walshQueryExponent k ≤ walshQueryExponent k + 1).trans
    (Nat.lt_two_pow_self.le.trans (two_pow_succ_le_W k))

/-- Window degree bound (unconditional; same chain as
`AdaptiveWalshFenceBound.walshWindowDegree_le_batch_pow_five`). -/
theorem windowDegree_le_W_pow_five (k : ℕ) :
    walshWindowDegree k ≤ W k ^ 5 := by
  have hQe : walshQueryCount k ≤ 2 ^ (walshQueryExponent k + 1) := by
    unfold walshQueryCount
    have h := Nat.one_le_two_pow (n := walshQueryExponent k)
    rw [pow_succ]
    omega
  have h2eB : 2 ^ (walshQueryExponent k + 1) ≤ W k := two_pow_succ_le_W k
  have hQB : walshQueryCount k ≤ W k := hQe.trans h2eB
  have heB : walshQueryExponent k + 1 ≤ W k :=
    (Nat.lt_two_pow_self (n := walshQueryExponent k + 1)).le.trans h2eB
  have hmom : walshShiftMoment k = 6 * (walshQueryExponent k + 1) := by
    unfold walshShiftMoment walshShiftDegree
    rw [walshQueryCount_clog]
  have hradius : walshWindowRadius k ≤
      W k * (6 * (walshQueryExponent k + 1)) + 1 := by
    unfold walshWindowRadius
    rw [hmom]
    have hle : walshQueryCount k * (6 * (walshQueryExponent k + 1)) ≤
        W k * (6 * (walshQueryExponent k + 1)) :=
      Nat.mul_le_mul_right _ hQB
    have hsqrtmono := Nat.sqrt_le_sqrt hle
    have h1 := Nat.sqrt_le_self (walshQueryCount k * (6 * (walshQueryExponent k + 1)))
    omega
  have hB4 : 4 ≤ W k := by
    have he1 : 1 ≤ walshQueryExponent k := Nat.one_le_two_pow
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ walshQueryExponent k + 1)).trans h2eB
  have hB1 : 1 ≤ W k := one_le_W k
  have hrad2 : walshWindowRadius k ≤ 6 * W k ^ 2 + 1 := by
    refine hradius.trans ?_
    have hmul : W k * (6 * (walshQueryExponent k + 1)) ≤
        W k * (6 * W k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 heB)
    have hsq : W k * (6 * W k) = 6 * W k ^ 2 := by ring
    omega
  unfold walshWindowDegree
  calc
    4 * walshWindowRadius k ≤ 4 * (6 * W k ^ 2 + 1) :=
      Nat.mul_le_mul_left 4 hrad2
    _ ≤ 28 * W k ^ 2 := by
      have hsq1 : 1 ≤ W k ^ 2 := Nat.one_le_pow 2 _ hB1
      omega
    _ ≤ W k ^ 2 * W k ^ 3 := by
      have h28 : (28 : ℕ) ≤ W k ^ 3 :=
        (by decide : (28 : ℕ) ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hB4 3)
      calc
        28 * W k ^ 2 ≤ W k ^ 3 * W k ^ 2 :=
          Nat.mul_le_mul_right _ h28
        _ = W k ^ 2 * W k ^ 3 := by ring
    _ = W k ^ 5 := by rw [← pow_add]

/-- `2 ^ walshAlphabetExponent k ≤ W k`: it is at most the alphabet
factor `(2 ^ b) ^ (2 * d)` of `W k`, since `2 * d ≥ 1`. -/
theorem two_pow_alphabet_le_W (k : ℕ) :
    2 ^ walshAlphabetExponent k ≤ W k := by
  have hd : 1 ≤ walshHalfLabels k := le_max_left ..
  have hfactor : (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ W k := by
    unfold W walshBatchWidth
    exact Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  calc 2 ^ walshAlphabetExponent k
      = (2 ^ walshAlphabetExponent k) ^ 1 := (pow_one _).symm
    _ ≤ (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) :=
        Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) (by omega)
    _ ≤ W k := hfactor

/-- `walshHalfLabels k ≤ W k`, from `walshHalfLabels_bounds` and
`walshQueryExponent k ≤ W k`. -/
theorem halfLabels_le_W (k : ℕ) : walshHalfLabels k ≤ W k :=
  (walshHalfLabels_bounds k).1.trans (queryExponent_le_W k)

/-- Query-geometry bound: the common axis count
`2 * (walshRoutingGeometry d b).D` is at most `8 * W k ^ 2`, via
`BitRoutingGeometry.dim_bound` at `ℓ = 2`. -/
theorem commonAxes_le (k : ℕ) :
    2 * (walshRoutingGeometry (walshHalfLabels k)
      (walshAlphabetExponent k)).D ≤ 8 * W k ^ 2 := by
  have hD := (walshRoutingGeometry (walshHalfLabels k)
    (walshAlphabetExponent k)).dim_bound
  simp only [show 2 - 1 = 1 from rfl, pow_one] at hD
  have hd := halfLabels_le_W k
  have hb := two_pow_alphabet_le_W k
  have hprod : (2 * walshHalfLabels k) * 2 ^ walshAlphabetExponent k ≤
      2 * (W k * W k) :=
    Nat.mul_le_mul (by omega : 2 * walshHalfLabels k ≤ 2 * W k)
      hb |>.trans_eq (by ring)
  have hW2 : 1 ≤ W k * W k := Nat.mul_pos (W_pos k) (W_pos k)
  have hsq : W k * W k = W k ^ 2 := by ring
  -- `D ≤ 1 + (2d) * 2^b` and `(2d) * 2^b ≤ 2 * W^2`, `1 ≤ W^2`.
  have hD' : (walshRoutingGeometry (walshHalfLabels k)
        (walshAlphabetExponent k)).D ≤
      1 + (1 + (2 * walshHalfLabels k) * 2 ^ walshAlphabetExponent k) := hD
  have hW2' : 1 ≤ W k ^ 2 := Nat.one_le_pow 2 _ (one_le_W k)
  calc 2 * (walshRoutingGeometry (walshHalfLabels k)
          (walshAlphabetExponent k)).D
      ≤ 2 * (1 + (1 + (2 * walshHalfLabels k) * 2 ^ walshAlphabetExponent k)) :=
        Nat.mul_le_mul_left 2 hD'
    _ ≤ 2 * (W k ^ 2 + (W k ^ 2 + 2 * (W k * W k))) := by
        apply Nat.mul_le_mul_left
        have h1 : (1 : ℕ) ≤ W k ^ 2 := hW2'
        omega
    _ = 8 * W k ^ 2 := by rw [← hsq]; ring

/-- Free-incidence bound: `freeDegree k = (1 + b) ^ (2 * d) ≤ W k`,
since `1 + b ≤ 2 ^ b` makes it at most the alphabet factor of `W k`. -/
theorem freeDegree_le_W (k : ℕ) :
    (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ W k := by
  have h1 : 1 + walshAlphabetExponent k ≤ 2 ^ walshAlphabetExponent k := by
    have h := Nat.lt_two_pow_self (n := walshAlphabetExponent k)
    omega
  have hfactor : (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ W k := by
    unfold W walshBatchWidth
    exact Nat.le_mul_of_pos_left _ (by unfold walshShiftCount; positivity)
  exact (Nat.pow_le_pow_left h1 _).trans hfactor

/-- **All-`k` visit-count bound:** `(physicalCore k).length ≤
112 * (W k + 1) ^ 9`, from `scheduledCoreChildLedger_splitBudget`
plus the factor bounds above. No eventual hypothesis, no `k`-polynomial. -/
theorem physicalCore_length_le (k : ℕ) :
    (physicalCore k).length ≤ 112 * (W k + 1) ^ 9 := by
  obtain ⟨hlen, hp, hc⟩ := scheduledCoreChildLedger_splitBudget k
  -- The three invoices, with the private `let`/`commonAxes`/`freeDegree`
  -- already unfolded in the *types* of `hp`/`hc` (checking against an
  -- explicit expanded type here would force a full `whnf` of the huge
  -- ledger definitions and time out). We keep them in `let`-form and
  -- only ever rewrite inside them through these named equalities.
  -- Predictor invoice (from `hp`, via the public length lemma):
  --   `4 * P ≤ 4 * degree * (axes * W * (2 * free + 1))`.
  have hp' : 4 * (scheduledPredictorChildLedger k).length ≤
      4 * walshWindowDegree k *
        ((2 * (walshRoutingGeometry (walshHalfLabels k)
            (walshAlphabetExponent k)).D) * W k *
          (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) := by
    have h1 := scheduledPredictorChildLedger_length k
    have h2 := scheduledFilmRequests_length_le k
    rw [h1]
    calc 4 * (walshWindowDegree k * (scheduledFilmRequests k).length)
        ≤ 4 * (walshWindowDegree k *
            ((2 * (walshRoutingGeometry (walshHalfLabels k)
                (walshAlphabetExponent k)).D) * W k *
              (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1))) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_left _ h2
      _ = 4 * walshWindowDegree k *
            ((2 * (walshRoutingGeometry (walshHalfLabels k)
                (walshAlphabetExponent k)).D) * W k *
              (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) := by
          ring
  -- Conversion invoice, in the public length form.
  have hc' : (4 * (scheduledCheckLedger k).length) * walshQueryCount k ^ 3 ≤
      4 * A k * W k := by
    rw [scheduledCheckLedger_length]
    have h := repairVisit_mul_queryCube_le k
    calc 4 * (Fintype.card (WalshFilmLabel k) * walshRepairChecks k * A k) *
            walshQueryCount k ^ 3
        = (4 * Fintype.card (WalshFilmLabel k) * walshRepairChecks k * A k) *
            walshQueryCount k ^ 3 := by ring
      _ ≤ 4 * A k * W k := h
  have hlen' : (scheduledCoreChildLedger k).length =
      4 * (scheduledPredictorChildLedger k).length +
        4 * (scheduledCheckLedger k).length :=
    scheduledCoreChildLedger_length k
  have hl := congrArg List.length (physicalCore_erasure k)
  rw [List.length_map] at hl
  have hW1 : 1 ≤ W k := one_le_W k
  have hq : 1 ≤ walshQueryCount k ^ 3 := by
    have : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
    exact Nat.one_le_pow 3 _ this
  -- Conversions: `C ≤ C * q^3 ≤ 4 * A * W ≤ 16 * W^2 ≤ 16 * W^9`.
  have hconv : 4 * (scheduledCheckLedger k).length ≤ 16 * W k ^ 9 := by
    have hA : A k ≤ 4 * W k := VisitSplice.A_le_W k
    have h1 : 4 * (scheduledCheckLedger k).length ≤
        (4 * (scheduledCheckLedger k).length) * walshQueryCount k ^ 3 :=
      Nat.le_mul_of_pos_right _ (by exact pow_pos (by unfold walshQueryCount; positivity) 3)
    have h2 : (4 * (scheduledCheckLedger k).length) * walshQueryCount k ^ 3 ≤
        16 * W k ^ 2 := by
      refine hc'.trans ?_
      calc 4 * A k * W k ≤ 4 * (4 * W k) * W k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hA)
        _ = 16 * W k ^ 2 := by ring
    have h3 : (16 : ℕ) * W k ^ 2 ≤ 16 * W k ^ 9 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hW1 (by decide))
    omega
  -- Predictors: `≤ 4 * W^5 * (8 * W^2 * W * (2 * W + 1)) ≤ 96 * W^9`.
  have hpred : 4 * (scheduledPredictorChildLedger k).length ≤ 96 * W k ^ 9 := by
    have hwin := windowDegree_le_W_pow_five k
    have hax := commonAxes_le k
    have hfree := freeDegree_le_W k
    have hstep1 : 4 * walshWindowDegree k *
          ((2 * (walshRoutingGeometry (walshHalfLabels k)
              (walshAlphabetExponent k)).D) * W k *
            (2 * (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) + 1)) ≤
        4 * W k ^ 5 * ((8 * W k ^ 2) * W k * (2 * W k + 1)) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left 4 hwin)
      apply Nat.mul_le_mul (Nat.mul_le_mul hax le_rfl)
      omega
    have hstep2 : 4 * W k ^ 5 * ((8 * W k ^ 2) * W k * (2 * W k + 1)) ≤
        96 * W k ^ 9 := by
      have h1 : 2 * W k + 1 ≤ 3 * W k := by omega
      have h2 : (8 * W k ^ 2) * W k * (2 * W k + 1) ≤ (8 * W k ^ 2) * W k * (3 * W k) := by
        apply Nat.mul_le_mul_left
        exact h1
      calc 4 * W k ^ 5 * ((8 * W k ^ 2) * W k * (2 * W k + 1))
          ≤ 4 * W k ^ 5 * ((8 * W k ^ 2) * W k * (3 * W k)) :=
            Nat.mul_le_mul_left _ h2
        _ = 96 * W k ^ 9 := by ring
    exact hp'.trans (hstep1.trans hstep2)
  -- Assemble: length `= predictors + conversions ≤ 112 * W^9 ≤ 112 * (W+1)^9`.
  have hlen_eq : (physicalCore k).length =
      4 * (scheduledPredictorChildLedger k).length +
        4 * (scheduledCheckLedger k).length := by
    rw [hl, hlen']
  have hpow : W k ^ 9 ≤ (W k + 1) ^ 9 :=
    Nat.pow_le_pow_left (Nat.le_succ _) 9
  rw [hlen_eq]
  calc 4 * (scheduledPredictorChildLedger k).length +
        4 * (scheduledCheckLedger k).length
      ≤ 96 * W k ^ 9 + 16 * W k ^ 9 := Nat.add_le_add hpred hconv
    _ = 112 * W k ^ 9 := by ring
    _ ≤ 112 * (W k + 1) ^ 9 := Nat.mul_le_mul_left 112 hpow

#print axioms W_pos
#print axioms windowDegree_le_W_pow_five
#print axioms commonAxes_le
#print axioms freeDegree_le_W
#print axioms physicalCore_length_le

end AdaptiveTape.SharedExecution.VisitCountBound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
