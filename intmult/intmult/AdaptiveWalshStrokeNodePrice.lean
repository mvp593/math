/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie

/-! # Widened Walsh node price at unchanged space (chapters 05-07)

The funded step budget (`AdaptiveWalshVisitStepBudget.stepBudgetNat`)
prices the ordinary local work
`K * (trace.length + 1) * volume + 8` against `stepM K k * weight`.
Here the internal local time is widened to

  `K * (trace.length + 1 + (W k + 1)^9) * volume + 8`,

where `W k = walshBatchWidth k` and the trace is quota-bounded by
`trace.length ≤ 112 * (W k + 1)^9`
(`AdaptiveWalshVisitStepBudget.trace_length_le`).  The widened factor
is at most `114 * (W k + 1)^9`, so the widened work already fits the
*existing* `stepBudgetNat` at the larger constant `2 * K` — no new
budget function and no change to the space/frame budget
(`Node.fundedD K`, unchanged) is needed.  All parameters (`K`, `k`,
the trace length, the volume and the record count) vary universally. -/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeSite.AstraMint.StrokeNodePrice
open NativeSite.AstraMint

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.SharedExecution.VisitSplice

noncomputable section

/-- **Generic widened-work arithmetic.**  For every quota-bounded trace
length `L ≤ 112 * (W k + 1)^9`, every volume bound
`vol ≤ cnt * (384 * k + 25)` with `1 ≤ cnt`, and every `K`, the widened
internal work `K * (L + 1 + (W k + 1)^9) * vol + 8` fits the existing
`stepBudgetNat` at the doubled constant `2 * K`, times the record
count `cnt`. -/
theorem widenedWork_le_stepBudgetNat_double {K k L vol cnt : ℕ}
    (hL : L ≤ 112 * (W k + 1) ^ 9)
    (hvol : vol ≤ cnt * (384 * k + 25))
    (hcnt : 1 ≤ cnt) :
    K * (L + 1 + (W k + 1) ^ 9) * vol + 8 ≤
      AdaptiveWalshVisitStepBudget.stepBudgetNat (2 * K) k * cnt := by
  have hP : 1 ≤ (W k + 1) ^ 9 := Nat.one_le_pow 9 _ (by omega)
  have hfactor : L + 1 + (W k + 1) ^ 9 ≤ 114 * (W k + 1) ^ 9 := by omega
  have h1 : K * (L + 1 + (W k + 1) ^ 9) * vol ≤
      (K * (114 * (W k + 1) ^ 9)) * (cnt * (384 * k + 25)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K hfactor) hvol
  have h2 : (8 : ℕ) ≤ 8 * (cnt * (384 * k + 25)) := by
    have hpos : 1 ≤ cnt * (384 * k + 25) := Nat.mul_pos hcnt (by omega)
    calc (8 : ℕ) = 8 * 1 := (mul_one 8).symm
      _ ≤ 8 * (cnt * (384 * k + 25)) := Nat.mul_le_mul_left 8 hpos
  have hhead : K * (114 * (W k + 1) ^ 9) + 8 ≤
      (2 * K) * (112 * (W k + 1) ^ 9 + 1) + 8 := by
    have heq : (2 * K) * (112 * (W k + 1) ^ 9 + 1) =
        K * (114 * (W k + 1) ^ 9) + (K * (110 * (W k + 1) ^ 9) + 2 * K) := by ring
    omega
  calc K * (L + 1 + (W k + 1) ^ 9) * vol + 8
      ≤ (K * (114 * (W k + 1) ^ 9)) * (cnt * (384 * k + 25)) +
          8 * (cnt * (384 * k + 25)) :=
        Nat.add_le_add h1 h2
    _ = (K * (114 * (W k + 1) ^ 9) + 8) * (384 * k + 25) * cnt := by ring
    _ ≤ ((2 * K) * (112 * (W k + 1) ^ 9 + 1) + 8) * (384 * k + 25) * cnt :=
        Nat.mul_le_mul_right cnt
          (Nat.mul_le_mul_right (384 * k + 25) hhead)
    _ = AdaptiveWalshVisitStepBudget.stepBudgetNat (2 * K) k * cnt := by
        unfold AdaptiveWalshVisitStepBudget.stepBudgetNat; ring

/-- **Widened work fits `stepM` at the doubled constant.**  For every
parent `p` (whose trace satisfies the quota bound
`trace.length ≤ 112 * (W p.k + 1)^9` unconditionally), the widened
internal local time `K * (trace.length + 1 + (W p.k + 1)^9) * volume + 8`
is at most `stepM (2 * K) p.k * Parent.weight p.k p.s`. -/
theorem widened_work_le_stepM (K : ℕ) (p : Parent) :
    ((K * (p.trace.length + 1 + (W p.k + 1) ^ 9) * p.volume + 8 : ℕ) : ℝ) ≤
      AdaptiveWalshVisitStepBudget.stepM (2 * K) p.k * Parent.weight p.k p.s := by
  have hnat : K * (p.trace.length + 1 + (W p.k + 1) ^ 9) * p.volume + 8 ≤
      AdaptiveWalshVisitStepBudget.stepBudgetNat (2 * K) p.k *
        count (A p.k) p.s :=
    widenedWork_le_stepBudgetNat_double
    (AdaptiveWalshVisitStepBudget.trace_length_le p)
    (AdaptiveWalshVisitStepBudget.volume_le p)
    (AdaptiveWalshVisitStepBudget.count_pos p.k p.s)
  have hcast : ((K * (p.trace.length + 1 + (W p.k + 1) ^ 9) * p.volume + 8 : ℕ) : ℝ) ≤
      (AdaptiveWalshVisitStepBudget.stepBudgetNat (2 * K) p.k : ℝ) *
        ((count (A p.k) p.s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans ?_
  unfold AdaptiveWalshVisitStepBudget.stepM
  exact mul_le_mul_of_nonneg_left
    (AdaptiveWalshVisitStepBudget.count_le_weight p.k p.s) (by positivity)

/-- **Polynomial bound at the larger constant.**  The doubled-constant
budget still obeys the same shape
`stepBudgetNat (2 * K) k ≤ C(K) * (k + 1) * (W k + 1)^9` with
`C(K) = 384 * (226 * K + 8)`. -/
theorem stepBudgetNat_double_le (K k : ℕ) :
    AdaptiveWalshVisitStepBudget.stepBudgetNat (2 * K) k ≤
      (384 * (226 * K + 8)) * (k + 1) * (W k + 1) ^ 9 := by
  have h := AdaptiveWalshVisitStepBudget.stepBudgetNat_le (2 * K) k
  have heq : (384 * (113 * (2 * K) + 8)) * (k + 1) * (W k + 1) ^ 9 =
      (384 * (226 * K + 8)) * (k + 1) * (W k + 1) ^ 9 := by ring
  rwa [heq] at h

/-- **Packaged node price: widened time, unchanged space.**  For every
node `n` of positive level and every `K`, the widened internal local
time of its parent fits `Node.fundedM (2 * K)` (through the existing
`stepM (2 * K) ≤ fundedM (2 * K)`), while the space side is exactly the
original funded bound at the *unchanged* `Node.fundedD K`:
`K * volume + 2 ≤ n.frame (fundedD K)` and `2 ≤ n.frame (fundedD K)`. -/
theorem widened_node_price (K : ℕ) (n : Node) (hl : 0 < n.s.level) :
    ((K * ((n.parent hl).trace.length + 1 + (W n.k + 1) ^ 9) *
        (n.parent hl).volume + 8 : ℕ) : ℝ) ≤
        Node.fundedM (2 * K) n.k * Parent.weight n.k n.s ∧
      K * (n.parent hl).volume + 2 ≤ n.frame (Node.fundedD K) ∧
      2 ≤ n.frame (Node.fundedD K) := by
  have hwork : ((K * ((n.parent hl).trace.length + 1 + (W n.k + 1) ^ 9) *
        (n.parent hl).volume + 8 : ℕ) : ℝ) ≤
      Node.fundedM (2 * K) n.k * Parent.weight n.k n.s := by
    refine (widened_work_le_stepM K (n.parent hl)).trans ?_
    exact mul_le_mul_of_nonneg_right (Node.stepM_le_fundedM (2 * K) n.k)
      (by unfold Parent.weight; positivity)
  have hframe : K * (n.parent hl).volume + 2 ≤ n.frame (Node.fundedD K) ∧
      2 ≤ n.frame (Node.fundedD K) := by
    obtain ⟨hcov, hres⟩ := AdaptiveWalshVisitStepBudget.frame_cover K n hl
    exact ⟨hcov.trans (Node.frame_mono (fun k => Node.frameD_le_fundedD K k) n),
      hres.trans (Node.frame_mono (fun k => Node.frameD_le_fundedD K k) n)⟩
  exact ⟨hwork, hframe.1, hframe.2⟩

#print axioms widenedWork_le_stepBudgetNat_double
#print axioms widened_work_le_stepM
#print axioms stepBudgetNat_double_le
#print axioms widened_node_price

end
end AdaptiveTape.NativeSite.AstraMint.StrokeNodePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
