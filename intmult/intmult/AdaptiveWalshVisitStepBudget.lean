/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTie
import AdaptiveWalshVisitCountBound

/-! # Step-budget numbers for `Node.Step` (VisitSplice)

This file supplies only the *numerical* budgets that `Node.Step`
(see `AdaptiveWalshVisitTie`) consumes:

* an explicit multiplier `stepM K k : ℝ` such that, for every parent
  `p` of positive level with positive record count, the ordinary work
  `K * (p.trace.length + 1) * p.volume + 8` fits in
  `stepM K p.k * Parent.weight p.k p.s`;
* a polynomial bound `stepM K k ≤ C(K) * (k+1) * (W k + 1)^9` with the
  explicit constant `C(K) = 384 * (113 * K + 8)`;
* a frame multiplier `frameD K` whose `Node.frame` covers
  `K * p.volume + 2` (hence in particular `2 ≤ frame`, the reserve
  demanded by `Node.Step`).

Ingredients, all unconditional:
`Parent.volume = count * (384*k+24) + 1`,
`Parent.weight = count * sqrt (grow (A k) level)` with
`grow = 2 * (A k)^level ≥ 2` (since `A k ≥ 2`), so `weight ≥ count`;
and `p.trace.length = (physicalCore p.k).length ≤ 112 * (W k+1)^9`
(`Parent.trace_perm` + `VisitCountBound.physicalCore_length_le`). -/

set_option maxHeartbeats 1000000

namespace AdaptiveWalshVisitStepBudget

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.SharedExecution.VisitSplice

noncomputable section

/-- Record count of a shape is positive: `count = pref * (2^grow * suff)`. -/
theorem count_pos (k : ℕ) (s : Shape) : 0 < count (A k) s := by
  unfold count PhysicalWalshNode.inner
  exact Nat.mul_pos s.pref_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < 2) _) s.suff_pos)

/-- `grow (A k) level ≥ 1` (in fact `≥ 2`, as `A k ≥ 2`). -/
theorem one_le_grow (k : ℕ) (j : ℕ) : 1 ≤ grow (A k) j := by
  have hA : 1 ≤ A k := by have h := AdaptiveTape.SharedExecution.VisitSplice.A_ge_two k; omega
  unfold grow
  have : 1 ≤ (A k) ^ j := Nat.one_le_pow j _ hA
  omega

/-- The weight dominates the bare record count (real-valued). -/
theorem count_le_weight (k : ℕ) (s : Shape) :
    ((count (A k) s : ℕ) : ℝ) ≤ Parent.weight k s := by
  unfold Parent.weight
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((grow (A k) s.level : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast one_le_grow k s.level
  calc ((count (A k) s : ℕ) : ℝ)
      = (count (A k) s : ℝ) * 1 := (mul_one _).symm
    _ ≤ (count (A k) s : ℝ) * Real.sqrt ((grow (A k) s.level : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := rfl

/-- Trace length bound via `trace_perm` and the all-`k` count bound. -/
theorem trace_length_le (p : Parent) :
    p.trace.length ≤ 112 * (W p.k + 1) ^ 9 := by
  rw [p.trace_perm.length_eq]
  exact AdaptiveTape.SharedExecution.VisitCountBound.physicalCore_length_le p.k

/-- `volume ≤ count * (384*k+25)`, using `1 ≤ count`. -/
theorem volume_le (p : Parent) :
    p.volume ≤ count (A p.k) p.s * (384 * p.k + 25) := by
  have hc : 1 ≤ count (A p.k) p.s := count_pos p.k p.s
  unfold Parent.volume
  calc count (A p.k) p.s * (384 * p.k + 24) + 1
      ≤ count (A p.k) p.s * (384 * p.k + 24) + count (A p.k) p.s :=
        Nat.add_le_add_left hc _
    _ = count (A p.k) p.s * (384 * p.k + 25) := by ring

/-- The explicit natural-number budget behind `stepM`. -/
def stepBudgetNat (K k : ℕ) : ℕ :=
  (K * (112 * (W k + 1) ^ 9 + 1) + 8) * (384 * k + 25)

/-- The explicit multiplier `M(k)` for `Node.Step`, as a real. -/
def stepM (K : ℕ) (k : ℕ) : ℝ := (stepBudgetNat K k : ℝ)

/-- **Ordinary-work budget.** For every parent `p` (any level; the
level positivity is only needed downstream to form `Node.parent`),
`K * (p.trace.length+1) * p.volume + 8 ≤ stepM K p.k * weight`. -/
theorem step_work_le (K : ℕ) (p : Parent) :
    ((K * (p.trace.length + 1) * p.volume + 8 : ℕ) : ℝ) ≤
      stepM K p.k * Parent.weight p.k p.s := by
  have hc : 1 ≤ count (A p.k) p.s := count_pos p.k p.s
  have hlen := trace_length_le p
  have hvol := volume_le p
  -- Natural-number bound: work ≤ budgetNat * count.
  have hnat : K * (p.trace.length + 1) * p.volume + 8 ≤
      stepBudgetNat K p.k * count (A p.k) p.s := by
    have h1 : K * (p.trace.length + 1) * p.volume ≤
        (K * (112 * (W p.k + 1) ^ 9 + 1)) *
          (count (A p.k) p.s * (384 * p.k + 25)) := by
      have hL : p.trace.length + 1 ≤ 112 * (W p.k + 1) ^ 9 + 1 := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left K hL) hvol
    have h2 : (8 : ℕ) ≤ 8 * (count (A p.k) p.s * (384 * p.k + 25)) := by
      have hpos : 1 ≤ count (A p.k) p.s * (384 * p.k + 25) :=
        Nat.mul_pos hc (by omega)
      calc (8 : ℕ) = 8 * 1 := (mul_one 8).symm
        _ ≤ 8 * (count (A p.k) p.s * (384 * p.k + 25)) :=
            Nat.mul_le_mul_left 8 hpos
    show K * (p.trace.length + 1) * p.volume + 8 ≤
      (K * (112 * (W p.k + 1) ^ 9 + 1) + 8) * (384 * p.k + 25) * count (A p.k) p.s
    calc K * (p.trace.length + 1) * p.volume + 8
        ≤ (K * (112 * (W p.k + 1) ^ 9 + 1)) *
            (count (A p.k) p.s * (384 * p.k + 25)) +
          8 * (count (A p.k) p.s * (384 * p.k + 25)) :=
          Nat.add_le_add h1 h2
      _ = (K * (112 * (W p.k + 1) ^ 9 + 1) + 8) * (384 * p.k + 25) *
            count (A p.k) p.s := by ring
  -- Cast to reals and use `count ≤ weight`, `stepM ≥ 0`.
  have hcast : ((K * (p.trace.length + 1) * p.volume + 8 : ℕ) : ℝ) ≤
      (stepBudgetNat K p.k : ℝ) * (count (A p.k) p.s : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans ?_
  unfold stepM
  exact mul_le_mul_of_nonneg_left (count_le_weight p.k p.s) (by positivity)

/-- Polynomial bound on the budget multiplier, in naturals:
`stepBudgetNat K k ≤ (384 * (113*K+8)) * (k+1) * (W k + 1)^9`. -/
theorem stepBudgetNat_le (K k : ℕ) :
    stepBudgetNat K k ≤ (384 * (113 * K + 8)) * (k + 1) * (W k + 1) ^ 9 := by
  have hpow1 : 1 ≤ (W k + 1) ^ 9 := Nat.one_le_pow 9 _ (by omega)
  have hL : 112 * (W k + 1) ^ 9 + 1 ≤ 113 * (W k + 1) ^ 9 := by omega
  have hhead : K * (112 * (W k + 1) ^ 9 + 1) + 8 ≤
      (113 * K + 8) * (W k + 1) ^ 9 := by
    calc K * (112 * (W k + 1) ^ 9 + 1) + 8
        ≤ K * (113 * (W k + 1) ^ 9) + 8 * (W k + 1) ^ 9 := by
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_left K hL
          · exact Nat.mul_le_mul_left 8 hpow1
      _ = (113 * K + 8) * (W k + 1) ^ 9 := by ring
  have htail : 384 * k + 25 ≤ 384 * (k + 1) := by omega
  unfold stepBudgetNat
  calc (K * (112 * (W k + 1) ^ 9 + 1) + 8) * (384 * k + 25)
      ≤ ((113 * K + 8) * (W k + 1) ^ 9) * (384 * (k + 1)) :=
        Nat.mul_le_mul hhead htail
    _ = (384 * (113 * K + 8)) * (k + 1) * (W k + 1) ^ 9 := by ring

/-- **Bound on `M(k)`:** `stepM K k ≤ C(K) * (k+1) * (W k+1)^9` in ℝ,
with `C(K) = 384 * (113*K+8)`. -/
theorem stepM_le (K k : ℕ) :
    stepM K k ≤ ((384 * (113 * K + 8)) * (k + 1) * (W k + 1) ^ 9 : ℕ) := by
  unfold stepM
  exact_mod_cast stepBudgetNat_le K k

/-- Nonnegativity of `stepM` (the hypothesis `hm` of `Node.close`). -/
theorem stepM_nonneg (K k : ℕ) : 0 ≤ stepM K k := by
  unfold stepM; positivity

/-- Frame multiplier covering `K * volume + 2`. -/
def frameD (K k : ℕ) : ℕ := K * (384 * k + 25) + 2

/-- **Frame budget.** For every node `n` and level proof `hl`,
`K * (parent volume) + 2 ≤ n.frame (frameD K)` and `2 ≤ n.frame`. -/
theorem frame_cover (K : ℕ) (n : Node) (hl : 0 < n.s.level) :
    K * (n.parent hl).volume + 2 ≤ n.frame (frameD K) ∧
      2 ≤ n.frame (frameD K) := by
  have hc : 1 ≤ count (A n.k) n.s := count_pos n.k n.s
  have hvol : (n.parent hl).volume ≤ count (A n.k) n.s * (384 * n.k + 25) :=
    volume_le (n.parent hl)
  have hcover : K * (n.parent hl).volume + 2 ≤ n.frame (frameD K) := by
    unfold Node.frame frameD
    calc K * (n.parent hl).volume + 2
        ≤ (K * (384 * n.k + 25)) * count (A n.k) n.s + 2 * count (A n.k) n.s := by
          apply Nat.add_le_add
          · calc K * (n.parent hl).volume
                ≤ K * (count (A n.k) n.s * (384 * n.k + 25)) :=
                  Nat.mul_le_mul_left K hvol
              _ = (K * (384 * n.k + 25)) * count (A n.k) n.s := by ring
          · omega
      _ = (K * (384 * n.k + 25) + 2) * count (A n.k) n.s := by ring
  exact ⟨hcover, le_trans (by omega : 2 ≤ K * (n.parent hl).volume + 2) hcover⟩

/-- **Packaged Step budget** for `Node.Step`: given `K`, the explicit
`stepM K` and `frameD K` satisfy the work inequality and the frame
reserve `2 ≤ frame` required in the `Step` definition, for every
node of positive level. (The remaining `Step` components — the
ordered job list and the execution clause — are supplied by the
batch/serial execution lemmas, not by this numerical file.) -/
theorem node_step_budget (K : ℕ) (n : Node) (hl : 0 < n.s.level) :
    ((K * ((n.parent hl).trace.length + 1) * (n.parent hl).volume + 8 : ℕ) : ℝ) ≤
        stepM K n.k * Parent.weight n.k n.s ∧
      K * (n.parent hl).volume + 2 ≤ n.frame (frameD K) ∧
      2 ≤ n.frame (frameD K) := by
  exact ⟨step_work_le K (n.parent hl),
    (frame_cover K n hl).1, (frame_cover K n hl).2⟩

#print axioms count_pos
#print axioms count_le_weight
#print axioms trace_length_le
#print axioms volume_le
#print axioms step_work_le
#print axioms stepBudgetNat_le
#print axioms stepM_le
#print axioms frame_cover
#print axioms node_step_budget

end
end AdaptiveWalshVisitStepBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
