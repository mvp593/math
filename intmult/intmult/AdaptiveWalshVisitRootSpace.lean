/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie

/-! # Root space for the funded tie

Exact inspection of the actual definitions shows that both components of
`Node.fundedD K k = max (baseFactor k) (frameD K k)` are *linear* in `k`
with constant (in `k`) coefficients:

* `baseFactor k = terminal.factor * (2*(96*k+7)+2) + 8`
  (`AdaptiveWalshVisitBaseBudget`), i.e. `terminal.factor * (192*k+16) + 8`;
* `frameD K k = K * (384*k+25) + 2` (`AdaptiveWalshVisitStepBudget`).

There is no polynomial factor `k^d` with `d > 1` and no dependence on
`W k` in either component.  Hence, with `F = terminal.factor`,

  `fundedD K k ≤ (208*F+8) + (409*K+2) =: C(K)` times `(k+1)`,

for *every* `k` (no eventual threshold is needed; the eventual statement
below is a corollary with threshold `0`).  Since
`Node.frame D n = D n.k * count (A n.k) n.s`, this gives, for every node
`n` with `n.k = k`,

  `2 * n.frame (fundedD K) ≤ L(K) * (k+1) * count (A k) n.s`

with the explicit `L(K) = 2 * C(K)`.  This is exactly the peak-space term
`2 * n.frame (fundedD K)` appearing in `Node.funded_close`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

namespace Node

/-- `baseFactor` is linear in `k`: `baseFactor k ≤ (208*F+8)*(k+1)` where
`F = terminal.factor` is the constant from `TerminalProgram`. -/
theorem baseFactor_le_linear (k : ℕ) :
    baseFactor k ≤ (208 * terminal.factor + 8) * (k + 1) := by
  unfold baseFactor
  calc terminal.factor * (2 * (96 * k + 7) + 2) + 8
      ≤ terminal.factor * (208 * (k + 1)) + 8 * (k + 1) := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left _ (by omega)
        · omega
    _ = (208 * terminal.factor + 8) * (k + 1) := by ring

/-- `frameD K` is linear in `k`: `frameD K k ≤ (409*K+2)*(k+1)`. -/
theorem frameD_le_linear (K k : ℕ) :
    AdaptiveWalshVisitStepBudget.frameD K k ≤ (409 * K + 2) * (k + 1) := by
  unfold AdaptiveWalshVisitStepBudget.frameD
  calc K * (384 * k + 25) + 2
      ≤ K * (409 * (k + 1)) + 2 * (k + 1) := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left _ (by omega)
        · omega
    _ = (409 * K + 2) * (k + 1) := by ring

/-- The funded frame multiplier is linear in `k`, with the explicit
constant `C(K) = (208*terminal.factor+8) + (409*K+2)` depending only on
`K` (and the fixed `terminal.factor`).  Holds for all `k`, no threshold. -/
theorem fundedD_le_linear (K k : ℕ) :
    fundedD K k ≤ ((208 * terminal.factor + 8) + (409 * K + 2)) * (k + 1) := by
  unfold fundedD
  refine (max_le (baseFactor_le_linear k |>.trans ?_) (frameD_le_linear K k |>.trans ?_))
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

/-- **Root space, all `k`.**  For every `K`, every `k`, and every node
`n` with `n.k = k`,
`2 * n.frame (fundedD K) ≤ L(K) * (k+1) * count (A k) n.s`
with `L(K) = 2 * ((208*terminal.factor+8) + (409*K+2))`. -/
theorem root_space_all (K k : ℕ) (n : Node) (hn : n.k = k) :
    2 * n.frame (fundedD K) ≤
      (2 * ((208 * terminal.factor + 8) + (409 * K + 2))) * (k + 1) *
        count (A k) n.s := by
  have hfunded : fundedD K k ≤
      ((208 * terminal.factor + 8) + (409 * K + 2)) * (k + 1) :=
    fundedD_le_linear K k
  unfold frame
  rw [hn]
  calc 2 * (fundedD K k * count (A k) n.s)
      ≤ 2 * (((208 * terminal.factor + 8) + (409 * K + 2)) * (k + 1) *
          count (A k) n.s) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hfunded)
    _ = (2 * ((208 * terminal.factor + 8) + (409 * K + 2))) * (k + 1) *
          count (A k) n.s := by ring

/-- **Root space, eventual form.**  There exist `L` (depending on `K`
only, through the fixed `terminal.factor`) and a threshold `K0` — here
`K0 = 0`, since the bound holds for all `k` — such that for all
`k ≥ K0` and all nodes `n` with `n.k = k`,
`2 * n.frame (fundedD K) ≤ L * (k+1) * count (A k) n.s`. -/
theorem root_space_eventually (K : ℕ) :
    ∃ L K0 : ℕ, ∀ k ≥ K0, ∀ n : Node, n.k = k →
      2 * n.frame (fundedD K) ≤ L * (k + 1) * count (A k) n.s :=
  ⟨2 * ((208 * terminal.factor + 8) + (409 * K + 2)), 0,
    fun k _ n hn => root_space_all K k n hn⟩

#print axioms baseFactor_le_linear
#print axioms frameD_le_linear
#print axioms fundedD_le_linear
#print axioms root_space_all
#print axioms root_space_eventually

end Node
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
