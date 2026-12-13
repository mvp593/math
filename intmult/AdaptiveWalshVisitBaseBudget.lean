/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTie
import AdaptiveWalshVisitFunding

namespace AdaptiveTape.SharedExecution.VisitSplice.Node
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical LevelRecursion
noncomputable section

def baseFactor (k : ℕ) := terminal.factor * (2*(96*k+7)+2) + 8

theorem base_budget_eventually : ∀ᶠ k : ℕ in Filter.atTop, ∀ n : Node, n.k = k →
    n.s.level = 0 → n.s.w = componentBits k →
    2^(k/2) ≤ count (A k) n.s → count (A k) n.s ≤ 2^(2*k) →
    n.baseCost + 8 ≤ baseFactor k * count (A k) n.s := by
  filter_upwards [eventually_poly_compactBound_le_pow_half 1 terminal.degree]
    with k bound n hk hz hw lo hi
  have hn : 1 ≤ count (A k) n.s := (Nat.pow_pos (by decide : 0 < 2)).trans_le lo
  have hs : Header.scale (A k) n.s ≤ compactBound k := by
    have hc := Header.scale_le_of_count (A_ge_two k) n.s hi
    unfold compactBound
    unfold componentBits at hw
    omega
  have hp := (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) terminal.degree).trans
    (show (compactBound k+1)^terminal.degree ≤ count (A k) n.s by rw [one_mul] at bound; exact bound.trans lo)
  unfold baseCost allowance grow baseFactor
  rw [hk,hz,pow_zero,hw]
  unfold componentBits
  have hm := Nat.mul_le_mul_right (96*k+7) (show count (A k) n.s+1 ≤ 2*count (A k) n.s by omega)
  rw [Nat.add_mul _ 8 (count (A k) n.s), Nat.mul_assoc terminal.factor]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (by omega)
  rw [show 2 * 1 + (96*k+4) + 1 = 96*k+7 by omega, Nat.add_mul _ 2 (count (A k) n.s)]
  rw [Nat.mul_right_comm 2 (count (A k) n.s)] at hm
  omega

theorem base_enough {n : Node} {M : ℕ → ℝ} {D : ℕ → ℕ} (hz : n.s.level = 0)
    (h : n.baseCost + 8 ≤ baseFactor n.k * count (A n.k) n.s)
    (hm : (baseFactor n.k : ℝ) ≤ M n.k) (hd : baseFactor n.k ≤ D n.k) :
    n.baseCost + 8 ≤ n.ticks M ∧ n.baseCost + 2 ≤ 2*n.frame D := by
  refine ⟨h.trans (Nat.le_floor ?_),?_⟩
  · unfold Parent.credit Parent.weight grow
    simp only [hz,Nat.cast_zero,zero_add,mul_one,pow_zero,Nat.cast_mul,Nat.cast_ofNat]
    have hs : (1:ℝ) ≤ Real.sqrt 2 := by norm_num
    exact mul_le_mul hm (le_mul_of_one_le_right (by positivity) hs) (by positivity)
      (le_trans (by positivity) hm)
  · have ha := h.trans (Nat.mul_le_mul_right _ hd)
    unfold frame; omega

#print axioms base_budget_eventually
#print axioms base_enough
end
end AdaptiveTape.SharedExecution.VisitSplice.Node
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
