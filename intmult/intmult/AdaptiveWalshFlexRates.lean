/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSpace
import AdaptiveWalshFlexRate

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh Space GatherProgram
open WalshGeneratedPhysical MultiplierWorkDraft DigitPacking Filter
noncomputable section
set_option maxHeartbeats 420000

def price (d : Budget) (v : ℕ) (t : Fin (addressBits v + 1)) (j : ℕ) :=
  d.time (addressBits v) * guardedClock d.K (addressBits v) t.val j

def peak (d : Budget) (v : ℕ) (t : Fin (addressBits v + 1)) :=
  d.room (addressBits v) * guardedArena (addressBits v) t.val

theorem rates {d : Budget} (fast : d.Fast) (small : d.Small) (p : InterchangeProgram) :
    ∃ q : InterchangeProgram,
      (∀ᶠ v : ℕ in atTop, ∀ t j, d.price v t j ≤ walshGroupedTick q 1 1 1 1 1 v) ∧
      (∀ᶠ v : ℕ in atTop, ∀ t, d.peak v t ≤ 1000 * walshGroupedRoom q 1 1 1 1 1 v) := by
  obtain ⟨r,ht⟩ := speed fast p
  obtain ⟨q,e,hs⟩ := expand small r
  have pos (k : ℕ) : 1 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 1 :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (walshBatchWidth_pos k))
  refine ⟨q,?_,?_⟩
  · filter_upwards [addressBits_tendsto_atTop.eventually ht] with v h t j
    rw [← e] at h
    refine (h t.val j).trans ?_
    unfold walshGroupedTick
    dsimp only
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (pos _))
  · filter_upwards [span_le] with v h t
    unfold peak
    refine (Nat.mul_le_mul_left _ (h t)).trans ?_
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    have a : q.space (addressBits v) ≤ permutationArena q v :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    refine ((hs _).trans a).trans ?_
    unfold walshGroupedRoom
    dsimp only
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (pos _))

#print axioms rates
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
