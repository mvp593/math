/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTie
import AdaptiveWalshVisitLinkArena

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint PhysicalWalsh Space GatherProgram
open WalshGeneratedPhysical MultiplierWorkDraft DigitPacking Filter
noncomputable section
set_option maxHeartbeats 420000

def Small (d : Budget) := ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℕ in atTop,
  (d.room k : ℝ) ≤ c * (2+(k:ℝ)) ^ (1/12 : ℝ)

theorem expand {d : Budget} (h : d.Small) (p : InterchangeProgram) :
    ∃ q : InterchangeProgram, q.time = p.time ∧ ∀ k, d.room k * nativeVolume k ≤ q.space k := by
  obtain ⟨c,hc,t⟩ := h
  let S k := p.space k + d.room k * nativeVolume k
  have bound : ∀ᶠ k : ℕ in atTop, (S k : ℝ) ≤
      (p.spaceConstant + c) * (nativeVolume k : ℝ) * (2+(k:ℝ)) ^ (1/12 : ℝ) := by
    filter_upwards [p.spaceBound,t] with k hu ht
    unfold S
    rw [Nat.cast_add,Nat.cast_mul,add_mul,add_mul]
    refine add_le_add hu ?_
    rw [mul_right_comm c]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  refine ⟨{p with
    space := S
    spaceConstant := p.spaceConstant + c
    spaceConstant_nonneg := add_nonneg p.spaceConstant_nonneg hc
    spaceBound := bound
    run := p.run.mono (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _)},rfl,?_⟩
  exact fun k => Nat.le_add_left _ _

theorem span_le : ∀ᶠ v : ℕ in atTop, ∀ t : Fin (addressBits v + 1),
    guardedArena (addressBits v) t.val ≤ 1000 * nativeVolume (addressBits v) := by
  filter_upwards [addressBits_tendsto_atTop.eventually extra_le_eventually] with v h t
  let k := addressBits v
  by_cases hs : t.val ≤ k/2
  · rw [guardedArena_of_le hs]
    have e : span k t.val = 2^k + PaddingHeader.extra (A k) (W k) k t.val := by
      unfold span Pieces.extent
      rw [← A_eq_walshArity]
      exact (Padding.total (A k) (VisitDescent.walshW_pos k) (hs.trans (Nat.div_le_self _ _))).symm
    have u : span k t.val ≤ 2 * 2^k := by
      rw [e,two_mul]; exact Nat.add_le_add_left (h t.val hs) _
    have m := Nat.mul_le_mul_right (4*(componentBits k+1)+4) u
    change span k t.val * _ + 1 ≤ 1000 * nativeVolume k
    unfold nativeVolume
    have := Nat.two_pow_pos k
    ring_nf at m ⊢
    omega
  · rw [guardedArena_of_not_le hs]; exact Nat.zero_le _

#print axioms expand
#print axioms span_le
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
