/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceTable
import AdaptiveNativePriceHeader
import AdaptiveNativePriceCount
import AdaptiveNativePricePencil
import AdaptiveNativePriceClog
import AdaptiveNativeMatchRead

namespace AdaptiveTape.NativePrice
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open NativeSite NativeLiveFrame NativeLarge NativePairLoop.Path InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 900000

/-- Arity and the ordered shift table are both computed on the same input;
the model does not get the arity or the shift family for free. -/
theorem description_table : ∃ e : ℕ, ∀ parameter cutoff : ℕ, e ≤ parameter →
    Ready cutoff parameter →
    BoundedTask (Entry.allowance parameter) (Entry.allowance parameter)
      (fun i : WidePacket cutoff => i.val.description)
      (fun i => send (NativeGood.table (interchangeArity parameter i.val.n))) := by
  obtain ⟨e,h⟩ := table_task_widePacket_ready
  refine ⟨e,fun parameter cutoff he H => ?_⟩
  obtain ⟨d,C,V,t,hV⟩ := header_task cutoff parameter H
  have ht := t.compose (h parameter cutoff he H)
  refine ht.bound (C*V+2) (C*V+2) ?_ ?_
  all_goals
    intro i
    have h₁ := (hV i).1
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at h₁ ⊢
    omega

/-- The entire stage/query sweep is linear in the spectator count with
one fixed arity-only multiplier. This estimate counts each actual path list. -/
theorem sweep_price (a : Slice) (d : ℕ) (hp : a.p ≤ 2 + a.m)
    (hk : a.k ≤ (largeR a.m)^2) (x : ℕ → ℕ → Buffer)
    (hx : ∀ s q, Full a.limits (x s q)) :
    (∑ s ∈ Finset.range a.tree.stageLen, ∑ q ∈ Finset.range (a.m+1),
      (a.family s q (x s q) (hx s q)).clock d) ≤
      (a.limits.n+1) * largeR a.m ^ (212 + 24*d) := by
  have h := limits_bkw_add_two_le_pow24 a hp hk
  refine (stage_query_sum_le a _ _ (fun s q => family_clock_le_largeR a s q _ (hx s q) d h)).trans ?_
  rw [Nat.mul_left_comm,← pow_add,show 12+(200+24*d) = 212+24*d by omega]

#print axioms description_table
#print axioms sweep_price
end
end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
