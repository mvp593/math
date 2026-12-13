/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSum
import AdaptiveNativeMatchTree
import AdaptiveNativePriceLive

namespace AdaptiveTape.NativeMatch
open NativeCycle NativePairLoop.Path NativeLarge NativeSite NativePrice
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 1200000

theorem sum_law (p : ℕ) [Fact p.Prime] (l : Limits) : SumLaw p l := by
  intro a w m x id b u v hf P S hn
  exact matches_sum a w m x id b u v hf hn

/-- No local action or phase hypotheses remain. This holds even for bad
shifts: the multiplier is the actual signed-binomial predictor value. -/
theorem compiled_cycle (a : Slice) (w : ℕ) (sign : Fin a.m → ZMod 2)
    (h2 : (2 : ZMod a.p) ≠ 0) : Cycles (physical a w sign)
      (binaryPredictorValue ((a.start : ZMod 2) - ∑ j, a.β j)
        (shiftedCount sign a.β) a.start (largeG a.m) : ZMod a.p) :=
  physical_cycle a (sum_law _ _) w sign h2

/-- A single interpreter and a bound on the sum of the per-call budgets,
for the same programs used by `action_slice_readFlat_eq_sum_readFlat`.
The price here starts at the control wire; generation is a separate task. -/
theorem compiled_sweep : ∃ d : ℕ, 2 ≤ d ∧
    BoundedTask (fun i : ReadInput => i.family.clock d) (fun i => i.family.clock d)
      (fun i => send i.family.toProgram.wire) (fun i => send i.family.toProgram.out) ∧
    ∀ (a : Slice), a.p ≤ 2 + a.m → a.k ≤ (largeR a.m)^2 →
    ∀ (x : ℕ → ℕ → Buffer) (hx : ∀ s q, Full a.limits (x s q)),
      (∑ s ∈ Finset.range a.tree.stageLen, ∑ q ∈ Finset.range (a.m+1),
        (a.family s q (x s q) (hx s q)).clock d) ≤
        (a.limits.n+1) * largeR a.m ^ (212 + 24*d) := by
  obtain ⟨d,hd,h⟩ := read_uniform_task
  exact ⟨d,hd,h,fun a => sweep_price a d⟩

#print axioms compiled_cycle
#print axioms compiled_sweep
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
