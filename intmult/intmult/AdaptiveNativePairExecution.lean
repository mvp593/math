/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatAction
import AdaptiveNativePairRoute
import AdaptiveNativePairInduction

/-! A single lexical scratch lifetime for the full digit action. The
step command includes the alignment sweep, scalar multiply and add. -/
namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
noncomputable section

theorem execute : ∃ d : ℕ, 2 ≤ d ∧ ∃ A : ℕ, BoundedTask
    (fun q : LoopIn => A * (q.val.2.1.length+1)^2 * meter d q.val.1)
    (fun q => A * (q.val.2.1.length+1)^2 * meter d q.val.1)
    (fun q => send q.val.2) (fun q => send (runStages stepFun q.val.2.1 q.val.2.2).2) := by
  obtain ⟨d,hd,stepTask⟩ := step_bounded_run
  exact ⟨d,hd,loopScope_bounded hd stepTask (fun _ _ => state_size_le hd)
    (fun _ _ => factor_size_le hd) step_preserves⟩

theorem executeFits : ∃ (d A : ℕ) (cmd : Cmd), 2 ≤ d ∧
    ∀ (q : LoopIn) (env : Env) (r : Deck) (base : ℕ),
      (∀ j, (letters r j).length ≤ base) →
      BoundedFits env cmd (pile 0 (send q.val.2) r)
        (pile 0 (send (runStages stepFun q.val.2.1 q.val.2.2).2) r)
        (A * (q.val.2.1.length+1)^2 * meter d q.val.1)
        (base + A * (q.val.2.1.length+1)^2 * meter d q.val.1)
        (A * (q.val.2.1.length+1)^2 * meter d q.val.1) := by
  obtain ⟨d,hd,stepTask⟩ := step_bounded_run
  obtain ⟨A,c,h⟩ := loopScope_boundedFits hd stepTask (fun _ _ => state_size_le hd)
    (fun _ _ => factor_size_le hd) step_preserves
  exact ⟨d,A,c,hd,h⟩

#print axioms execute
#print axioms executeFits
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
