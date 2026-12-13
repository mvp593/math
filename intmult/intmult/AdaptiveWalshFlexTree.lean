/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCompile

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical AstraPredict Route BankAgenda
noncomputable section
set_option maxHeartbeats 360000

theorem compiled {d : Budget} (ht : d.Fast) (hs : d.Small) (t : TreeRun)
    (run : ∀ {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank),
      d.Pipe P (fun i => request (P i) (x i))
        (fun i => request (P i) (t.rule (P i) (t.rule.children (P i)) (x i)))
        (fun i => t.calls (P i) (x i)))
    (cap : ℕ → ℕ → ℝ) : Compiled t cap := by
  apply compile ht hs
  let I := Index t cap
  have e : (fun i : I => request (parent i) i.val.y) =
      (fun i : I => request (parent i) (t.rule (parent i) (t.rule.children (parent i)) i.val.x)) := by
    funext i
    exact congrArg (request (parent i)) (t.rule.branch i.property.1.1.1 i.property.2)
  rw [e]
  exact run (fun i : I => parent i) (fun i => i.val.x)

#print axioms compiled
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
