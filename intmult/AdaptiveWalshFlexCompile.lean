/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCut
import AdaptiveWalshFlexPipe
import AdaptiveWalshAstraPredictStep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AstraPredict Route BankAgenda
noncomputable section
set_option maxHeartbeats 440000

abbrev Index (t : TreeRun) (cap : ℕ → ℕ → ℝ) := Route.Active (t.Active cap)

theorem compile {t : TreeRun} {cap : ℕ → ℕ → ℝ} {d : Budget}
    (ht : d.Fast) (hs : d.Small)
    (pipe : d.Pipe parent (fun i : Index t cap => request (parent i) i.val.x)
      (fun i => request (parent i) i.val.y) (fun i => t.trace i.val i.property.2)) :
    Compiled t cap := by
  obtain ⟨cmd,K,run⟩ := pipe
  obtain ⟨N,ready⟩ := eventually_atTop.mp run
  refine ⟨d.fit K,ht,hs,N,cmd,?_⟩
  intro n hn hl
  let i : Index t cap := ⟨n,hn.1,hl⟩
  have order : (n.parent hl).Ordered (t.trace n hl) := t.order _ _
  have len : (t.trace n hl).length = (n.parent hl).trace.length := by
    simpa only [List.length_map] using congrArg List.length order
  have cover := d.space K n hl
  refine ⟨t.trace n hl,_,order,?_,d.work K (n.parent hl),by omega,?_⟩
  · intro j hj
    exact ⟨hn.1.children hl j hj,(TreeRun.descent hj).1.symm ▸ hn.2⟩
  · intro body env permits r b hr
    have z := ready n.k hn.2 i (hn.1.good hl) body env
      (fun q => (Port.node q).ticks (d.fit K).M) (n.frame (d.fit K).D) permits r b hr
    dsimp only [i] at z
    rw [len] at z
    have h : n.frame (d.fit K).D + K*d.store (n.parent hl) ≤ 2*n.frame (d.fit K).D-2 := by omega
    exact z.mono le_rfl (Nat.add_le_add_left h b) h

#print axioms compile
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
