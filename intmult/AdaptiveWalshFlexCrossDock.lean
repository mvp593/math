/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossRun
import AdaptiveWalshFlexSeed
import AdaptiveWalshFlexTerminal
import AdaptiveWalshFlexChargePacket

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Free
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex Film MultiplierWorkDraft Tape
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 1024
variable {N d : ℕ} {D : Budget}

theorem middleFrame : (context (sendTo (N:=N))).Has (fun u => Tests.fixedFrame u.f) :=
  (Charge.pins sendTo).ez (show Easy (fun z : Pin => z.2.2.2.2.2) by fun_prop)

theorem middleWeight : (context (sendTo (N:=N))).Has
    (fun u => walshRectangleAtCoefficientWord u.p.k (.inr u.f)) := by
  have eq : (fun u : Free N => walshRectangleAtCoefficientWord u.p.k (.inr u.f)) =
      (fun u => (packet sendTo u).1.2.2.1) := funext fun u => (Lookup.freeWord u.n u.f).symm
  have proj := (packet_has (sendTo (N:=N))).ez (Easy.fst.compose (Easy.snd.compose (Easy.snd.compose Easy.fst)))
  rw [eq]
  exact proj

def schedule := Cross.schedule (P:=fun u : Free 0 => u.p) (f:=fun u => u.f) (environment sendTo) middleFrame

abbrev Bridges := (k : ℕ) → Rect k → Cross k → Signed (A k)

theorem middle (machine : InterchangeProgram) (hd : 4 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (c : Bridges) (gen : Generated schedule.item (k:=fun z => z.1.p.k) (fun z _ => c z.1.p.k z.1.f z.2)) :
    ∃ n : ℕ, ∀ N ≥ n, Dock.middle.task (sendTo (N:=N))
      (fun u => Cross.mix (u:=u.p) u.f (c u.p.k u.f) u.y) D.scan D.scratch := by
  obtain ⟨n,run⟩ := Cross.run (X:=Free 0) (r:=context sendTo) (P:=fun u => u.p) (f:=fun u => u.f)
    machine hd cost (environment sendTo) middleFrame middleWeight (fun u => c u.p.k u.f) gen
  refine ⟨n,fun N h => ?_⟩
  exact (seed (sendTo (N:=N)) D (fun u => u.y)).pipe
    (run (lower (N:=N)) (fun u => h.trans u.big) (fun u => u.y))

#print axioms middle
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Free
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
