/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDock
import AdaptiveWalshFlexReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Dock
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape AdaptiveWalshVisitSpace
open private cost from AdaptiveWalshAstraPredictEnrich
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 1024

variable (d : Dock)

def raw (v : Frame) := Tree.fork (send (mark v.p v.b)) (packed v.p (fromState d v))

/-- Produce the live rich marker from the header and expose only the bank
arguments for this opcode. The remaining banks stay parked. -/
theorem openTask : BoundedTask (fun v : Frame => v.p.volume) (fun v => v.p.volume)
    (raw d) (prepared d) := by
  obtain ⟨j,C,h⟩ := Routes.task
  obtain ⟨D,price⟩ := cost j C
  obtain ⟨M,width⟩ := Frame.widths
  let ix (v : Frame) : Lookup.Inside := ⟨v.p,v.good.width,v.good.high,v.b,v.legal⟩
  have first : BoundedTask (fun v : Frame => C*(v.p.k+1)^j)
      (fun v => C*(v.p.k+1)^j + (packed v.p (fromState d v)).count) (raw d) (request d) :=
    (h.on ix).left (fun v => packed v.p (fromState d v))
  have size (v : Frame) : (request d v).count ≤ M*v.p.volume := by
    cases d
    · exact (width v).1
    · exact (width v).2
    · exact (width v).2
  refine (first.compose (unpack d)).bound (D+M+1) (D+2*M+1) ?_ ?_
  · intro v
    have := size v
    have := price v.p v.good
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_succ,Nat.mul_succ]; omega
  · intro v
    have u := size v
    have q := price v.p v.good
    have z : (packed v.p (fromState d v)).count ≤ M*v.p.volume := by
      rw [request,Tree.count] at u; omega
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_succ]; omega

#print axioms openTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Dock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
