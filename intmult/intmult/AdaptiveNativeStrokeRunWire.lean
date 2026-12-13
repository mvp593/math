/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBorderWire
import AdaptiveNativeStrokeLocateWire
import AdaptiveNativeStrokeLoopWire
import AdaptiveNativeStrokeStepWire
import AdaptiveNativeStrokeIndexed

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open SizeMass LocateWireSlim30
noncomputable section
set_option maxHeartbeats 650000

def findPivot (q : Header × Enc) := locateTally test (q,q.1.2.1)
def advance := StepWireSlim30.stepWire findPivot border
def compute := LoopWire30.loopWire advance

theorem advance_poly : Poly advance := by
  apply StepWireSlim30.stepWire_poly _ border_poly
  exact Poly.compose (f := fun q : Header × Enc => (q,q.1.2.1)) (by fun_prop)
    (locateTally_poly test test_poly default)

theorem compute_poly : Poly compute := LoopWire30.loopWire_poly advance_poly

variable {N p n : ℕ} [Fact p.Prime] (A : Matrix (Fin N) (Fin N) (ZMod p))

theorem advance_eq (c : MinorROM.Code (Fin N) (ZMod p) n) :
    advance (header A,encode c) = encode (step A (List.finRange N) ⟨n,c⟩).2 := by
  apply StepWireSlim30.stepWire_encode_step A c (header A)
  · exact locateTally_eq A c test (header A,encode c) (test_eq A c)
  · exact border_eq A c

theorem compute_eq : compute (header A) = encode (run A).2 := by
  refine (LoopWire30.loopWire_poly_and_encode_loop advance_poly A ?_).2
  intro t _
  have h : loop A (List.finRange N) (t+1) = step A (List.finRange N) (loop A (List.finRange N) t) :=
    Function.iterate_succ_apply' _ _ _
  rw [h]
  exact advance_eq A _

#print axioms advance_eq
#print axioms compute_poly
#print axioms compute_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
