/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCorrBook
import AdaptiveNativeStrokeEarlyWire
import AdaptiveNativeStrokeSideTest

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint PinWire StrokeFanWireSlim40 StrokeSideTestSlim43 StrokeScript
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

abbrev CrossArg := Tally × MaskInput

def twinWire (neg : Bool) (q : CrossArg) :=
  sideWire neg false (corrBook q) ++ sideWire neg true (corrBook q)

theorem twinWire_poly (neg : Bool) : Poly (twinWire neg) :=
  gatesAppend (corrBook_poly.compose (sideWire_poly neg false))
    (corrBook_poly.compose (sideWire_poly neg true))

def crossWire (q : CrossArg) :=
  bif sideEqTest q.2.2.2 then maskBook false q.2
  else twinWire false q ++ maskBook true q.2 ++ twinWire true q

theorem crossWire_poly : Poly crossWire := by
  have z : Poly (fun q : CrossArg => q.2.2.2) := by fun_prop
  have mid : Poly (fun q : CrossArg => maskBook true q.2) := Easy.snd.poly.compose (maskBook_poly true)
  exact (z.compose sideEqTest_poly).choose (Easy.snd.poly.compose (maskBook_poly false))
    (gatesAppend (gatesAppend (twinWire_poly false) mid) (twinWire_poly true))

variable {p k n m : ℕ} [NeZero n] {hp : 0 < p} {r : Key k hp}

theorem crossWire_eq (b : Pin r) :
    crossWire (tally n,geometry p k,points r,record r b) =
      (StrokeScript.cross (n := n) (m := m) b).code.map gateCode := by
  simp only [crossWire,sideEqTest_record]
  unfold StrokeScript.cross
  split
  · rename_i h
    simp only [h,decide_true, Bool.cond_true]
    exact maskBook_all m n b
  · rename_i h
    simp only [h,decide_false,Bool.cond_false,twinWire,corrBook_eq,sideWire_eq (m := m),
      maskBook_skip m n,Script.retarget,Script.join,both,List.map_append]
    rfl

#print axioms crossWire_poly
#print axioms crossWire_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
