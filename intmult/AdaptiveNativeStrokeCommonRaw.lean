/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSingleRaw
import AdaptiveNativeStrokePrepareWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code
open AstraPivot NativeSite.AstraMint PinWire Align36 BasicWire StrokeSimpleClosure42
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

def commonRaw (q : CommonArgs × Pinned) :=
  polyPush basic (q.1.1,crossWire (q.1.2.1,q.1.2.2.1,q.2.2)) ++ singleRaw (q.1,q.2.2.2.1)

theorem commonRaw_poly : Poly commonRaw := by
  have c : Poly (fun q : CommonArgs × Pinned => q.1.1) := by fun_prop
  have a : Poly (fun q : CommonArgs × Pinned => (q.1.2.1,q.1.2.2.1,q.2.2)) := by fun_prop
  have b : Poly (fun q : CommonArgs × Pinned => (q.1,q.2.2.2.1)) := by fun_prop
  have h := (c.pair (a.compose crossWire_poly)).compose (Poly.push default default basic_poly)
  exact (h.pair (b.compose singleRaw_poly)).compose Easy.append.poly

variable {p k m f : ℕ} [Fact p.Prime] {s : Bool}

theorem commonRaw_eq (hp : 2 < p) (width : ℕ) (j : Fin m) (e : Endpt k (Fact.out : p.Prime).pos s) :
    commonRaw (((tally width,tally m),tally (2^f),geometry p k,tally j.val),pinned e) =
      (commonCode (f := f) j e).map fun g => (g.calls.map (ordinal width),ScanRaw.rawScans g) := by
  unfold commonRaw commonCode
  rw [List.map_append]
  apply congrArg₂ List.append
  · change polyPush basic ((tally width,tally m),
      crossWire (tally (2^f),geometry p k,points e.2.1,record e.2.1 (selPin e))) = _
    rw [crossWire_eq (m := m)]
    exact basic_list width _ (simple_cross (selPin e))
  · exact singleRaw_eq hp width j (selPin e).ref.side (selPin e).ref.lab

#print axioms commonRaw_poly
#print axioms commonRaw_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
