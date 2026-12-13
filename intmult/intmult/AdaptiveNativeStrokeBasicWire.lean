/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScanRaw
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeStrokePaidSlots

namespace AdaptiveTape.StrokeMinor.BasicWire
open OAI.Computability.IntegerMultiplication.Code AstraPivot
open StrokeFanWireSlim40 AdaptiveNativeStrokePaidSlots
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

abbrev Context := Tally × Tally
abbrev RawIssue := List (Tally × Tally) × List ScanRaw.Raw

def event (across : Bool) (z : Context × GateCode) :=
  [paidTally (across,z.1.1,z.1.2,z.2.2.1)]

theorem event_poly (b : Bool) : Poly (event b) := by
  have a : Poly (fun z : Context × GateCode => (b,z.1.1,z.1.2,z.2.2.1)) := by fun_prop
  have sing : Easy (fun x : Tally × Tally => [x]) :=
    (Easy.identity.pair (Easy.const [])).compose Easy.cons
  exact (a.compose paidTally_poly).compose sing.poly

def tickets (z : Context × GateCode) :=
  bif decide (z.2.1.length = 2) then event true z else
  bif decide (z.2.1.length = 3) then event false z else []

theorem tickets_poly : Poly tickets := by
  have a : Poly (fun z : Context × GateCode => z.2) := by fun_prop
  exact (a.compose (ScanRaw.lenEq_poly 2)).choose (event_poly true)
    ((a.compose (ScanRaw.lenEq_poly 3)).choose (event_poly false) (Easy.const []).poly)

def basic (z : Context × GateCode) : RawIssue := (tickets z,ScanRaw.gateRaw z.2)

theorem basic_poly : Poly basic := tickets_poly.pair (Easy.snd.poly.compose ScanRaw.gateRaw_poly)

variable {p k f m : ℕ}

def simple : Gate p k (2^f) m → Prop
  | .pull .. | .post .. => False
  | _ => True

def ordinal (width : ℕ) : Slot p k m → Tally × Tally
  | .inl a => (tally (axisIndex p k a).val,tally (width+m+(axisIndex p k a).val))
  | .inr j => (tally (width+j.val),tally (width+j.val))

theorem tickets_eq (width : ℕ) (g : Gate p k (2^f) m) :
    tickets ((tally width,tally m),gateCode g) = g.calls.map (ordinal width) := by
  cases g <;> simp [tickets,gateCode,event,Gate.calls,ordinal,paidTally_true,paidTally_false]

theorem basic_eq (width : ℕ) (g : Gate p k (2^f) m) (hg : simple g) :
    basic ((tally width,tally m),gateCode g) =
      (g.calls.map (ordinal width),ScanRaw.rawScans g) := by
  unfold basic
  rw [tickets_eq]
  apply congrArg (Prod.mk _)
  cases g <;> first | contradiction | rfl

theorem basic_list (width : ℕ) (gs : List (Gate p k (2^f) m)) (h : ∀ g ∈ gs, simple g) :
    polyPush basic ((tally width,tally m),gs.map gateCode) =
      gs.map (fun g => (g.calls.map (ordinal width),ScanRaw.rawScans g)) := by
  simp only [polyPush,List.map_map]
  exact List.map_congr_left fun g hg => basic_eq width g (h g hg)

#print axioms basic_poly
#print axioms basic_list
end
end AdaptiveTape.StrokeMinor.BasicWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
