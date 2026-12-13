/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAdjustCode
import AdaptiveNativeStrokeGatherWire
import AdaptiveNativeStrokeRingFields
import AdaptiveNativeStrokeCross

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint AdjustCodeSlim41 StrokeFanWireSlim40 StrokeGatherWireSlim41
open RingFields38 FieldWire
noncomputable section
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev CoeffArg := (Tally × Tally) × AdjustEntry
abbrev BothArg := (Tally × Tally) × List AdjustEntry

def correction (neg : Bool) (q : CoeffArg) :=
  let t := coeffTally (q.1.1,(q.1.2,q.2.1),q.2.2)
  (q.2.1,bif neg then negFieldT (q.1.1,t) else t)

theorem correction_poly (neg : Bool) : Poly (correction neg) := by
  have h : Poly (fun q : CoeffArg => coeffTally (q.1.1,(q.1.2,q.2.1),q.2.2)) := by fun_prop
  have a : Poly (fun q : CoeffArg => q.1.1) := by fun_prop
  have b : Poly (fun q : CoeffArg => q.2.1) := by fun_prop
  exact b.pair ((Easy.const neg).poly.choose ((a.pair h).compose negFieldT_poly) h)

def sideWire (neg side : Bool) (q : BothArg) :=
  gatherWire ((side,q.1.2),polyPush (correction neg) q)

theorem sideWire_poly (neg side : Bool) : Poly (sideWire neg side) := by
  have a : Poly (fun q : BothArg => (side,q.1.2)) := by fun_prop
  exact (a.pair (Poly.push default default (correction_poly neg))).compose gatherWire_poly

variable {p k m n : ℕ} {hp : 0 < p} {r : Key k hp}

def corrEntry (b : Pin r) (a : Axis p k) : AdjustEntry :=
  (tally (axisIndex p k a).val, decide (Pt.live r a),
    decide (hammingDist (b.ref.lab a.1) a.2 = p),decide (hammingDist (b.alt.lab a.1) a.2 = p))

def corrArg (n : ℕ) (b : Pin r) : BothArg :=
  ((tally n,tally (axisIndex p k b.z).val),(StrokeScript.axes p k).map (corrEntry b))

theorem sideWire_eq [NeZero n] (neg side : Bool) (b : Pin r) :
    sideWire neg side (corrArg n b) =
      (StrokeGather.gather (n := n) (m := m) side b.z
        (bif neg then -b.adjust else b.adjust) (StrokeScript.axes p k)).map gateCode := by
  simp only [sideWire,corrArg,polyPush,List.map_map]
  apply gatherWire_eq_map_offAnchor (coeff := fun a =>
    (correction neg ((tally n,tally (axisIndex p k b.z).val),corrEntry b a)).2)
  intro a _ ha
  have h := coeffTally_eq_tally (n := n) b ha
  cases neg
  · exact h
  · change negFieldT (tally n,_) = tally ((-b.adjust) (spike a : Outer p k (ZMod n))).val
    rw [LinearMap.neg_apply]
    exact (congrArg (fun t => negFieldT (tally n,t)) h).trans (negFieldT_tally_val_ring _)

#print axioms sideWire_poly
#print axioms sideWire_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
