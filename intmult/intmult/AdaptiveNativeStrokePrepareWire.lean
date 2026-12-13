/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEarlyWire
import AdaptiveNativeStrokeCrossWire
import AdaptiveNativeStrokeOddInverse
import AdaptiveNativeStrokeSimpleClosure
import AdaptiveNativeStrokeBind

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint PinWire StrokeFanWireSlim40 FieldInv28 OddInv38
open StrokeSimpleClosure42 Align36 BasicWire
noncomputable section
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 512

abbrev PrepArg := (Tally × Geometry) × Pinned

def prepEarly (q : PrepArg) : EarlyInput :=
  (q.1.1,invTally (q.1.1,q.1.2.1),q.2.1.2,q.1.2,q.2.2.2)

def prepCross (q : PrepArg) : CrossArg := (q.1.1,q.1.2,q.2.2)

def prepareWire (q : PrepArg) := earlyWire (prepEarly q) ++ crossWire (prepCross q)

theorem prepareWire_poly : Poly prepareWire := by
  have a : Poly prepEarly := by
    have b : Poly (fun q : PrepArg => (q.1.1,q.1.2.1)) := by fun_prop
    have t : Poly (fun q : PrepArg => (q.2.1.2,q.1.2,q.2.2.2)) := by fun_prop
    exact (show Poly (fun q : PrepArg => q.1.1) by fun_prop).pair
      ((b.compose invTally_odd_poly).pair t)
  have z : Poly prepCross := by unfold prepCross; fun_prop
  exact gatesAppend (a.compose earlyWire_poly) (z.compose crossWire_poly)

def prepareRaw (q : BasicWire.Context × PrepArg) := polyPush basic (q.1,prepareWire q.2)

theorem prepareRaw_poly : Poly prepareRaw :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose prepareWire_poly)).compose (Poly.push default default basic_poly)

variable {p k m f : ℕ} [Fact p.Prime] {s : Bool}

theorem prepareWire_eq (hp : 2 < p) (e : Endpt k (Fact.out : p.Prime).pos s) :
    prepareWire ((tally (2^f),geometry p k),pinned e) =
      (StrokeScript.prepare (m := m) (selPin e) (point e) (cval (p := p) (f := f)) (prime_unit hp f)).code.map gateCode := by
  have he : prepEarly ((tally (2^f),geometry p k),pinned e) = earlyArg (selPin e) (point e) (cval (p := p) (f := f)) := by
    simp only [prepEarly,geometry,invTally_oddPrime_pow_two f p Fact.out hp]
    rfl
  rw [prepareWire,he]
  unfold cval
  rw [earlyWire_eq (m := m) (selPin e) (point e) _ (prime_unit hp f)]
  change _ ++ crossWire (tally (2^f),geometry p k,points e.2.1,record e.2.1 (selPin e)) = _
  rw [crossWire_eq (m := m)]
  simp only [StrokeScript.prepare,StrokeScript.Script.retarget,StrokeScript.Script.join,List.map_append]

theorem prepareRaw_eq (hp : 2 < p) (width : ℕ) (e : Endpt k (Fact.out : p.Prime).pos s) :
    prepareRaw ((tally width,tally m),(tally (2^f),geometry p k),pinned e) =
      (StrokeScript.prepare (m := m) (selPin e) (point e) (cval (p := p) (f := f)) (prime_unit hp f)).code.map
        (fun g => (g.calls.map (ordinal width),ScanRaw.rawScans g)) := by
  simp only [prepareRaw,prepareWire_eq (m := m) hp]
  exact basic_list width _ (simple_prepare _ _ _ _)

#print axioms prepareWire_poly
#print axioms prepareRaw_poly
#print axioms prepareRaw_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
