/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSignedWire
import AdaptiveNativeStrokeFanPair
import AdaptiveNativeStrokeMaskBook

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint StrokeFanWireSlim40 StrokeFanPairSlim43 StrokeSignedWireSlim43
open PinWire EntryWire StrokeScript StrokePre
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512

abbrev EarlyInput := Tally × Tally × LabelCode × Geometry × Record

def fanArg (q : EarlyInput) : PairInput :=
  (q.1,q.2.2.2.2,pivotOrdinal q.2.2.2,axisBook q.2.2.2.1,q.2.2.2.1.1)

def signArg (q : EarlyInput) : SignedIn :=
  (q.1,q.2.2.2.1.1,q.2.1,q.2.2.1,q.2.2.2.2.1.2,pivotOrdinal q.2.2.2,axisBook q.2.2.2.1)

attribute [local fun_prop] pivotOrdinal_poly axisBook_poly

theorem fanArg_poly : Poly fanArg := by unfold fanArg; fun_prop
theorem signArg_poly : Poly signArg := by unfold signArg; fun_prop

def earlyWire (q : EarlyInput) := negFanWire (fanArg q) ++ signedWire (signArg q) ++ posFanWire (fanArg q)

theorem gatesAppend {X : Type} [Codec X] {f g : X → List GateCode} (a : Poly f) (b : Poly g) :
    Poly (fun z => f z ++ g z) := (a.pair b).compose Easy.append.poly

theorem earlyWire_poly : Poly earlyWire := by
  unfold earlyWire
  exact gatesAppend (gatesAppend (fanArg_poly.compose negFanWire_poly)
    (signArg_poly.compose signedWire_poly)) (fanArg_poly.compose posFanWire_poly)

variable {p k n m : ℕ} [NeZero n] {hp : 0 < p} {r : Key k hp}

def earlyArg (b : Pin r) (i : Pt r) (c : ZMod n) : EarlyInput :=
  (tally n,tally c.val,encLabel i.lab,geometry p k,record r b)

theorem fanArg_eq (b : Pin r) (i : Pt r) (c : ZMod n) :
    fanArg (earlyArg b i c) = inputOf (n := n) b := by
  simp only [fanArg,earlyArg,pivotOrdinal_eq,axisBook_eq,inputOf,entriesOf,WordDistanceSlim38.codedWord_eq_encWord]
  rfl

theorem earlyWire_eq (b : Pin r) (i : Pt r) (c : ZMod n) (hc : c * p = 1) :
    earlyWire (earlyArg b i c) = (early (m := m) b i c hc).code.map gateCode := by
  have signedEq : signedWire (signArg (earlyArg b i c)) = (signed (m := m) b i c hc).code.map gateCode := by
    simp only [signArg,earlyArg,pivotOrdinal_eq,axisBook_eq]
    exact signedWire_eq_map_code b i c hc
  rw [earlyWire,fanArg_eq,signedEq,negFanWire_tally (m := m) (NeZero.pos n),
    posFanWire_tally (m := m) (NeZero.pos n)]
  simp only [early,Script.retarget,Script.join,List.map_append]
  rfl

#print axioms earlyWire_poly
#print axioms earlyWire_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
