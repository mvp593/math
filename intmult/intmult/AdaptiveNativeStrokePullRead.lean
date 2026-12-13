/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePullWire
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokeGetWire

namespace AdaptiveTape.StrokeMinor.Align36
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot EntryWire PinWire GetWire28 WordDistanceSlim38 AltWireSlim31
noncomputable section
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 512

abbrev ReadRequest := ((Tally × Tally) × Point × Record) × Tally × List Tally

def readPull (q : ReadRequest) :=
  pullWire (q.1.1,q.1.2.1.1,q.2.2,rowAt (q.1.2.1.2,q.2.1),rowAt (q.1.2.2.1.2,q.2.1))

theorem readPull_poly : Poly readPull := by
  have n : Poly (fun q : ReadRequest => q.1.1) := by fun_prop
  have b : Poly (fun q : ReadRequest => q.1.2.1.1) := by fun_prop
  have a : Poly (fun q : ReadRequest => q.2.2) := by fun_prop
  have w : Poly (fun q : ReadRequest => (q.1.2.1.2,q.2.1)) := by fun_prop
  have r : Poly (fun q : ReadRequest => (q.1.2.2.1.2,q.2.1)) := by fun_prop
  exact (n.pair (b.pair (a.pair ((w.compose rowAt_poly).pair (r.compose rowAt_poly))))).compose pullWire_poly

theorem readWord {p k : ℕ} (x : Lbl p k) (i : Fin (2*p-1)) :
    rowAt (encLabel x,tally i.val) = codedWord (x i) := by
  have h : i.val < (encLabel x).length := by simpa [encLabel] using i.isLt
  rw [rowAt_tally_of_lt h]
  simp only [encLabel,List.getElem_ofFn,Fin.eta]
  rfl

theorem readPull_eq {p k : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    readPull (((tally (2^f),tally p),codePt encLabel (point e),record e.2.1 (selPin e)),
      tally a.1.val,codedWord a.2) =
      (tally (pullL (f := f) e a).val,tally (pullR (f := f) e a).val) := by
  dsimp only [readPull,codePt,record]
  rw [readWord,readWord]
  exact pullWire_eq hp f e a

#print axioms readPull_poly
#print axioms readPull_eq
end
end AdaptiveTape.StrokeMinor.Align36
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
