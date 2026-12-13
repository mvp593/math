/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePullRead
import AdaptiveNativeStrokeRingFields

namespace AdaptiveTape.StrokeMinor.Align36
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot EntryWire PinWire GetWire28 WordDistanceSlim38 AltWireSlim31 RingFields38 FieldWire
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev PostItem := (Tally × Tally) × Point × Tally × List Tally

def postTerm (q : PostItem) : Tally :=
  let w := rowAt (q.2.1.2,q.2.2.1)
  let h := (wordFlags (q.1.2,q.2.2.2,w)).1
  mulFieldT (q.1.1,signGateT (q.1.1,q.2.1.1),indGateT (q.1.1,h))

theorem postTerm_poly : Poly postTerm := by
  have n : Poly (fun q : PostItem => q.1.1) := by fun_prop
  have p : Poly (fun q : PostItem => q.1.2) := by fun_prop
  have b : Poly (fun q : PostItem => (q.1.1,q.2.1.1)) := by fun_prop
  have a : Poly (fun q : PostItem => q.2.2.2) := by fun_prop
  have w : Poly (fun q : PostItem => (q.2.1.2,q.2.2.1)) := by fun_prop
  have flag := ((p.pair (a.pair (w.compose rowAt_poly))).compose wordFlags_poly).compose Easy.fst.poly
  exact (n.pair ((b.compose signGateT_poly).pair ((n.pair flag).compose indGateT_poly))).compose mulFieldT_poly

variable {p k : ℕ} [Fact p.Prime] (f : ℕ)

theorem postTerm_eq {r : Key k (Fact.out : p.Prime).pos} (i : Pt r) (a : Axis p k) :
    postTerm ((tally (2^f),tally p),codePt encLabel i,tally a.1.val,codedWord a.2) =
      tally ((tsgn (f := f) i.side * hit i.lab a).val) := by
  dsimp only [postTerm,codePt]
  rw [readWord,wordFlags_tally]
  simp only [signGateT_tally,indGateT_tally,mulFieldT_tally_val_ring,decide_eq_true_eq,tsgn,hit]

def postValue (q : ReadRequest) := subFieldT (q.1.1.1,
  postTerm (q.1.1,q.1.2.1,q.2),postTerm (q.1.1,q.1.2.2.1,q.2))

def readPost (q : ReadRequest) := (negFieldT (q.1.1.1,postValue q),postValue q)

theorem readPost_poly : Poly readPost := by
  have n : Poly (fun q : ReadRequest => q.1.1.1) := by fun_prop
  have a : Poly (fun q : ReadRequest => (q.1.1,q.1.2.1,q.2)) := by fun_prop
  have b : Poly (fun q : ReadRequest => (q.1.1,q.1.2.2.1,q.2)) := by fun_prop
  have h : Poly postValue := (n.pair ((a.compose postTerm_poly).pair (b.compose postTerm_poly))).compose subFieldT_poly
  exact ((n.pair h).compose negFieldT_poly).pair h

theorem readPost_eq (hp : 2 < p) {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    readPost (((tally (2^f),tally p),codePt encLabel (point e),record e.2.1 (selPin e)),
      tally a.1.val,codedWord a.2) =
      (tally (postL (f := f) e a).val,tally (postR (f := f) e a).val) := by
  dsimp only [readPost,postValue,record]
  rw [postTerm_eq,postTerm_eq,subFieldT_tally_val_ring,negFieldT_tally_val_ring]
  have h : postL (f := f) e a = -postR e a := by unfold postL postR; ring
  rw [h]; rfl

#print axioms readPost_poly
#print axioms readPost_eq
end
end AdaptiveTape.StrokeMinor.Align36
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
