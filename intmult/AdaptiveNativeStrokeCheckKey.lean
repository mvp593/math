/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokeBitLetter
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokeMaskWire

namespace AdaptiveTape.StrokeMinor.Incidence
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open BitLetter PinWire EntryWire AllPairs PointsWireSlim31 StrokeMaskWireSlim32
open NativeSite.AstraMint.StrokeAnchor
noncomputable section
set_option maxHeartbeats 800000

def wordBits := polyPush bitLetterTally
def labelBits := polyPush wordBits
abbrev Request := Tally × Key

def accepts (q : Request × Bool × LabelCode) := check (q.1.2,q.2.1,labelBits (q.1.1,q.2.2))

theorem accepts_poly : Poly accepts := by
  have w : Poly wordBits := Poly.push [] [] bitLetterTally_poly
  have l : Poly labelBits := Poly.push [] [] w
  have a : Poly (fun q : Request × Bool × LabelCode => q.1.2) := by fun_prop
  have b : Poly (fun q : Request × Bool × LabelCode => q.2.1) := by fun_prop
  have c : Poly (fun q : Request × Bool × LabelCode => (q.1.1,q.2.2)) := by fun_prop
  exact (a.pair (b.pair (c.compose l))).compose check_poly

variable {p k : ℕ} {hp : 0 < p} (r : HammingRectangleKey p k hp)

def binary (u : AstraPivot.Lbl p k) : FarRectangles.Label (2*p-1) k :=
  fun i j => binaryLetter k (u i j)

theorem bits_eq (u : AstraPivot.Lbl p k) :
    labelBits (tally k,encLabel u) = List.ofFn fun i => row (binary u i) := by
  simp only [labelBits,wordBits,polyPush,encLabel,encWord,List.map_ofFn,Function.comp_def,
    bitLetterTally_tally,row,binary]

theorem accepts_eq (s : Bool) (u : AstraPivot.Lbl p k) :
    accepts ((tally k,key r),s,encLabel u) =
      decide (u ∈ if s then (hammingRectangle r).destinations else (hammingRectangle r).sources) := by
  simp only [accepts,bits_eq]
  apply Bool.eq_iff_iff.mpr
  rw [check_eq,decide_eq_true_iff]
  cases s <;> simp only [hammingRectangle,labelsOn,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.false_eq_true,if_false,if_true] <;> rfl

def pointsWire (q : Request × List LabelCode) := filterWire accepts (q.1,expand q.2)

theorem pointsWire_poly : Poly pointsWire :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose expand_poly)).compose (filterWire_poly accepts_poly)

theorem pointsWire_eq : pointsWire ((tally k,key r),encodedLabels (p := p) (k := k) encLabel) = points r := by
  simp only [pointsWire,expand_encodedLabels_eq_allPairs_map]
  exact filterWire_allPairs_eq_pointsList (r := r) (encode := encLabel) accepts _ (accepts_eq r)

theorem pin_eq : process accepts ((tally k,key r),tally p,encodedLabels (p := p) (k := k) encLabel) =
    (pick r).toList.map (record r) := process_eq r accepts _ (accepts_eq r)

theorem live_eq (i : Fin (2*p-1)) (w : Word p (2^k)) :
    maskAny (pointsWire ((tally k,key r),encodedLabels (p := p) (k := k) encLabel),
      tally i.val,encWord w) = true ↔ AstraPivot.Pt.live r (i,w) := by
  rw [pointsWire_eq]
  exact maskAny_pointsList_iff_live (r := r) i w

#print axioms accepts_poly
#print axioms accepts_eq
#print axioms pointsWire_poly
#print axioms pin_eq
#print axioms live_eq
end
end AdaptiveTape.StrokeMinor.Incidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
