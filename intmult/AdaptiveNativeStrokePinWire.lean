/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAllPairs
import AdaptiveNativeStrokeAltWire
import AdaptiveNativeStrokeIndexWire
import AdaptiveNativeStrokePointsWire

namespace AdaptiveTape.StrokeMinor.PinWire
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open NativeSite.AstraMint.StrokeAnchor EntryWire AllPairs AltWireSlim31 StrokeIndexWire PointsWireSlim31
noncomputable section
set_option maxHeartbeats 650000
abbrev LabelCode := List (List Tally)
abbrev Point := Bool × LabelCode
abbrev Context := Tally × List Point
abbrev Record := Point × Point × Tally

def make (q : Context × Point) : Record :=
  let alt := altWire (q.2,q.1.2)
  (q.2,alt,firstCount (q.1.1,q.2.2,alt.2))

def choose (q : Context) := polyPush make (q,headSingleton q.2)

theorem make_poly : Poly make := by
  have a : Poly (fun q : Context × Point => (q.2,q.1.2)) := by fun_prop
  have b := a.compose altWire_poly
  have p : Poly (fun q : Context × Point => q.1.1) := by fun_prop
  have r : Poly (fun q : Context × Point => q.2) := by fun_prop
  exact r.pair (b.pair ((p.pair (r.sndCompose.pair b.sndCompose)).compose firstCount_poly))

theorem choose_poly : Poly choose :=
  (Poly.identity.pair (Easy.snd.poly.compose headSingleton_poly)).compose (Poly.push default default make_poly)

variable {p k : ℕ} {hp : 0 < p} (r : Key k hp)

def points := (pointsList r).map (codePt encLabel)
def record (b : Pin r) : Record := (codePt encLabel b.ref,codePt encLabel b.alt,tally b.index.val)

theorem make_eq (ref : Pt r) : make ((tally p,points r),codePt encLabel ref) = record r (pinOf r ref) := by
  simp only [make,points,altWire_pointsList]
  exact congrArg (fun i => (codePt encLabel ref,codePt encLabel (altOf r ref),i))
    (firstCount_tally ref (altOf r ref)).1

theorem choose_eq : choose (tally p,points r) = (pick r).toList.map (record r) := by
  rw [choose,polyPush,pick]
  have hh : headSingleton (points r) = ((pointsList r).head?).toList.map (codePt encLabel) := by
    unfold points
    cases pointsList r <;> rfl
  simp only [hh]
  cases (pointsList r).head? with
  | none => rfl
  | some ref => exact congrArg (fun a => [a]) (make_eq r ref)

variable {C : Type} [Codec C] [Inhabited C]

def process (f : C × Bool × LabelCode → Bool) (q : C × Tally × List LabelCode) :=
  choose (q.2.1,filterWire f (q.1,expand q.2.2))

theorem process_poly {f : C × Bool × LabelCode → Bool} (hf : Poly f) : Poly (process f) := by
  have a : Poly (fun q : C × Tally × List LabelCode => q.1) := by fun_prop
  have b : Poly (fun q : C × Tally × List LabelCode => q.2.1) := by fun_prop
  have c : Poly (fun q : C × Tally × List LabelCode => q.2.2) := by fun_prop
  exact (b.pair ((a.pair (c.compose expand_poly)).compose (filterWire_poly hf))).compose choose_poly

theorem process_eq (f : C × Bool × LabelCode → Bool) (z : C)
    (hf : ∀ (b : Bool) (u : Lbl p k), f (z,b,encLabel u) =
      decide (u ∈ if b then (hammingRectangle r).destinations else (hammingRectangle r).sources)) :
    process f (z,tally p,encodedLabels (p := p) (k := k) encLabel) = (pick r).toList.map (record r) := by
  simp only [process,expand_encodedLabels_eq_allPairs_map]
  rw [filterWire_allPairs_eq_pointsList (r := r) (encode := encLabel) f z hf]
  exact choose_eq r

#print axioms choose_eq
#print axioms process_poly
#print axioms process_eq
end
end AdaptiveTape.StrokeMinor.PinWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
