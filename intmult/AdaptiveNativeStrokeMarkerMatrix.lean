/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFindKey
import AdaptiveNativeStrokePartialMatrix

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code FindKey39 LinearRows
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

abbrev Marker := Bool × Tally × Incidence.Key

def compareMarker := pairEq boolEq (pairEq tallyEq keyEq)

theorem compareMarker_poly : Poly compareMarker :=
  pairEq_poly boolEq_poly (pairEq_poly tallyEq_poly keyEq_poly)

theorem compareMarker_iff (a b : Marker) : compareMarker (a,b) = true ↔ a = b :=
  pairEq_iff boolEq_iff (pairEq_iff tallyEq_iff keyEq_iff) a b

def weightBit (q : (Tally × Marker) × Marker) :=
  (q.1.1,if compareMarker (q.1.2,q.2) then tally 1 else tally 0)

theorem weightBit_poly : Poly weightBit := by
  have p : Poly (fun q : (Tally × Marker) × Marker => q.1.1) := by fun_prop
  have h : Poly (fun q : (Tally × Marker) × Marker => (q.1.2,q.2)) := by fun_prop
  exact p.pair ((h.compose compareMarker_poly).compose
    (Easy.finite (fun b : Bool => if b then tally 1 else tally 0)).poly)

def markerRow (q : (Tally × List Marker) × Marker) :=
  polyPush weightBit ((q.1.1,q.2),q.1.2)

def markerMatrix (q : (Tally × List Marker) × List Marker) := polyPush markerRow q

theorem markerMatrix_poly : Poly markerMatrix := by
  have h : Poly (fun q : (Tally × List Marker) × Marker => ((q.1.1,q.2),q.1.2)) := by fun_prop
  exact Poly.push default default (h.compose (Poly.push default default weightBit_poly))

theorem markerMatrix_eq {A D : Type} [DecidableEq D] {p : ℕ} [Fact p.Prime]
    (xs : List A) (ys : List D) (f : A → D) {enc : D → Marker} (inj : Function.Injective enc) :
    markerMatrix ((tally p,xs.map (fun a => enc (f a))),ys.map enc) =
      ys.map fun d => xs.map fun a => (tally p,tally (indicator p d (f a)).val) := by
  simp only [markerMatrix,markerRow,polyPush,List.map_map,Function.comp_def,weightBit,
    compareMarker_iff,inj.eq_iff,indicator]
  apply List.map_congr_left
  intro d _
  apply List.map_congr_left
  intro a _
  split <;> simp only [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,ZMod.val_zero]

#print axioms markerMatrix_poly
#print axioms markerMatrix_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
