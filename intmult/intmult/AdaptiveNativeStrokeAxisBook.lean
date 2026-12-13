/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAxisCodes
import AdaptiveNativeStrokeVisitKeys
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokeMaskWire

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint AxisCodes38 VisitKeysSlim35 PinWire EntryWire StrokeMaskWireSlim32
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

abbrev AxisRecord := Tally × Tally × List Tally

def axisBook (g : Geometry) := tagged (axisCodes g)

theorem axisBook_poly : Poly axisBook := axisCodes_poly.compose (tagged_poly default)

def axisRecord {p k : ℕ} (a : Axis p k) : AxisRecord :=
  (tally (axisIndex p k a).val,tally a.1.val,encWord a.2)

theorem axisBook_eq (p k : ℕ) :
    axisBook (geometry p k) = (StrokeScript.axes p k).map axisRecord := by
  unfold axisBook
  rw [axisCodes_eq_axes]
  apply List.ext_getElem
  · rw [tagged_length,List.length_map,List.length_map]
  intro i hi hj
  rw [tagged_getElem,List.getElem_map,List.getElem_map]
  simp only [StrokeScript.axes,List.getElem_ofFn,axisRecord,Equiv.apply_symm_apply]
  rfl

def testAxis (q : List Point × AxisRecord) := (q.2.1,maskAny (q.1,q.2.2))

theorem testAxis_poly : Poly testAxis := by
  have a : Poly (fun q : List Point × AxisRecord => q.2.1) := by fun_prop
  have b : Poly (fun q : List Point × AxisRecord => (q.1,q.2.2)) := by fun_prop
  exact a.pair (b.compose maskAny_poly)

def liveBook (q : Geometry × List Point) := polyPush testAxis (q.2,axisBook q.1)

theorem liveBook_poly : Poly liveBook :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose axisBook_poly)).compose (Poly.push default default testAxis_poly)

open scoped Classical

theorem liveBook_eq {p k : ℕ} {hp : 0 < p} (r : Key k hp) :
    liveBook (geometry p k,points r) = (StrokeScript.axes p k).map
      (fun a => (tally (axisIndex p k a).val,decide (Pt.live r a))) := by
  simp only [liveBook,axisBook_eq,polyPush,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,w⟩ _
  refine Prod.ext ?_ ?_
  · rfl
  exact Bool.eq_iff_iff.mpr ((maskAny_pointsList_iff_live (r := r) i w).trans decide_eq_true_iff.symm)

#print axioms axisBook_poly
#print axioms axisBook_eq
#print axioms liveBook_poly
#print axioms liveBook_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
