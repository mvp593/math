/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignCode
import AdaptiveNativeStrokeScanAxes

namespace AdaptiveTape.StrokeMinor.Control
open AstraPivot NativeSite.AstraMint Align36
open OAI.Computability.NearSquareRoot.Interchange StageLedger
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
variable {p k m f : ℕ} [Fact p.Prime]

def singleCode (j : Fin m) (s : Bool) (v : Lbl p k) : List (Gate p k (2^f) m) :=
  StrokeSingleton.singletonGates j (cval (p := p) (f := f)) s v (StrokeGatherFold.axesRank p k)

def commonCode {s : Bool} (j : Fin m) (e : Endpt k (Fact.out : p.Prime).pos s) :
    List (Gate p k (2^f) m) :=
  (StrokeScript.cross (n := 2^f) (m := m) (selPin e)).code ++
    singleCode j (selPin e).ref.side (selPin e).ref.lab

theorem chart_common (hp : 2 < p) {s : Bool} (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos s) :
    ((StrokeScript.chart (cval (p := p) (f := f)) (prime_unit hp f) e.2.1).common j).code =
      commonCode (f := f) j e := by
  refine ((StrokeScript.chart_codes (cval (p := p) (f := f)) (prime_unit hp f) (point e)).2 j).trans ?_
  unfold commonCode singleCode
  rw [← ScanAxes.axes_eq_axesRank]
  rfl

theorem gather_none_code (hp : 2 < p) (j : Fin m) (i : H p k) :
    (StrokeScript.compile hp f (.gather j ⟨i,none⟩)).code =
      singleCode (f := f) j false ((AstraPivot.select p k).row i) := by
  unfold singleCode
  rw [← ScanAxes.axes_eq_axesRank]
  rfl

theorem distribute_none_code (hp : 2 < p) (j : Fin m) (i : H p k) :
    (StrokeScript.compile hp f (.distribute j ⟨i,none⟩)).code =
      Gate.back (singleCode (f := f) j true ((AstraPivot.select p k).col i)) := by
  unfold singleCode
  rw [← ScanAxes.axes_eq_axesRank]
  rfl

theorem gather_some_code (hp : 2 < p) (j : Fin m) (i : H p k)
    (u : Incident (nodeRectangles p k) true ((AstraPivot.select p k).row i)) :
    (StrokeScript.compile hp f (.gather j ⟨i,some u⟩)).code =
      commonCode (f := f) (s := true) j ⟨(AstraPivot.select p k).row i,u⟩ :=
  chart_common hp j (s := true) ⟨(AstraPivot.select p k).row i,u⟩

theorem distribute_some_code (hp : 2 < p) (j : Fin m) (i : H p k)
    (u : Incident (nodeRectangles p k) false ((AstraPivot.select p k).col i)) :
    (StrokeScript.compile hp f (.distribute j ⟨i,some u⟩)).code =
      Gate.back (commonCode (f := f) (s := false) j ⟨(AstraPivot.select p k).col i,u⟩) :=
  congrArg Gate.back (chart_common hp j (s := false) ⟨(AstraPivot.select p k).col i,u⟩)

#print axioms gather_none_code
#print axioms distribute_none_code
#print axioms gather_some_code
#print axioms distribute_some_code
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
