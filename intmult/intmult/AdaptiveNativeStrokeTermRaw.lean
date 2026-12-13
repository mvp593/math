/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCommonRaw
import AdaptiveNativeStrokeBackIssue
import AdaptiveNativeStrokeBoundTerms

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication Code Carry
open OAI.Computability.NearSquareRoot.Interchange StageLedger
open NativeSite.AstraMint AstraPivot BasicWire VisitKeysSlim35 StrokeBackIssue44 EntryWire
noncomputable section
set_option maxHeartbeats 710000
set_option synthInstance.maxSize 512

def forwardRaw (s : Bool) (q : CommonArgs × BoundRecord) :=
  bif q.2.2.2.isEmpty then singleRaw (q.1,!s,q.2.2.1) else polyFlat commonRaw (q.1,q.2.2.2)

def termRaw (s : Bool) (q : CommonArgs × BoundRecord) :=
  bif s then forwardRaw s q else backIssue (q.1.2.1,forwardRaw s q)

theorem termRaw_poly (s : Bool) : Poly (termRaw s) := by
  have test : Poly (fun q : CommonArgs × BoundRecord => q.2.2.2.isEmpty) :=
    (show Easy (fun q : CommonArgs × BoundRecord => q.2.2.2) by fun_prop).poly.compose (vacant Pinned).poly
  have a : Poly (fun q : CommonArgs × BoundRecord => (q.1,!s,q.2.2.1)) := by fun_prop
  have b : Poly (fun q : CommonArgs × BoundRecord => (q.1,q.2.2.2)) := by fun_prop
  have h : Poly (forwardRaw s) := test.choose (a.compose singleRaw_poly)
    (b.compose (polyFlat_poly default default commonRaw_poly))
  have c : Poly (fun q : CommonArgs × BoundRecord => q.1.2.1) := by fun_prop
  exact (Easy.const s).poly.choose h ((c.pair h).compose backIssue_poly)

variable {p k m f : ℕ} [Fact p.Prime]

abbrev Term (p k : ℕ) [Fact p.Prime] (s : Bool) :=
  RankTerm (nodeRectangles p k) s (selectedAt p k s)

def termRecord (s : Bool) (t : Term p k s) : BoundRecord :=
  (tally t.1.val,encLabel (selectedAt p k s t.1),
    t.2.toList.map fun b => pinned ⟨selectedAt p k s t.1,b⟩)

def commonArgs (width f : ℕ) (j : Fin m) (p k : ℕ) : CommonArgs :=
  ((tally width,tally m),tally (2^f),geometry p k,tally j.val)

theorem gatherRaw_eq (hp : 2 < p) (width : ℕ) (j : Fin m) (t : Term p k true) :
    termRaw true (commonArgs width f j p k,termRecord true t) =
      (StrokeScript.compile hp f (.gather j t)).code.map fun g =>
        (g.calls.map (ordinal width),ScanRaw.rawScans g) := by
  rcases t with ⟨i,_|b⟩
  · erw [gather_none_code (k := k) (f := f) hp j i]
    exact singleRaw_eq hp width j false ((AstraPivot.select p k).row i)
  · erw [gather_some_code (k := k) (f := f) hp j i b]
    change commonRaw (commonArgs width f j p k,pinned (s := true) ⟨_,b⟩) ++ [] = _
    rw [List.append_nil]
    exact commonRaw_eq hp width j (s := true) ⟨_,b⟩

theorem distributeRaw_eq (hp : 2 < p) (width : ℕ) (j : Fin m) (t : Term p k false) :
    termRaw false (commonArgs width f j p k,termRecord false t) =
      (StrokeScript.compile hp f (.distribute j t)).code.map fun g =>
        (g.calls.map (ordinal width),ScanRaw.rawScans g) := by
  simp only [termRaw,commonArgs,Bool.cond_false]
  rcases t with ⟨i,_|b⟩
  · erw [distribute_none_code (k := k) (f := f) hp j i]
    rw [← backIssue_map_eq]
    apply congrArg (fun xs => backIssue (tally (2^f),xs))
    exact singleRaw_eq hp width j true ((AstraPivot.select p k).col i)
  · erw [distribute_some_code (k := k) (f := f) hp j i b]
    rw [← backIssue_map_eq]
    apply congrArg (fun xs => backIssue (tally (2^f),xs))
    change commonRaw (commonArgs width f j p k,pinned (s := false) ⟨_,b⟩) ++ [] = _
    rw [List.append_nil]
    exact commonRaw_eq hp width j (s := false) ⟨_,b⟩

#print axioms termRaw_poly
#print axioms gatherRaw_eq
#print axioms distributeRaw_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
