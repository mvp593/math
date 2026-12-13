/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCells

/-! Enumerate the actual free descriptors in film order (owner-major,
cut-minor) from generated labels and cuts. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tests
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier Digits
open private walshCutIndex walshFreeRectangleFromCut walshIncidenceRectangle
  walshIncidenceRectangle_eq_iff from AdaptiveWalshRectangleIncidence
open private walshOwnedFreeRectangles from AdaptiveWalshFreeRectangles
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {L b : ℕ}

def fixedFrame (f : FreeBitRectangle 2 L b) := frame (walshFreeTargetReference f.val) f.val.1

theorem incidence_eq (f : FreeBitRectangle 2 L b) :
    incidence (walshFreeTargetReference f.val) f.val.1 = f.val :=
  (walshIncidenceRectangle_eq_iff true _ _).mpr (walshFreeTargetReference_mem f.val)

def owned (x : List Cuts × Label) := (polyPush merge (x.2,x.1)).filter permitted

theorem owned_poly : Poly owned :=
  (Easy.exchange.poly.compose (Poly.push [] [] merge_poly)).compose (Poly.filter _ permitted_poly)

def candidates (x : List Cuts × List Label) := (polyPush owned x).flatten

theorem candidates_poly : Poly candidates :=
  (Poly.push [] [] owned_poly).compose Easy.flatten.poly

private theorem owned_eq (v : BitLabel L b) (xs : List (BitCuts L b)) :
    owned (xs.map pattern,encode v) =
      ((xs.filterMap (walshFreeRectangleFromCut true v)).filter
        (fun f => decide (walshFreeTargetReference f.val = v))).map fixedFrame := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have value : permitted (frame v c) = decide
        (¬2 ∣ bitCutDistance c ∧ walshFreeTargetReference (incidence v c) = v) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact permitted_iff v c)
    have head : owned ((c::xs).map pattern,encode v) =
        if permitted (frame v c) then frame v c :: owned (xs.map pattern,encode v)
        else owned (xs.map pattern,encode v) := by
      simp only [owned,polyPush,List.map_cons,frame_eq,List.filter_cons]
    rw [head,value,ih,List.filterMap_cons,walshFreeRectangleFromCut]
    by_cases h : ¬2 ∣ bitCutDistance c
    · rw [dite_eq_left h]
      by_cases h' : walshFreeTargetReference (incidence v c) = v
      · have h'' : walshFreeTargetReference (walshIncidenceRectangle true v c) = v := h'
        simp [h,h',h'',fixedFrame]; rfl
      · have h'' : walshFreeTargetReference (walshIncidenceRectangle true v c) ≠ v := h'
        simp [h,h',h'']
    · simp [h]

def labels (L b : ℕ) := List.ofFn (walshLabelIndex L b).symm
def cutList (L b : ℕ) := List.ofFn (walshCutIndex L b)

theorem candidates_eq (L b : ℕ) :
    candidates ((cutList L b).map pattern,(labels L b).map encode) =
      (walshFreeRectangles L b).map fixedFrame := by
  simp only [candidates,polyPush,List.map_map,Function.comp_def,← List.flatMap_def,
    walshFreeRectangles,List.map_flatMap,labels]
  apply List.flatMap_congr
  intro v _
  exact owned_eq v (cutList L b)

theorem accepts_fixed (f : FreeBitRectangle 2 L b) (w : BitLabel L b) (s : Bool) :
    accepts s (fixedFrame f,encode w) = true ↔
      (if s then w ∈ bitSources f.val else w ∈ bitTargets f.val) := by
  rw [fixedFrame,accepts_iff,incidence_eq]

theorem rankPair_fixed {m : ℕ} (f : FreeBitRectangle 2 (2*m) b) :
    rankPair ((tally (Rank.Geo m b).D,letterBank b),fixedFrame f) =
      (tally (Module.finrank (ZMod 2) ((Rank.Geo m b).targetSpan f.val)),
       tally (Module.finrank (ZMod 2) (((Rank.Geo m b).targetSpan f.val).orthogonalBilin
          (Rank.Geo m b).form))) := by
  rw [fixedFrame,rankPair_eq,incidence_eq]

#print axioms candidates_poly
#print axioms candidates_eq
#print axioms accepts_fixed
#print axioms rankPair_fixed
end
end AdaptiveTape.SharedExecution.AstraPredict.Tests
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
