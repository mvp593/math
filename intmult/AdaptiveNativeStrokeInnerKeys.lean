/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeInnerBranch
import AdaptiveNativeStrokeKeyAlphabet
import AdaptiveNativeStrokeAnchorCut
import AdaptiveNativeStrokeVisitKeys
import AdaptiveNativeStrokeCoordOrder

namespace AdaptiveTape.StrokeMinor.Incidence
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot
open SupportCover AnchorCutSlim37 InnerOrderSlim35 KeyAlphabet37 CoordOrder VisitKeysSlim35
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

abbrev Alphabet := (List BitKey × List (List Bool)) × Tally

def innerMask (q : Alphabet × List Bool) :=
  let a := anchorCut q.2
  InnerBranchSlim37.branch ((a.1,q.1.1.2,q.1.1.1,q.1.2),a.2)

theorem innerMask_poly : Poly innerMask := by
  have prep : Poly (fun q : Alphabet × (Tally × List Tally × List Tally) =>
      ((q.2.1,q.1.1.2,q.1.1.1,q.1.2),q.2.2)) := by fun_prop
  have cut : Poly (fun q : Alphabet × List Bool => (q.1,anchorCut q.2)) :=
    Easy.fst.poly.pair (Easy.snd.poly.compose anchorCut_poly)
  exact (cut.compose prep).compose InnerBranchSlim37.branch_poly

def innerKeys (q : (Tally × Tally) × Tally × List (List Bool)) :=
  polyFlat innerMask ((alphabet q.1,q.2.1),q.2.2)

theorem innerKeys_poly : Poly innerKeys := by
  have a : Poly (fun q : (Tally × Tally) × Tally × List (List Bool) => q.1) := by fun_prop
  have b : Poly (fun q : (Tally × Tally) × Tally × List (List Bool) => q.2.1) := by fun_prop
  have c : Poly (fun q : (Tally × Tally) × Tally × List (List Bool) => q.2.2) := by fun_prop
  exact (((a.compose alphabet_poly).pair b).pair c).compose (polyFlat_poly default [] innerMask_poly)

theorem innerKeys_exact {h p k fuel : ℕ} (hp : 0 < p)
    (hm : Fintype.card (LetterRectangles.Key k) ^ (p-1) ≤ fuel)
    (hn : (2^k) ^ (h-p) ≤ fuel) :
    ∃ l : List (FarRectangles.Key h p k hp), l.Perm Finset.univ.toList ∧
      innerKeys ((tally k,tally (2^k)),tally fuel,(supportList h p).map maskOfSupport) = l.map rowKey := by
  obtain ⟨ek,el,hal,_,hl,_⟩ := (alphabet_main k).2.1
  refine ⟨_,keysList_perm_univ (hh := h) hp hl el ek,?_⟩
  unfold innerKeys keysList
  rw [hal]
  simp only [polyFlat,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => (supportList h p).flatMap f)
  funext s
  dsimp only [innerMask]
  rw [anchorCut_maskOfSupport (hp := hp),List.map_map]
  apply InnerBranchSlim37.branch_eq s el ek
  · rw [coords_anchor_erase_length]; exact hm
  · rw [coords_inactive_length]; exact hn

#print axioms innerKeys_poly
#print axioms innerKeys_exact
end
end AdaptiveTape.StrokeMinor.Incidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
