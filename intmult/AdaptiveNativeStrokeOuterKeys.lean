/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeKeyBranch
import AdaptiveNativeStrokeOuterOrder
import AdaptiveNativeStrokeCoordsPoly
import AdaptiveNativeStrokeCoordOrder
import AdaptiveNativeStrokeVisitKeys

namespace AdaptiveTape.StrokeMinor.Incidence
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot
open SupportCover FunctionOrder CoordOrder CoordsPoly OuterOrder VisitKeysSlim35
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

abbrev Library := List RowKey × List Row × Tally

def perMask (q : Library × List Bool) := branch (q.1, coordsTally q.2)

def outerKeys := polyFlat perMask

theorem outerKeys_poly : Poly outerKeys := by
  have a : Poly (fun q : Library × List Bool => q.1) := by fun_prop
  have b : Poly (fun q : Library × List Bool => q.2) := by fun_prop
  have c : Poly perMask := (a.pair (b.compose coordsTally_poly)).compose branch_poly
  exact polyFlat_poly default [] c

variable {h p k N fuel : ℕ} {hp : 0 < p}

/-- The lookup table is generated in the very same order as the inner
enumeration; no external numbering of the finite function spaces is used. -/
theorem outerKeys_exact (l : List (FarRectangles.Key h p k hp)) (hl : l.Perm Finset.univ.toList)
    (w : FarRectangles.Word h k ≃ Fin N)
    (hm : Fintype.card (FarRectangles.Key h p k hp) ^ p ≤ fuel) (hn : N ^ (h-p) ≤ fuel) :
    ∃ r : List (FarRectangles.LabelKey h p k hp), r.Perm Finset.univ.toList ∧
      outerKeys ((l.map rowKey,List.ofFn (fun i => row (w.symm i)),tally fuel),
        (supportList h p).map maskOfSupport) = r.map key := by
  classical
  let a : ∀ s : FarRectangles.Support h p, (Active s).Perm Finset.univ.toList :=
    fun s => by
      apply (List.perm_ext_iff_of_nodup (nodup_coords (P := fun i => i ∈ s.val)) (Finset.nodup_toList _)).mpr
      intro x
      exact iff_of_true (mem_coords x) (by simp)
  let b : ∀ s : FarRectangles.Support h p, (Inactive s).Perm Finset.univ.toList :=
    fun _ => coords_perm_univ
  let e := (posEquiv hl).symm
  refine ⟨outerList e w a b,outerList_perm_univ e w a b,?_⟩
  rw [table_eq hl rowKey]
  unfold outerKeys outerList List.sigma
  simp only [polyFlat,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => (supportList h p).flatMap f)
  funext s
  dsimp only [perMask]
  rw [← Prod.eta (coordsTally (maskOfSupport s)),coordsTally_maskOfSupport_fst,
    coordsTally_maskOfSupport_snd]
  rw [List.map_map]
  apply branch_eq s (a s) (b s) e w
  · have len : l.length = Fintype.card (FarRectangles.Key h p k hp) := by
      simpa using hl.length_eq
    rw [len,show (Active s).length = p from coords_active_length s]
    exact hm
  · rw [show (Inactive s).length = h-p from coords_inactive_length s]
    exact hn

#print axioms outerKeys_poly
#print axioms outerKeys_exact
end
end AdaptiveTape.StrokeMinor.Incidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
