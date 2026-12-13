/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeUnalignEntry

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot NativeSite.AstraMint EntryWire LabelOrder FunctionOrder EndpointOrder PrepareOrder35
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512

def soloList (q : MarkInput) := soloMarks (q.2.2.2.2.2.2,q.1)

theorem soloList_poly : Poly soloList :=
  (show Poly (fun q : MarkInput => (q.2.2.2.2.2.2,q.1)) by fun_prop).compose soloMarks_poly

def undoBlock (q : MarkInput × Tally) :=
  let c := q.1.2.2
  let ks := packetKeys c
  polyPush undoEntry ((((ruler (soloList q.1),ruler ks),ks.map keyMarker),
    (dimensions c,q.1.2.1,q.2),bookFor c),endpointFeed (true,c))

theorem undoBlock_poly : Poly undoBlock := by
  have c : Poly (fun q : MarkInput × Tally => q.1.2.2) := by fun_prop
  have ks := c.compose packetKeys_poly
  have a : Poly (fun q : MarkInput × Tally => ruler (soloList q.1)) :=
    (Easy.fst.poly.compose soloList_poly).compose (Easy.ruler Easy.identity).poly
  have b := (a.pair (ks.compose (Easy.ruler Easy.identity).poly)).pair (ks.compose (Poly.maps _ keyMarker_poly))
  have d : Poly (fun q : MarkInput × Tally => (q.1.2.1,q.2)) := by fun_prop
  have head := b.pair (((c.compose dimensions_poly).pair d).pair (c.compose bookFor_poly))
  have e : Poly (fun q : MarkInput × Tally => (true,q.1.2.2)) := by fun_prop
  exact (head.pair (e.compose endpointFeed_poly)).compose (Poly.push default default undoEntry_poly)

variable {p k m f : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def rightEnds (l : List (Key k (Fact.out : p.Prime).pos)) :=
  endpointList hammingRectangle true (labelOrder p k) l

theorem soloList_eq (p k m : ℕ) (pad : Tally) :
    soloList (tally m,pad,core p k) = (soloRows p k m).map fun a =>
      Sum.elim (fun v => plainTag (flagLabel (tally (labelIndex p k v).val)))
        (fun z => soloTag (tally z.1.val,tally (labelIndex p k z.2).val)) a := by
  change soloMarks (tally (Fintype.card (Lbl p k)),tally m) = _
  simp only [soloMarks,soloRows,sumBank,List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · simp [Iter.lineup,labelOrder,List.map_ofFn,Function.comp_def]
  · apply queryBlocks_eq
    intro j
    simp [soloBlock,polyPush,Iter.lineup,labelOrder,List.map_ofFn,Function.comp_def]

theorem rightFeed_eq (hk : 1 ≤ k) (he : packetKeys (core p k) = rs.map Incidence.key) :
    endpointFeed (true,core p k) = (rightEnds rs).map (fun e => (encLabel e.1,Incidence.key e.2.1)) := by
  obtain ⟨ls,_,e,h⟩ := endpointFeed_exact (Fact.out : p.Prime).pos hk
  have inj : Function.Injective (fun r : Key k (Fact.out : p.Prime).pos => Incidence.key r) :=
    fun _ _ h => FindKey39.key_inj h
  have same : ls = rs := List.map_injective_iff.mpr inj (e.symm.trans he)
  subst ls
  exact h true

theorem undoBlock_eq (hp : 2 < p) (hk : 1 ≤ k) (hr : rs.Perm Finset.univ.toList)
    (he : packetKeys (core p k) = rs.map Incidence.key) (j : Fin m) :
    undoBlock ((tally m,tally (2^f),core p k),tally j.val) = (rightEnds rs).map fun e =>
      (tally ((posEquiv (scatterPerm hr)).symm (.inr (j,e.2.1))).val,
        (StrokeScript.compile hp f (.unalign j e)).code.map fun g =>
          (g.calls.map (BasicWire.ordinal (hammingReserve p k)),ScanRaw.rawScans g)) := by
  have r {A : Type} (l : List A) : ruler l = tally l.length := by
    rw [← recover_tally (ruler l),ruler_length]
  simp only [undoBlock,soloList_eq,r,he,List.length_map,bookFor_eq rs he,dimensions_eq (Fact.out : p.Prime).pos,
    rightFeed_eq hk he,polyPush,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simpa only [List.map_map,Function.comp_def] using undoEntry_eq (f := f) hp hr j e

#print axioms undoBlock_poly
#print axioms undoBlock_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
