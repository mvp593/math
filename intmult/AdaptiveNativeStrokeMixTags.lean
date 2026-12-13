/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTermOrders

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open AstraPivot PrepareOrder35 RankLinkSlim37 MinorSelectors39
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev MixTag := Bool × Marker × Tally × Tally
def leftTag (x : Marker) : MixTag := (false,x,[],[])
def rightTag (q : Tally × Tally) : MixTag := (true,default,q)
def rightBlock (q : List Tally × Tally) := polyPush rightTag (q.2,q.1)
def mixTags (z : MarkInput × List Tally) :=
  (partialMarks z.1).map leftTag ++ queryBlocks rightBlock (z.2,z.1.1)

theorem mixTags_poly : Poly mixTags := by
  have l : Poly leftTag := by unfold leftTag; fun_prop
  have r : Poly rightTag := by unfold rightTag; fun_prop
  have a : Poly (fun q : List Tally × Tally => (q.2,q.1)) := by fun_prop
  have b : Poly (fun z : MarkInput × List Tally => (z.2,z.1.1)) := by fun_prop
  have block : Poly rightBlock := a.compose (Poly.push default default r)
  have f := ((show Poly (fun z : MarkInput × List Tally => z.1) by fun_prop).compose partialMarks_poly).compose (Poly.maps _ l)
  exact (f.pair (b.compose (queryBlocks_poly block))).compose Easy.append.poly

def minorSize (q : Core) := ruler (compact (dimensions q)).1

theorem minorSize_poly : Poly minorSize :=
  (dimensions_poly.compose compact_poly).compose (Easy.ruler Easy.fst).poly

def inputTags (q : MarkInput) := mixTags (q,(termFeed true q.2.2).map Prod.fst)
def outputTags (q : MarkInput) := mixTags (q,Iter.lineup (minorSize q.2.2))

theorem inputTags_poly : Poly inputTags := by
  have h : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  exact (Poly.identity.pair ((h.compose (termFeed_poly true)).compose (Poly.maps _ Easy.fst.poly))).compose mixTags_poly

theorem outputTags_poly : Poly outputTags := by
  have h : Poly (fun q : MarkInput => q.2.2) := by fun_prop
  exact (Poly.identity.pair ((h.compose minorSize_poly).compose Iter.poly_line)).compose mixTags_poly

variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def mixTag {A : Type} (ix : A → ℕ) : Locations p k m ⊕ Fin m × A → MixTag :=
  Sum.elim (fun x => leftTag (marker Incidence.key x))
    (fun z => rightTag (tally z.1.val,tally (ix z.2)))

theorem mixTags_eq {A : Type} (ix : A → ℕ) (xs : List A) (pad : Tally)
    (he : packetKeys (core p k) = rs.map Incidence.key) :
    mixTags ((tally m,pad,core p k),xs.map (fun a => tally (ix a))) =
      (sumBank (afterPartial m rs) (prodBank (queries m) xs)).map (mixTag ix) := by
  simp only [mixTags,partialMarks_eq pad he,sumBank,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · rfl
  · apply queryBlocks_eq
    intro j
    simp only [rightBlock,polyPush,List.map_map]
    rfl

abbrev MixDest (p k m : ℕ) [Fact p.Prime] := Locations p k m ⊕ Fin m × H p k

def mixRows (m : ℕ) (l : List (Key k (Fact.out : p.Prime).pos)) : List (MixDest p k m) :=
  sumBank (afterPartial m l) (prodBank (queries m) (queries (hammingLabelMatrix p (2^k)).rank))

theorem mixRows_perm (hr : rs.Perm Finset.univ.toList) : (mixRows m rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (afterPartial_perm hr) (perm_prodBank_univ (queries_perm _) (queries_perm _))

theorem minorSize_eq : minorSize (core p k) = tally (hammingLabelMatrix p (2^k)).rank := by
  rw [minorSize,dimensions_eq (Fact.out : p.Prime).pos,ruler_compact39]

theorem inputTags_eq (hk : 1 ≤ k) (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    inputTags (tally m,pad,core p k) = (termRows m true rs).map (mixTag (fun t => t.1.val)) := by
  simp only [inputTags,orderedTerms_eq true hk he,List.map_map]
  exact mixTags_eq (fun t : Term p k true => t.1.val) _ pad he

theorem outputTags_eq (pad : Tally) (he : packetKeys (core p k) = rs.map Incidence.key) :
    outputTags (tally m,pad,core p k) = (mixRows m rs).map (mixTag Fin.val) := by
  have h (n : ℕ) : Iter.lineup (tally n) = (queries n).map (fun j => tally j.val) := by
    simp [Iter.lineup,queries,List.map_ofFn]
  simp only [outputTags,minorSize_eq,h]
  exact mixTags_eq Fin.val _ pad he

#print axioms inputTags_poly
#print axioms outputTags_poly
#print axioms inputTags_eq
#print axioms outputTags_eq
#print axioms mixRows_perm
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
