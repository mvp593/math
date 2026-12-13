/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTests
import OAI.Computability.IntegerMultiplication.Match

/-! Compact cell descriptions from the genuine label/cut pair. The physical
filters decide source/target membership, unique ownership and free status.
Both dimensions come from scans of the alphabet, not caller-supplied ranks. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tests
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier Digits
open private walshIncidenceRectangle from AdaptiveWalshRectangleIncidence
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

abbrev Frame := List Cell
abbrev Letters := List Word

def merge (x : Label × Cuts) : Frame := zipFair [] [] (x.2,x.1)
theorem merge_poly : Poly merge := (Easy.exchange.compose (easy_zip [] [])).poly

def accepts (s : Bool) (x : Frame × Label) :=
  every ((zipFair ([],[]) [] x).map (probe s))
theorem accepts_poly (s : Bool) : Poly (accepts s) :=
  ((easy_zip ([],[]) []).poly.compose (Poly.maps _ (probe_poly s))).compose every_poly

def mark (x : Cell) := bif someBit x.1 then [()] else []

def distance (x : Frame) := (x.map mark).flatten

def permitted (x : Frame) :=
  both (someBit (Staff.quot (distance x,tally 2)).2,every (x.map owner))

theorem permitted_poly : Poly permitted := by
  have a : Poly mark := Poly.choose (Easy.fst.poly.compose someBit_poly) (Easy.const [()]).poly (Easy.const []).poly
  have d : Poly distance := (Poly.maps _ a).compose Easy.flatten.poly
  exact (((d.pair (Easy.const (tally 2)).poly).compose Staff.stable_q).sndCompose.compose someBit_poly).pair
    ((Poly.maps _ owner_poly).compose every_poly) |>.compose both_poly

def pivots (x : Letters × Cell) := ruler ((polyPush id (x.2,x.1)).filter pivot)

theorem pivots_poly : Poly pivots :=
  ((Easy.exchange.poly.compose (Poly.push ([],[]) [] Poly.identity)).compose
    (Poly.filter _ pivot_poly)).compose (Easy.ruler Easy.identity).poly

def rank (x : Letters × Frame) := [()] ++ (polyPush pivots x).flatten

theorem rank_poly : Poly rank :=
  (Easy.const [()]).poly.app ((Poly.push [] ([],[]) pivots_poly).compose Easy.flatten.poly)

def rankPair (x : (Tally × Letters) × Frame) :=
  let t := rank (x.1.2,x.2)
  (t,(cutLists (t,x.1.1)).2)

theorem rankPair_poly : Poly rankPair := by
  have h : Poly (fun x : (Tally × Letters) × Frame => rank (x.1.2,x.2)) :=
    ((Easy.fst.poly.compose Easy.snd.poly).pair Easy.snd.poly).compose rank_poly
  exact h.pair ((h.pair (Easy.fst.poly.compose Easy.fst.poly)).compose
    (easy_cut Easy.identity).sndCompose.poly)

variable {L b : ℕ}

def frame (v : BitLabel L b) (c : BitCuts L b) := List.ofFn (fun i => cell (c i) (v i))

def incidence (v : BitLabel L b) (c : BitCuts L b) : BitRectangle L b :=
  walshIncidenceRectangle true v c

theorem frame_eq (v : BitLabel L b) (c : BitCuts L b) :
    merge (encode v,pattern c) = frame v c := by
  simp only [merge,encode,pattern,frame,List.ofFn_eq_map,fair,cell]

theorem accepts_iff (v w : BitLabel L b) (c : BitCuts L b) (s : Bool) :
    accepts s (frame v c,encode w) = true ↔
      (if s then w ∈ bitSources (incidence v c) else w ∈ bitTargets (incidence v c)) := by
  have z : zipFair ([],[]) [] (frame v c, encode w) =
      List.ofFn (fun i => (cell (c i) (v i),List.ofFn (w i))) := by
    simp only [frame,encode,List.ofFn_eq_map,fair]
  rw [accepts,z,List.map_ofFn,every_ofFn]
  cases s
  · simp only [Function.comp_def,target_iff]; rfl
  · simp only [Function.comp_def,source_iff]; rfl

theorem distance_eq (v : BitLabel L b) (c : BitCuts L b) : distance (frame v c) = tally (bitCutDistance c) := by
  rw [← recover_tally (distance _)]
  congr 1
  simp only [distance,frame,List.length_flatten,List.map_ofFn,List.sum_ofFn,bitCutDistance]
  apply Finset.sum_congr rfl
  intro i _
  cases h : c i <;> simp [Function.comp_def,h,mark,cell,cut,someBit,Iter.small]

theorem permitted_iff (v : BitLabel L b) (c : BitCuts L b) :
    permitted (frame v c) = true ↔ ¬ 2 ∣ bitCutDistance c ∧ walshFreeTargetReference (incidence v c) = v := by
  rw [permitted,distance_eq,Staff.quot_r,both,Bool.and_eq_true]
  apply and_congr
  · simp only [someBit,Iter.small,List.length_nil,tally_length,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]
    omega
  simp only [frame,List.map_ofFn,every_ofFn,Function.comp_def,owner_iff]
  exact funext_iff.symm

def letterBank (b : ℕ) := (List.ofFn (walshLetterIndex b).symm).map (fun a => List.ofFn a)

theorem pivots_eq (c : Option (Fin b)) (v : BitLetter b) :
    pivots (letterBank b,cell c v) = tally (Fintype.card {w : BitLetter b // Rank.allowed c v w}) := by
  let f (w : BitLetter b) := (cell c v,List.ofFn w)
  let l := List.ofFn (walshLetterIndex b).symm
  rw [← recover_tally (pivots _)]
  congr 1
  change (ruler ((polyPush id (cell c v, l.map (fun a => List.ofFn a))).filter pivot)).length = _
  rw [ruler_length]
  have e : polyPush id (cell c v,l.map (fun a => List.ofFn a)) = l.map f := by
    simp only [polyPush,List.map_map]; rfl
  rw [e,List.filter_map,List.length_map,← List.toFinset_card_of_nodup
    ((List.nodup_ofFn_ofInjective (walshLetterIndex b).symm.injective).filter _),Fintype.card_subtype]
  apply congrArg Finset.card
  ext w
  have h : w ∈ List.ofFn (walshLetterIndex b).symm := List.mem_ofFn.mpr ⟨walshLetterIndex b w,(walshLetterIndex b).symm_apply_apply w⟩
  simp only [List.mem_toFinset,List.mem_filter,h,true_and,Function.comp_def,f,pivot_iff,
    Finset.mem_filter,Finset.mem_univ]

theorem rank_eq (v : BitLabel L b) (c : BitCuts L b) :
    rank (letterBank b,frame v c) = tally (Rank.measure c v) := by
  rw [← recover_tally (rank _)]
  simp only [rank,frame,polyPush,List.length_append,List.length_cons,List.length_nil,
    List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def,pivots_eq,tally_length,Rank.measure]

theorem rankPair_eq {m : ℕ} (v : BitLabel (2*m) b) (c : BitCuts (2*m) b) :
    rankPair ((tally (Rank.Geo m b).D,letterBank b),frame v c) =
      (tally (Module.finrank (ZMod 2) ((Rank.Geo m b).targetSpan (incidence v c))),
       tally (Module.finrank (ZMod 2) (((Rank.Geo m b).targetSpan (incidence v c)).orthogonalBilin
          (Rank.Geo m b).form))) := by
  have hv : v ∈ bitTargets (incidence v c) := fun _ => rfl
  rw [Rank.target_rank v _ hv,Rank.orthogonal_rank v _ hv]
  simp only [rankPair,rank_eq,cutLists,tally_length,show (incidence v c).1 = c from rfl]
  simp [tally]

#print axioms rankPair_poly
#print axioms rankPair_eq
#print axioms permitted_iff
#print axioms accepts_iff
end
end AdaptiveTape.SharedExecution.AstraPredict.Tests
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
