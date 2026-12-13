/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictAxes

/-! A uniform generator of the pre-erasure child ledger. The input for the
charged part is only four rulers. Free rectangles supply two ranks and two
lists of incident lane numbers; no axes, individual requests, coefficient
words, child tags, child rows or descending-index table are inputs. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open scoped Classical
open private p queries_eq from AdaptiveWalshSharedPencil
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section

abbrev Key := Tally × Tally
abbrev Port := Tally × List Tally
abbrev Free := Port × Port
abbrev Charged := Tally × Tally × Tally × Tally
abbrev Seed := Tally × Charged × List Free

def key {k : ℕ} (q : Fin (A k) × Fin (W k)) : Key := (tally q.1.val,tally q.2.val)
def laneKey {k : ℕ} (r : Lane k) := tally (role r.1 r.2).val

def copies (x : Tally × List Key) := (x.1.map fun _ => x.2).flatten
@[local fun_prop] theorem copies_poly : Poly copies :=
  (Packed.chamber (X := List Key)).compose Easy.flatten.poly

def line (x : Tally × Tally) := polyPush Prod.swap (x.2,down (x.1 ++ x.1))
@[local fun_prop] theorem line_poly : Poly line :=
  (Easy.snd.poly.pair (show Poly (fun x : Tally × Tally => down (x.1 ++ x.1)) by
      unfold down; fun_prop)).compose (Poly.push [] [] Easy.exchange.poly)

def port (x : Port) := (polyPush line x).flatten
@[local fun_prop] theorem port_poly : Poly port :=
  (Poly.push [] [] line_poly).compose Easy.flatten.poly

def emitFree (x : Free) := port x.1 ++ port x.2
@[local fun_prop] theorem emitFree_poly : Poly emitFree := by unfold emitFree; fun_prop

def emitCharged (x : Charged) :=
  copies (x.1,copies (x.2.1,port (x.2.2.2,Iter.lineup x.2.2.1)))
@[local fun_prop] theorem emitCharged_poly : Poly emitCharged := by unfold emitCharged; fun_prop

def generate (x : Seed) := copies (x.1,emitCharged x.2.1 ++ (x.2.2.map emitFree).flatten)

theorem generate_poly : Poly generate := by
  have a : Poly (fun x : Seed => (x.2.2.map emitFree).flatten) :=
    ((Easy.snd.poly.compose Easy.snd.poly).compose (Poly.maps _ emitFree_poly)).compose Easy.flatten.poly
  exact (Easy.fst.poly.pair ((Easy.snd.poly.compose (Easy.fst.poly.compose emitCharged_poly)).app a)).compose copies_poly

def freeSeed {k : ℕ} (rs : List (Lane k)) (f : Rect k) : Free :=
  ((tally (srcRank f), (rs.filter (fun r => decide (r.1 ∈ bitSources f.val))).map laneKey),
   (tally (dstRank f), (rs.filter (fun r => decide (r.1 ∈ bitTargets f.val))).map laneKey))

def chargedSeed (k : ℕ) : Charged := (tally (chargedRectCount k), tally (walshQueryCount k),
    tally (walshShiftCount k), tally (Geom k).D)

def freeList (k : ℕ) := walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)

def filmSeed {k : ℕ} (rs : List (Lane k)) : Seed :=
  (tally (walshWindowDegree k), chargedSeed k, (freeList k).map (freeSeed rs))

def seed (k : ℕ) := filmSeed (scheduledFreeRoles k)

def freeRequests {k : ℕ} (rs : List (Lane k)) (f : Rect k) : List (Fin (A k) × Fin (W k)) :=
  rs.flatMap (fun r => generatedSourceRequests f r.1 r.2) ++
  rs.flatMap (fun r => (generatedTargetAxes f r.1).map fun a => (a,role r.1 r.2))

private theorem copies_const {X : Type} (xs : List X) (ys : List Key) :
    copies (tally xs.length,ys) = xs.flatMap (fun _ => ys) := by
  simp only [copies,tally,List.flatMap_def,List.map_const',List.length_replicate]

private theorem line_eq (n : ℕ) (r : Tally) :
    line (tally n,r) = (down (tally (2*n))).map (fun a => (a,r)) := by
  have h : tally n ++ tally n = tally (2*n) := by simp only [two_mul,tally,List.replicate_add]
  simp only [line,polyPush,h,Prod.swap]

private theorem port_eq {X : Type} (n : ℕ) (includeLane : X → Prop) [DecidablePred includeLane]
    (encode : X → Tally) (xs : List X) :
    port (tally n,(xs.filter (fun x => decide (includeLane x))).map encode) =
      xs.flatMap fun x =>
        (if includeLane x then down (tally (2*n)) else []).map (fun a => (a,encode x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [port,polyPush,line_eq] at ih ⊢
    by_cases hx : includeLane x <;> simp only [List.filter_cons,hx,decide_true,decide_false,
      Bool.false_eq_true,↓reduceIte,List.map_cons,List.flatten_cons,List.flatMap_cons,
      ih,List.map_nil,List.nil_append]

theorem emitFree_eq {k : ℕ} (rs : List (Lane k)) (f : Rect k) :
    emitFree (freeSeed rs f) = (freeRequests rs f).map key := by
  have a := port_eq (srcRank f) (fun r : Lane k => r.1 ∈ bitSources f.val) laneKey rs
  have b := port_eq (dstRank f) (fun r : Lane k => r.1 ∈ bitTargets f.val) laneKey rs
  simp only [emitFree,freeSeed,a,b,freeRequests,List.map_append,List.map_flatMap]
  congr 1 <;> apply List.flatMap_congr <;> intro r _
  · rw [← source_axes f r.1,generatedSourceRequests,List.map_map,List.map_map]; rfl
  · rw [← target_axes f r.1,List.map_map,List.map_map]; rfl

theorem charged_once (k : ℕ) :
    copies (tally (walshQueryCount k),port (tally (Geom k).D,Iter.lineup (tally (walshShiftCount k)))) =
      (scheduledChargedRequests (scratchLabel k)).map key := by
  let ds := List.finRange (p k + 1)
  have hd : walshQueryCount k = ds.length := by simp [ds,queries_eq]
  rw [hd,copies_const,scheduledChargedRequests,scheduledChargedEntries,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  simp only [port,polyPush,Iter.lined,List.ofFn_eq_map,List.flatMap_map,List.map_flatMap,
    List.map_map,← List.flatMap_def]
  apply List.flatMap_congr
  intro b _
  simp only [Function.comp_def,line_eq,← charged_axes,axisWord,chargedCommonRequests,List.map_map,key,scratch_role]

def chargedList (k : ℕ) := walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
  (walshHalfLabels k)

theorem emitCharged_eq (k : ℕ) : emitCharged (chargedSeed k) =
    (chargedList k).flatMap fun _ => (scheduledChargedRequests (scratchLabel k)).map key := by
  unfold emitCharged chargedSeed
  dsimp only
  rw [charged_once,show chargedRectCount k = (chargedList k).length from rfl,copies_const]

theorem film_eq (k : ℕ) :
    emitCharged (chargedSeed k) ++ ((freeList k).map (freeSeed (scheduledFreeRoles k))).flatMap emitFree =
      (scheduledFilmRequests k).map key := by
  simp only [emitCharged_eq,scheduledFilmRequests,walshRectangleDescriptorFilm,walshRectangleSchedule,
    List.map_append,List.flatMap_append,List.flatMap_map,List.map_flatMap,emitFree_eq,
    scheduledDescriptorRequests,chargedList,freeList]
  rfl

theorem generate_eq (k : ℕ) : generate (seed k) = (scheduledOrderedRectangleRequests k).map key := by
  let ds := scheduledDescending (walshWindowDegree k)
  have hd := scheduledDescending_length (walshWindowDegree k)
  rw [scheduledOrderedRectangleRequests_eq,List.map_flatMap]
  simp only [generate,seed,filmSeed,← List.flatMap_def,film_eq]
  exact (congrArg (fun n => copies (tally n,(scheduledFilmRequests k).map key)) hd.symm).trans
    (copies_const ds _)

#print axioms generate_poly
#print axioms emitFree_eq
#print axioms emitCharged_eq
#print axioms generate_eq
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
