/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictOrder
import AdaptiveWalshAstraPredictCandidates

/-! Build the compact free seed by recovering labels from physical ordinal
rulers and scanning the generated alphabet once per cut digit. The proof
is polymorphic in the role order; in particular it handles both the original
`Finset.toList` and a uniform, label-major runtime order. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.LinearAlgebra.FiniteFourier Digits Tests VisitSplice WalshGeneratedPhysical
open private row addDigit stretch from AdaptiveWalshVisitRoles
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

abbrev RowCode := Label × Tally
abbrev Address := Chart × Tally
abbrev Setup := (Tally × Letters) × List RowCode

def address (k : ℕ) : Address :=
  (chart (2 * walshHalfLabels k) (walshAlphabetExponent k),tally (walshShiftCount k))

def code (x : Address × Tally) : RowCode :=
  (decode (x.1.1,(Staff.quot (x.2,x.1.2)).1),x.2)

theorem code_poly : Poly code := by
  have n : Poly (fun x : Address × Tally => (Staff.quot (x.2,x.1.2)).1) := by fun_prop
  exact (((Easy.fst.poly.compose Easy.fst.poly).pair n).compose decode_poly).pair Easy.snd.poly

def codes := polyPush code

theorem codes_poly : Poly codes := Poly.push default [] code_poly

def encoded {k : ℕ} (r : Lane k) : RowCode := (encode r.1,laneKey r)

theorem code_eq {k : ℕ} (r : Lane k) : code (address k,laneKey r) = encoded r := by
  have h : (role r.1 r.2).val / walshShiftCount k = (label k r.1).val := by
    rw [role_val,mul_comm,add_comm,Nat.add_mul_div_left _ _ (by have := r.2.isLt; omega),
      Nat.div_eq_of_lt r.2.isLt,zero_add]
  apply Prod.ext
  · simp only [code,address,laneKey,Staff.quot_r,h,encoded]
    exact decode_eq r.1
  · rfl

theorem codes_eq {k : ℕ} (rs : List (Lane k)) :
    codes (address k,rs.map laneKey) = rs.map encoded := by
  simp only [codes,polyPush,List.map_map,Function.comp_def,code_eq]

def gate (s : Bool) (x : Frame × RowCode) :=
  bif accepts s (x.1,x.2.1) then [x.2.2] else []

theorem gate_poly (s : Bool) : Poly (gate s) :=
  Poly.choose ((Easy.fst.poly.pair (Easy.snd.poly.compose Easy.fst.poly)).compose (accepts_poly s))
    (by fun_prop) (Easy.const []).poly

def collect (s : Bool) (x : Frame × List RowCode) := (polyPush (gate s) x).flatten

theorem collect_poly (s : Bool) : Poly (collect s) :=
  (Poly.push [] ([],[]) (gate_poly s)).compose Easy.flatten.poly

theorem collect_eq {k : ℕ} (s : Bool) (rs : List (Lane k)) (f : Rect k) :
    collect s (fixedFrame f,rs.map encoded) =
      (rs.filter (fun r => decide (if s then r.1 ∈ bitSources f.val else r.1 ∈ bitTargets f.val))).map laneKey := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have e := Bool.eq_iff_iff.mpr (show accepts s (fixedFrame f,encode r.1) = true ↔
        decide (if s then r.1 ∈ bitSources f.val else r.1 ∈ bitTargets f.val) = true by
      rw [decide_eq_true_eq]; exact accepts_fixed f r.1 s)
    have a : collect s (fixedFrame f,(r::rs).map encoded) =
        gate s (fixedFrame f,encoded r) ++ collect s (fixedFrame f,rs.map encoded) := by
      simp only [collect,polyPush,List.map_cons,List.flatten_cons]
    rw [a,ih,gate]
    simp only [encoded,e,List.filter_cons]
    cases decide (if s then r.1 ∈ bitSources f.val else r.1 ∈ bitTargets f.val) <;> simp

def make (x : Setup × Frame) : Free :=
  let r := rankPair (x.1.1,x.2)
  ((r.1,collect true (x.2,x.1.2)),(r.2,collect false (x.2,x.1.2)))

theorem make_poly : Poly make := by
  have ranks : Poly (fun x : Setup × Frame => rankPair (x.1.1,x.2)) :=
    ((Easy.fst.poly.compose Easy.fst.poly).pair Easy.snd.poly).compose rankPair_poly
  have gather (s : Bool) : Poly (fun x : Setup × Frame => collect s (x.2,x.1.2)) :=
    (Easy.snd.poly.pair (Easy.fst.poly.compose Easy.snd.poly)).compose (collect_poly s)
  exact (ranks.fstCompose.pair (gather true)).pair (ranks.sndCompose.pair (gather false))

def setup {k : ℕ} (rs : List (Lane k)) : Setup :=
  ((tally (Geom k).D,letterBank (walshAlphabetExponent k)), rs.map encoded)

theorem make_eq {k : ℕ} (rs : List (Lane k)) (f : Rect k) :
    make (setup rs,fixedFrame f) = freeSeed rs f := by
  simp only [make,setup,rankPair_fixed,collect_eq,freeSeed,srcRank,dstRank,Geom,Rank.Geo,
    Bool.false_eq_true,↓reduceIte]

def freeBank := polyPush make

theorem freeBank_poly : Poly freeBank := Poly.push default [] make_poly

theorem freeBank_eq {k : ℕ} (rs : List (Lane k)) :
    freeBank (setup rs,(freeList k).map fixedFrame) = (freeList k).map (freeSeed rs) := by
  simp only [freeBank,polyPush,List.map_map,Function.comp_def,make_eq]

def ordinalArg (k : ℕ) := (tally (labelWidth k),tally (walshShiftCount k),tally (walshShiftCount k))

theorem ordinal_eq (k : ℕ) : emitRoles (ordinalArg k) = (canonical k).map laneKey := by
  simp only [emitRoles,ordinalArg,canonical,List.product,List.map_flatMap,List.flatMap_map,
    polyPush,Iter.lined,List.ofFn_eq_map,List.map_map,← List.flatMap_def]
  apply List.flatMap_congr
  intro i _
  simp only [Function.comp_def,row,polyPush,Iter.lined,List.ofFn_eq_map,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [laneKey,role_val,Equiv.apply_symm_apply,addDigit,stretch]
  refine (recover_tally _).symm.trans (congrArg tally ?_)
  simp [List.map_const',List.length_flatten]

#print axioms freeBank_poly
#print axioms freeBank_eq
#print axioms ordinal_eq
#print axioms codes_eq
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
