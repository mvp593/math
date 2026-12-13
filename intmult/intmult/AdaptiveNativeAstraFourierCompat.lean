/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPair
import AdaptiveNativeThinEncode

/-! Linear-time reader for the root ThinEncode pair format. It is enough
that the reader agree on emitted words. Delimiters `00` and `01` mark
end of a word and end of a side respectively. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny.Pair
open OAI.Computability.IntegerMultiplication Code Bits
open AstraSolve Batch
set_option maxHeartbeats 1000000

def marked (x : E) : List Tag :=
  (x.map fun w => w.map (fun b => (true,b)) ++ [(false,false)]).flatten

theorem marked_cons (w : Word) (x : E) : marked (w::x) =
    w.map (fun b => (true,b)) ++ (false,false) :: marked x := by
  simp [marked]

theorem emit_marked (x : E) : emit (marked x ++ [(false,true)]) = encE x := by
  induction x with
  | nil => rfl
  | cons w x ih =>
    rw [marked_cons,encE_cons,← ih]
    simp only [emit,List.map_append,List.map_cons,List.map_map,List.flatten_append,
      List.flatten_cons,Function.comp_def,List.append_assoc,List.cons_append,escW]

theorem parse_pair (x y : E) : parse (encodePair (x,y)) =
    marked x ++ (false,true) :: (marked y ++ [(false,true)]) := by
  rw [encodePair_eq,← emit_marked,← emit_marked]
  have cat (a b : List Tag) : emit a ++ emit b = emit (a++b) := by simp [emit]
  rw [cat,parse_emit,List.append_assoc,List.singleton_append]

/-- First state is the left bank, second state the right bank. -/
def keep (side : Bool) (t : Tag) (s : Bool) : Bool × List Tag :=
  if t = (false,true) then (true,[]) else (s,if side = s then [t] else [])

theorem keep_word (side s : Bool) (w : Word) (l : List Tag) :
    (machine (keep side) (w.map (fun b => (true,b)) ++ l,s)).1 =
      (if side = s then w.map (fun b => (true,b)) else []) ++ (machine (keep side) (l,s)).1 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases h : side = s <;> simp [machine_cons,keep,h,ih]
    simpa [h] using ih

theorem keep_side (side s : Bool) (x : E) (l : List Tag) :
    (machine (keep side) (marked x ++ (false,true)::l,s)).1 =
      (if side = s then marked x else []) ++ (machine (keep side) (l,true)).1 := by
  induction x with
  | nil => simp [marked,machine_cons,keep]
  | cons w x ih =>
    rw [marked_cons,List.append_assoc,keep_word]
    by_cases h : side = s <;> simp [machine_cons,keep,h,ih]
    simpa [h] using ih

theorem accum_bits (w a : Word) (x : E) :
    (w.map (fun b => (true,b))).foldl push (a,x) = (w.reverse ++ a,x) := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
    change (w.map _).foldl push (b::a,x) = _
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem accum_words (x z : E) :
    (marked x).foldl push ([],z) = ([],(x.map List.reverse).reverse ++ z) := by
  induction x generalizing z with
  | nil => simp [marked]
  | cons w x ih =>
    rw [marked_cons,List.foldl_append,accum_bits,List.append_nil,List.foldl_cons]
    change (marked x).foldl push ([],w.reverse::z) = _
    rw [ih,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

def getSide (side : Bool) (w : Word) : E :=
  let xs := (machine (keep side) (parse w,false)).1
  (scan (xs,([],[]))).2.reverse.map List.reverse

theorem getSide_easy (side : Bool) : Easy (getSide side) := by
  have he : Easy (fun w => (machine (keep side) (parse w,false)).1) :=
    (Easy.machine (step := keep side) (parse_easy.pair (Easy.const false))).fstCompose
  exact ((((he.pair (Easy.const (([],[]) : State))).compose scan_easy).sndCompose).compose
    Easy.reverse).compose (Easy.mapping Easy.reverse)

def fastDecode (w : Word) := (getSide false w,getSide true w)

theorem fastDecode_easy : Easy fastDecode := (getSide_easy false).pair (getSide_easy true)

theorem fastDecode_left : Function.LeftInverse fastDecode encodePair := by
  rintro ⟨x,y⟩
  simp only [fastDecode,getSide,parse_pair,keep_side,machine_nil,ite_true,Bool.false_eq_true,
    Bool.true_eq_false,ite_false,List.nil_append,List.append_nil,scan,accum_words,List.reverse_reverse]
  simp

#print axioms fastDecode_easy
#print axioms fastDecode_left
end AdaptiveTape.NativeFourier.Wire.Skinny.Pair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
