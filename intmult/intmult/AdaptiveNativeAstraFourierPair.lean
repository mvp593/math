/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierCodec

/-! Pair codec with explicit ≤ 2·size bit width. This works for all
ragged inputs and both operations are `Easy`, including the inverse. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny.Pair
open OAI.Computability.IntegerMultiplication Code Bits
open AstraSolve
set_option maxHeartbeats 900000

def emit (xs : List Tag) : Word := (xs.map (fun t => [t.1,t.2])).flatten

def parser (b : Bool) : Option Bool → Option Bool × List Tag
  | none => (some b,[])
  | some x => (none,[(x,b)])

def parse (w : Word) := (machine parser (w,none)).1

theorem emit_easy : Easy emit :=
  (Easy.finite (fun t : Tag => [t.1,t.2])).mapping.compose Easy.flatten

theorem parse_easy : Easy parse :=
  (Easy.machine (step := parser) (Easy.identity.pair (Easy.const none))).fstCompose

theorem parse_emit (xs : List Tag) : parse (emit xs) = xs := by
  suffices he : machine parser (emit xs,none) = (xs,none) from congrArg Prod.fst he
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change machine parser (t.1 :: t.2 :: emit xs,none) = _
    simp only [machine_cons,parser,ih,List.nil_append,List.singleton_append]

def encodeE (x : E) := emit (tags x)
def decodeE (w : Word) := untag (parse w)

theorem encodeE_easy : Easy encodeE := tags_easy.compose emit_easy
theorem decodeE_easy : Easy decodeE := parse_easy.compose untag_easy

theorem decodeE_encodeE (x : E) : decodeE (encodeE x) = x := by
  rw [decodeE,encodeE,parse_emit,untag_tags]

theorem emit_length (xs : List Tag) : (emit xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change (t.1 :: t.2 :: emit xs).length = _
    simp only [List.length_cons,ih]; omega

theorem encodeE_size (x : E) : (encodeE x).length + 1 = size x := by
  rw [encodeE,emit_length]
  induction x with
  | nil => rfl
  | cons w x ih =>
    change 2 * (block w ++ tags x).length + 1 = _
    rw [List.length_append,block,List.length_cons,List.length_map,size_cons,size_word]
    omega

def encode (x : E × E) : Word := encodeE [encodeE x.1,encodeE x.2]
def decode (w : Word) : E × E :=
  (decodeE ((decodeE w).headD []),decodeE (Iter.pick [] (decodeE w,tally 1)))

theorem encode_easy : Easy encode := by
  have h := ((Easy.snd (X := E) (Y := E)).compose encodeE_easy).pair (Easy.const ([] : E))
  exact (((Easy.fst.compose encodeE_easy).pair (h.compose Easy.cons)).compose Easy.cons).compose encodeE_easy

theorem decode_easy : Easy decode :=
  ((decodeE_easy.compose (Iter.leader [])).compose decodeE_easy).pair
    ((((decodeE_easy.pair (Easy.const (tally 1))).compose (Iter.facile [])).compose decodeE_easy))

theorem left : Function.LeftInverse decode encode := by
  intro x
  rw [decode,encode,decodeE_encodeE]
  change (decodeE (encodeE x.1),decodeE (encodeE x.2)) = _
  rw [decodeE_encodeE,decodeE_encodeE]

theorem width (x : E × E) : (encode x).length ≤ 2 * size x := by
  have h := encodeE_size [encodeE x.1,encodeE x.2]
  simp only [size_cons,size_word,size_nil] at h
  rw [encode,size_prod,← encodeE_size,← encodeE_size]
  omega

#print axioms encode_easy
#print axioms decode_easy
#print axioms left
#print axioms width
end AdaptiveTape.NativeFourier.Wire.Skinny.Pair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
