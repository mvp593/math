/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import OAI.Computability.IntegerMultiplication.Code.Loop
import OAI.Computability.IntegerMultiplication.Code.Auto
import OAI.Computability.IntegerMultiplication.Code.List
import OAI.Computability.IntegerMultiplication.Carry.Shrink

/-! Self-delimited serialization of a paired extension datum
`AstraSolve.E × E` to one `Word`.

Encoding (per bit `b`: pair `[true,b]`; word terminator `[false,false]`;
datum terminator `[false,true]`):
`encE es = (es.map (fun w => esc w ++ [false,false])).flatten ++ [false,true]`,
`encPair (a,b) = encE a ++ encE b`.
The decoder is a left fold over bits; it is `Poly` (linear size bound via
`Poly.fold_left`), and the encoder is `Easy`. Roundtrip and a linear
encoded-size bound are proved. -/

namespace AdaptiveTape.NativeFourier.Batch
open OAI.Computability.IntegerMultiplication Code Bits
open AstraSolve

noncomputable section
set_option maxHeartbeats 1200000
variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n) (g : Generated p B.m)
variable (hp : 2 < p)

/-- Escape one word: each bit becomes `[true,b]`. -/
def escW (w : Word) : Word := (w.map fun b => [true, b]).flatten

theorem escW_length (w : Word) : (escW w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ((true :: b :: escW w).length) = _
    simp only [List.length_cons, ih]; omega

theorem escW_cons (b : Bool) (w : Word) :
    escW (b :: w) = [true, b] ++ escW w := rfl

/-- Escape one extension datum (`List Word`) with terminators. -/
def encE (es : E) : Word :=
  (es.map fun w => escW w ++ [false, false]).flatten ++ [false, true]

theorem encE_nil : encE [] = [false, true] := rfl

theorem encE_cons (w : Word) (es : E) :
    encE (w :: es) = (escW w ++ [false, false]) ++ encE es := by
  simp [encE, List.flatten_cons, List.append_assoc]

/-- Paired datum to one word. -/
def encodePair (x : E × E) : Word := encE x.1 ++ encE x.2

theorem encodePair_eq (a b : E) : encodePair (a, b) = encE a ++ encE b := rfl

theorem encE_length_le (es : E) : (encE es).length ≤ 2 * size es + 2 := by
  induction es with
  | nil => simp [encE]
  | cons w es ih =>
    rw [encE_cons, List.length_append, List.length_append, escW_length]
    simp only [size_cons, size_word, List.length_cons, List.length_nil]
    have hw : w.length ≤ size w := by rw [size_word]; omega
    omega

theorem encodePair_size_le (x : E × E) :
    size (encodePair x) ≤ 10 * (size x + 1) := by
  obtain ⟨a, b⟩ := x
  have ha := encE_length_le a
  have hb := encE_length_le b
  rw [encodePair_eq, size_word, List.length_append, size_prod]
  dsimp only []
  omega

/-! ## Encoder is Easy -/

theorem escW_easy : Easy escW :=
  ((Easy.finite (fun b : Bool => [true, b])).mapping).compose Easy.flatten

theorem encE_easy : Easy encE := by
  have hblock : Easy (fun w : Word => escW w ++ [false, false]) :=
    (escW_easy.pair (Easy.const [false, false])).compose Easy.append
  have hflat : Easy (fun es : E => (es.map fun w => escW w ++ [false, false]).flatten) :=
    hblock.mapping.compose Easy.flatten
  exact (hflat.pair (Easy.const [false, true])).compose Easy.append

theorem encodePair_easy : Easy encodePair :=
  ((Easy.fst.compose encE_easy).pair (Easy.snd.compose encE_easy)).compose Easy.append

/-! ## Decoder: a bit fold -/

/-- `(mode, curRev, doneCurRev, done1Rev, done2Rev, inSecond)`.
Modes: marker `(false,false)`, after-`true` `(true,false)`,
after-`false` `(false,true)`. -/
abbrev EncState := (Bool × Bool) × Word × List Word × List Word × List Word × Bool

def dstep (q : EncState × Bool) : EncState :=
  match q with
  | (((m1, m2), cur, dc, d1, d2, sec), b) =>
    if m1 then
      ((false, false), b :: cur, dc, d1, d2, sec)
    else if m2 then
      if b then
        if sec then
          ((false, false), [], [], d1, dc, true)
        else
          ((false, false), [], [], dc, d1, true)
      else
        ((false, false), [], cur.reverse :: dc, d1, d2, sec)
    else if b then
      ((true, false), cur, dc, d1, d2, sec)
    else
      ((false, true), cur, dc, d1, d2, sec)

def foldStep (s : EncState) (b : Bool) : EncState := dstep (s, b)

def encInit : EncState := ((false, false), [], [], [], [], false)

def decodePair (w : Word) : E × E :=
  let st := w.foldl foldStep encInit
  (st.2.2.2.1.reverse, st.2.2.2.2.1.reverse)

/-- One fold step grows the state by a bounded amount. -/
theorem dstep_size_le (st : EncState) (b : Bool) :
    size (dstep (st, b)) ≤ size st + 10 := by
  obtain ⟨⟨m1, m2⟩, cur, dc, d1, d2, sec⟩ := st
  cases m1 <;> cases m2 <;> cases b <;> cases sec <;>
    simp [dstep, size_prod, size_cons, size_word, size_nil] <;> omega

theorem foldStep_size_le (s : EncState) (l : Word) :
    size (l.foldl foldStep s) ≤ size s + 10 * l.length + 10 := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    have h := dstep_size_le s b
    have hi := ih (s := foldStep s b)
    rw [List.foldl_cons]
    simp only [List.length_cons] at *
    have h2 : foldStep s b = dstep (s, b) := rfl
    rw [h2] at hi ⊢
    omega

theorem dstep_easy : Easy dstep := by
  have e : dstep = fun q : EncState × Bool =>
      bif q.1.1.1 then ((false, false), q.2 :: q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2)
      else bif q.1.1.2 then
        bif q.2 then
          bif q.1.2.2.2.2.2 then ((false, false), [], [], q.1.2.2.2.1, q.1.2.2.1, true)
          else ((false, false), [], [], q.1.2.2.1, q.1.2.2.2.1, true)
        else ((false, false), [], q.1.2.1.reverse :: q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2)
      else bif q.2 then ((true, false), q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2)
      else ((false, true), q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2) := by
    funext ⟨⟨m, cur, dc, d1, d2, sec⟩, b⟩
    obtain ⟨m1, m2⟩ := m
    cases m1 <;> cases m2 <;> cases b <;> cases sec <;> rfl
  rw [e]
  apply OAI.Computability.IntegerMultiplication.Carry.condition
  · fun_prop
  · first | fun_prop | exact Easy.cons.comp (by fun_prop)
  · apply OAI.Computability.IntegerMultiplication.Carry.condition _ _ _ (by fun_prop)
    · apply OAI.Computability.IntegerMultiplication.Carry.condition _ _ _ (by fun_prop)
      · apply OAI.Computability.IntegerMultiplication.Carry.condition _ _ _ (by fun_prop) <;> fun_prop
      · fun_prop
    · apply OAI.Computability.IntegerMultiplication.Carry.condition _ _ _ (by fun_prop) <;> fun_prop

theorem dstep_poly : Poly dstep := dstep_easy.poly

theorem decodePair_poly : Poly decodePair := by
  have hfold : Poly (fun i : Word × EncState => i.1.foldl foldStep i.2) := by
    apply Poly.fold_left (f := fun q : EncState × Bool => dstep q) dstep_poly 20 1
    rintro ⟨full, init⟩ l hl
    have hlen : l.length ≤ size full := by
      obtain ⟨t, ht⟩ := hl
      have h1 : l.length ≤ full.length := by
        have h := congrArg List.length ht
        simp only [List.length_append] at h
        omega
      have h2 : full.length ≤ size full := by rw [size_word]; omega
      omega
    have h2 := foldStep_size_le init l
    rw [pow_one]
    rw [show (fun x y => dstep (x, y)) = foldStep from rfl]
    have hprod : size (full, init) = size full + size init + 1 := rfl
    rw [hprod]
    dsimp only []
    omega
  have hpair : Poly (fun w : Word => (w, encInit)) := by fun_prop
  have hproj : Poly (fun st : EncState => (st.2.2.2.1.reverse, st.2.2.2.2.1.reverse)) := by
    fun_prop
  have h := (hpair.compose hfold).compose hproj
  exact h

/-! ## Roundtrip -/

theorem fold_escW (w : Word) (cur : Word) (dc d1 d2 : List Word) (sec : Bool) :
    (escW w).foldl foldStep ((false, false), cur, dc, d1, d2, sec) =
      ((false, false), w.reverse ++ cur, dc, d1, d2, sec) := by
  induction w generalizing cur with
  | nil => simp [escW]
  | cons b w ih =>
    rw [escW_cons, List.foldl_append]
    have h2 : ([true, b] : Word).foldl foldStep ((false, false), cur, dc, d1, d2, sec) =
        ((false, false), b :: cur, dc, d1, d2, sec) := by simp [foldStep, dstep]
    rw [h2, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem fold_wordBlock (w : Word) (dc d1 d2 : List Word) (sec : Bool) :
    (escW w ++ [false, false]).foldl foldStep ((false, false), [], dc, d1, d2, sec) =
      ((false, false), [], w :: dc, d1, d2, sec) := by
  rw [List.foldl_append, fold_escW]
  simp [foldStep, dstep]

theorem fold_encE_first (es : E) (dc d1 d2 : List Word) :
    (encE es).foldl foldStep ((false, false), [], dc, d1, d2, false) =
      ((false, false), [], [], es.reverse ++ dc, d1, true) := by
  induction es generalizing dc with
  | nil => simp [foldStep, dstep, encE]
  | cons w es ih =>
    rw [encE_cons, List.foldl_append, fold_wordBlock, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem fold_encE_second (es : E) (dc d1 d2 : List Word) :
    (encE es).foldl foldStep ((false, false), [], dc, d1, d2, true) =
      ((false, false), [], [], d1, es.reverse ++ dc, true) := by
  induction es generalizing dc with
  | nil => simp [foldStep, dstep, encE]
  | cons w es ih =>
    rw [encE_cons, List.foldl_append, fold_wordBlock, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem decode_encodePair (x : E × E) : decodePair (encodePair x) = x := by
  obtain ⟨a, b⟩ := x
  unfold decodePair encodePair encInit
  rw [List.foldl_append, fold_encE_first, fold_encE_second]
  simp [List.reverse_reverse]

#print axioms encodePair_easy
#print axioms decodePair_poly
#print axioms decode_encodePair
#print axioms encodePair_size_le
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
