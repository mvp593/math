/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedEndpointTape
import OAI.Computability.IntegerMultiplication.Code.Pace

/-! Pair the live support mask with blocks read from the flat endpoint label. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- The physical mask/block pairing. Truncate the padded zip at the mask length. -/
def walshEndpointPairs (b : ℕ) (p : Word × Word) : List (Bool × Word) :=
  (cutLists (ruler p.1, zipSafe false [] (p.1, walshChargedEndpointChunks b p))).1

theorem walshEndpointPairs_easy (b : ℕ) : Easy (walshEndpointPairs b) := by
  have chunks := walshChargedEndpointChunks_easy b
  have zipped : Easy (fun p : Word × Word => zipSafe false [] (p.1, walshChargedEndpointChunks b p)) :=
    (Easy.pair Easy.fst chunks).compose (Easy.zipSafe false [])
  exact ((Easy.pair (Easy.ruler Easy.fst) zipped).compose (easy_cut Easy.identity)).fstCompose

theorem walshEndpointPairs_eq (b : ℕ) (p : Word × Word) (blocks : List Word)
    (hp : p.2 = blocks.flatten) (hw : ∀ w ∈ blocks, w.length = b)
    (hl : p.1.length = blocks.length) : walshEndpointPairs b p = p.1.zip blocks := by
  unfold walshEndpointPairs
  rw [walshChargedEndpointChunks_spec b p blocks hp hw hl]
  have hzip : (p.1 ++ List.replicate blocks.length false).zip
      (blocks ++ List.replicate p.1.length ([] : Word)) =
      p.1.zip blocks ++ (List.replicate blocks.length false).zip
        (List.replicate p.1.length ([] : Word)) := List.zip_append hl
  rw [cutLists, ruler_length, zipSafe, hzip]
  change (p.1.zip blocks ++ _).take p.1.length = _
  have hlen : (p.1.zip blocks).length = p.1.length := by simp [hl]
  rw [← hlen]
  exact List.take_append_length

/-- Chunk, pair and filter in one operation, starting from a flat label. -/
def walshEndpointScan (b : ℕ) (p : Word × Word) : List Word :=
  walshChargedEndpointBlocksRead (walshEndpointPairs b p)

theorem walshEndpointScan_easy (b : ℕ) : Easy (walshEndpointScan b) :=
  (walshEndpointPairs_easy b).compose walshChargedEndpointBlocksRead_easy

theorem walshEndpointScan_bounded (b : ℕ) :
    BoundedTask (fun p : Word × Word => size p) (fun p => size p + size p)
      (fun p => send p) (fun p => send (walshEndpointScan b p)) :=
  BoundedTask.of_time (walshEndpointScan_easy b)

/-- The scan starts from the support mask and the flat label, not a supplied
list of paired mask bits and label blocks. -/
theorem walshEndpointScan_test {L b t : ℕ} (R : ChargedRectangle L b t) (v : BitLabel L b) :
    walshEndpointScan b (walshChargedSupportWord L R.2.1.val,
      (List.ofFn fun i : Fin L => walshChargedLetterWord (v i)).flatten) =
        List.ofFn (fun k : Fin R.2.1.val.card =>
          walshChargedLetterWord (R.2.2 (R.2.1.val.orderIsoOfFin rfl k))) ↔
    walshChargedEndpointTest R v = true := by
  let blocks := List.ofFn fun i : Fin L => walshChargedLetterWord (v i)
  have hw : ∀ w ∈ blocks, w.length = b := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact walshChargedLetterWord_length _
  have hl : (walshChargedSupportWord L R.2.1.val).length = blocks.length := by
    simp [walshChargedSupportWord, blocks]
  unfold walshEndpointScan
  rw [walshEndpointPairs_eq b _ blocks rfl hw hl]
  change walshChargedEndpointBlocksRead
    ((walshChargedSupportWord L R.2.1.val).zip blocks) = _ ↔ _
  have eq : (walshChargedSupportWord L R.2.1.val).zip blocks =
      walshChargedSupportPairs L b R.2.1.val v := by
    simp [walshChargedSupportWord, walshChargedSupportPairs, blocks, List.ofFn_eq_map, List.zip_map']
  rw [eq]
  exact walshChargedEndpointSelect_test R v

/-- Equality of two words is checked by looking for mismatched bit pairs. The
opposite padding bits are trimmed off after the last bit of the first word. -/
def walshEqualLengthWordTest (p : Word × Word) : Bool :=
  (((cutLists (ruler p.1, zipSafe false true p)).1).filter
    (fun x => x.1 != x.2)).isEmpty

theorem walshEqualLengthWordTest_poly : Poly walshEqualLengthWordTest := by
  have zip : Easy (fun p : Word × Word => (cutLists (ruler p.1, zipSafe false true p)).1) :=
    ((Easy.pair (Easy.ruler Easy.fst) (Easy.zipSafe false true)).compose
      (easy_cut Easy.identity)).fstCompose
  have heq : (fun p : Bool × Bool => p.1 != p.2) =
      (fun p => bif p.1 then (bif p.2 then false else true) else p.2) := by
    funext p
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have mismatch : Poly (fun p : Bool × Bool => p.1 != p.2) := by rw [heq]; fun_prop
  have empty : Easy (fun l : List (Bool × Bool) => l.isEmpty) := by
    have eq (l : List (Bool × Bool)) : l.isEmpty =
        List.casesOn (motive := fun _ => Bool) l true (fun _ _ => false) := by cases l <;> rfl
    simp only [eq]
    apply Easy.listCase true (f := fun (_ : (Bool × Bool) × List (Bool × Bool)) => false)
    fun_prop
  exact (zip.poly.compose (Poly.filter _ mismatch)).compose empty.poly

theorem walshEqualLengthWordTest_correct (p : Word × Word) (h : p.1.length = p.2.length) :
    walshEqualLengthWordTest p = true ↔ p.1 = p.2 := by
  have hzip : (cutLists (ruler p.1, zipSafe false true p)).1 = p.1.zip p.2 := by
    rw [cutLists, ruler_length, zipSafe, List.zip_append h]
    have hlen : (p.1.zip p.2).length = p.1.length := by simp [h]
    rw [← hlen]
    exact List.take_append_length
  unfold walshEqualLengthWordTest
  rw [hzip]
  clear hzip
  rcases p with ⟨a, b⟩
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have hh : as.length = bs.length := by simpa using h
      have step := ih bs hh
      cases a <;> cases b <;> simp_all

end AdaptiveTape

#print axioms AdaptiveTape.walshEndpointScan_bounded
#print axioms AdaptiveTape.walshEndpointScan_test
#print axioms AdaptiveTape.walshEqualLengthWordTest_poly
#print axioms AdaptiveTape.walshEqualLengthWordTest_correct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
