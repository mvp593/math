/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleRouting
import OAI.Computability.IntegerMultiplication.Bits.Word
import OAI.Computability.NearSquareRoot.BoundedProgram
import OAI.Computability.IntegerMultiplication.Code.Filter
import OAI.Computability.IntegerMultiplication.Code.Chunk
import OAI.Computability.IntegerMultiplication.Code.CodePolyBasic

/-! # Word-level endpoint selection for the charged Walsh wire

`AdaptiveWalshRectangleRouting` tests a rectangle against a label by a
`Finset`-level predicate (`walshChargedEndpointTest`). This module builds the
*tape-level* counterpart: an actual `Easy` transformation of the physical bit
rows that

* chunks the flat assignment word into one block of `b` bits per mask position,
* keeps exactly the blocks below a set mask bit (in mask order),
* and emits the selected blocks as the row's letter sequence.

`walshChargedEndpointSelect` is `Ribbon.read` on the paired `(mask bit, letter
block)` row, followed by `flatten`; both the block list and its flattening are
produced by genuine list primitives, not by a semantic wrapper. The main
correctness statement (`walshChargedEndpointSelect_test`) identifies the output
with `walshChargedEndpointTest` up to the single list/`Finset`
canonical enumeration order of the support, proved below. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-! ## Physical encodings of the support and the letters -/

/-- The support mask of a set of positions, written as its bit word: position
`i` is the bit at index `i` (least significant first). -/
def walshChargedSupportWord (L : ℕ) (S : Finset (Fin L)) : Word :=
  List.ofFn fun i : Fin L => decide (i ∈ S)

/-- The `b` bits of a binary letter, in bit order. -/
def walshChargedLetterWord {b : ℕ} (a : BitLetter b) : Word := List.ofFn a

theorem walshChargedLetterWord_inj {b : ℕ} {a a' : BitLetter b} :
    walshChargedLetterWord a = walshChargedLetterWord a' ↔ a = a' :=
  List.ofFn_inj

theorem walshChargedLetterWord_length {b : ℕ} (a : BitLetter b) :
    (walshChargedLetterWord a).length = b :=
  List.length_ofFn

/-- The paired physical row: each support position of the mask word carries the
letter block of the label at that position. -/
def walshChargedSupportPairs (L b : ℕ) (S : Finset (Fin L)) (v : BitLabel L b) :
    List (Bool × Word) :=
  List.ofFn fun i : Fin L => (decide (i ∈ S), walshChargedLetterWord (v i))

/-! ## The selector: keep the blocks below set mask bits -/

/-- Tape-level endpoint selection: keep the letter block of every pair whose
mask bit is set, in mask order. This is the `Ribbon.read` filter. -/
def walshChargedEndpointBlocksRead (p : List (Bool × Word)) : List Word :=
  Ribbon.read true p

/-- The flattened form of the selection: the physical assignment word produced
by the row. -/
def walshChargedEndpointSelect (p : List (Bool × Word)) : Word :=
  (walshChargedEndpointBlocksRead p).flatten

@[fun_prop] theorem walshChargedEndpointBlocksRead_easy :
    Easy walshChargedEndpointBlocksRead :=
  Ribbon.easyRead true (Easy.identity (X := List (Bool × Word)))

theorem walshChargedEndpointSelect_easy : Easy walshChargedEndpointSelect :=
  walshChargedEndpointBlocksRead_easy.compose (by fun_prop)

/-- `Ribbon.read` is exactly "filter by the key, then take the payloads". -/
theorem ribbon_read_eq {A B : Type*} [DecidableEq A] (a : A) (l : List (A × B)) :
    Ribbon.read a l = (l.filter fun q => q.1 = a).map fun q : A × B => q.2 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [Ribbon.read, List.map_cons, List.flatten_cons,
      show (List.map (Ribbon.keep a) t).flatten
          = (t.filter fun q => q.1 = a).map fun q : A × B => q.2 from ih]
    unfold Ribbon.keep
    by_cases h : x.1 = a <;> simp [h]

theorem walshChargedEndpointBlocksRead_spec (p : List (Bool × Word)) :
    walshChargedEndpointBlocksRead p = (p.filter fun q => q.1).map fun q : Bool × Word => q.2 := by
  unfold walshChargedEndpointBlocksRead
  rw [ribbon_read_eq]
  rw [show (fun q : Bool × Word => decide (q.1 = true)) = (fun q : Bool × Word => q.1) from
    funext fun q => by simp]

theorem walshChargedEndpointSelect_spec (p : List (Bool × Word)) :
    walshChargedEndpointSelect p = ((p.filter fun q => q.1).map fun q : Bool × Word => q.2).flatten := by
  unfold walshChargedEndpointSelect
  rw [walshChargedEndpointBlocksRead_spec]

/-- The selection is a polynomial-time tape task: it is a `Ribbon.read` of a
fixed key over the paired row, flattened. -/
theorem walshChargedEndpointSelect_bounded :
    ∃ C d : ℕ,
      let budget (p : List (Bool × Word)) := C * (size p + 1) ^ d
      BoundedTask budget (fun p => size p + budget p)
        (fun p => send p) (fun p => send (walshChargedEndpointSelect p)) := by
  obtain ⟨_, ⟨d, C, bound⟩, task⟩ := Easy.poly walshChargedEndpointSelect_easy
  exact ⟨C, d, BoundedTask.of_time (task.mono bound)⟩

/-! ## Chunking the flat assignment word into letter blocks -/

/-- Split the flat assignment bits into one block of `b` bits per mask
position. Sizes are supplied as a unary length column, so this is the genuine
`Piecework.segment` scan and not a re-read of the mask. -/
def walshChargedEndpointChunks (b : ℕ) (p : Word × Word) : List Word :=
  (Piecework.segment (fill (tally b) (ruler p.1)) p.2).1

theorem walshChargedEndpointChunks_easy (b : ℕ) :
    Easy (walshChargedEndpointChunks b) := by
  have h₁ : Easy (fun p : Word × Word => fill (tally b) (ruler p.1)) :=
    easy_fill (X := Tally) (Z := Word × Word) (tally b) (by fun_prop)
  have h₂ : Easy (fun p : Word × Word => p.2) := Easy.snd (X := Word) (Y := Word)
  exact (Piecework.easySegment (X := Bool) (Y := Word × Word) h₁ h₂).fstCompose

theorem tally_of_length (t : Tally) : tally t.length = t := by
  apply List.ext_getElem <;> simp

/-- A list of tally lengths is the constant tally column of its length. -/
theorem map_tally_length (b : ℕ) (blocks : List Word)
    (hw : ∀ w ∈ blocks, w.length = b) :
    blocks.map (tally ∘ List.length) = List.replicate blocks.length (tally b) := by
  induction blocks with
  | nil => rfl
  | cons w ws ih =>
    have hw' : w.length = b := hw w (by simp)
    have ih' := ih fun x hx => hw x (by simp [hx])
    rw [List.length_cons, List.map_cons, Function.comp_apply, hw', ih', List.replicate_succ]

/-- The chunker recovers exactly the block list it was given, provided the flat
word really is the concatenation of blocks of the declared width. -/
theorem walshChargedEndpointChunks_spec (b : ℕ) (p : Word × Word) (blocks : List Word)
    (hp : p.2 = blocks.flatten) (hw : ∀ w ∈ blocks, w.length = b)
    (hl : p.1.length = blocks.length) :
    walshChargedEndpointChunks b p = blocks := by
  have e : fill (tally b) (ruler p.1) = blocks.map (tally ∘ List.length) := by
    rw [fill_eq, show (ruler p.1).length = blocks.length from by simp [hl],
      ← map_tally_length b blocks hw]
  rw [walshChargedEndpointChunks, hp, e, Piecework.prescribed]

/-! ## Correctness against the `Finset`-level endpoint test -/

/-- Reading the paired row of a position-indexed function keeps exactly the
payloads of the set positions, in index order. -/
theorem filter_map_ofFn_pairs {L : ℕ} {A : Type} (f : Fin L → Bool) (g : Fin L → A) :
    ((List.ofFn fun i : Fin L => (f i, g i)).filter (fun q => q.1)).map
        (fun q => q.2) = ((List.finRange L).filter f).map g := by
  rw [List.ofFn_eq_map, List.filter_map, List.map_map]
  rfl

/-- The only input that is not a tape fact is the enumeration-order bridge
between "scan the mask word and keep the set positions" and the canonical
increasing enumeration of a `Finset` (`Finset.orderIsoOfFin`). It is a pure
list order statement about `List.finRange`, `List.filter` and `Finset.sort`; it
carries no Walsh data. -/
def WalshSupportEnumerationBridge : Prop :=
  ∀ (L : ℕ) (S : Finset (Fin L)),
    (List.finRange L).filter (fun i => decide (i ∈ S)) =
      List.ofFn fun k : Fin S.card => (S.orderIsoOfFin rfl k : Fin L)

theorem walshSupportEnumerationBridge : WalshSupportEnumerationBridge := by
  intro L S
  have lhs := (List.sortedLT_finRange L).pairwise.filter (fun i => decide (i ∈ S))
  have rhs : (List.ofFn fun k : Fin S.card => (S.orderIsoOfFin rfl k : Fin L)).Pairwise (· < ·) := by
    rw [List.ofFn_eq_map, List.pairwise_map]
    exact (List.sortedLT_finRange S.card).pairwise.imp
      (fun {_ _} h => (S.orderEmbOfFin (rfl : S.card = S.card)).strictMono h)
  apply lhs.eq_of_mem_iff rhs
  intro i
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro hi
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩,
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩
  · rintro ⟨j, rfl⟩
    exact (S.orderIsoOfFin rfl j).property

/-- **Endpoint correctness.** Reading the paired physical row keeps exactly the
blocks of the set positions, in support order; this block list is the letter
sequence of the rectangle precisely when `walshChargedEndpointTest` accepts the
label. So the tape-level selector decides the actual endpoint predicate. -/
theorem walshChargedEndpointSelect_test
    {L b t : ℕ} (R : ChargedRectangle L b t) (v : BitLabel L b) :
    walshChargedEndpointBlocksRead (walshChargedSupportPairs L b R.2.1.val v) =
        List.ofFn (fun k : Fin R.2.1.val.card =>
          walshChargedLetterWord (R.2.2 (R.2.1.val.orderIsoOfFin rfl k))) ↔
      walshChargedEndpointTest R v = true := by
  have hread : walshChargedEndpointBlocksRead (walshChargedSupportPairs L b R.2.1.val v) =
      List.ofFn (fun k : Fin R.2.1.val.card =>
        walshChargedLetterWord (v (R.2.1.val.orderIsoOfFin rfl k))) := by
    unfold walshChargedEndpointBlocksRead walshChargedSupportPairs
    rw [ribbon_read_eq]
    rw [show (fun q : Bool × Word => decide (q.1 = true)) = (fun q : Bool × Word => q.1) from
      funext fun q => by simp]
    rw [filter_map_ofFn_pairs, walshSupportEnumerationBridge L R.2.1.val, List.map_ofFn]
    rfl
  rw [hread, List.ofFn_inj, funext_iff, walshChargedEndpointTest, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq, walshChargedLetterWord_inj]
  constructor
  · intro h k
    exact (h k).symm
  · intro h k
    exact (h k).symm

/-- Word-level consequence: when the endpoint test accepts the label, the tape
selector emits exactly the rectangle's physical assignment word. -/
theorem walshChargedEndpointSelectWord_test
    {L b t : ℕ} (R : ChargedRectangle L b t) (v : BitLabel L b)
    (h : walshChargedEndpointTest R v = true) :
    walshChargedEndpointSelect (walshChargedSupportPairs L b R.2.1.val v) =
      (List.ofFn fun k : Fin R.2.1.val.card =>
        walshChargedLetterWord (R.2.2 (R.2.1.val.orderIsoOfFin rfl k))).flatten := by
  unfold walshChargedEndpointSelect
  rw [(walshChargedEndpointSelect_test R v).2 h]

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
