/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLabelPack
import OAI.Computability.NearSquareRoot.InterchangeFar

/-! # Nested bit-word generation: all letters, then all far words (`Poly`)

Chapters 03 (§3 deterministic label generation, §5 packing) and 04 (§1
trace-by-construction finite loops) of `intmult-handoff/completion-proof`.

All parameters `k`, `h` vary; nothing is specialised.

## Letters

`lettersT (tally 2, tally k, tally (2^k))` is the `Poly` list of all
`LetterRectangles.Letter k`, in the exact `List.ofFn` order of the
equivalence `letterEquiv k : Fin (2^k) ≃ LetterRectangles.Letter k`
(defined here from `Digits.packEquiv 2 k`, big-endian: the `j`-th bit of
the letter at index `x` is the `j`-th base-2 digit of `x`).

Construction, as prescribed: one call to
`AdaptiveTape.StrokeMinor.LabelPack30.wordsT` on `(tally 2, tally k,
tally (2^k))` enumerates all `k`-digit base-2 tally words in
`packEquiv` order; mapping each tally digit `t` to `bitOf t`
(nonempty tally ↦ `true`, empty ↦ `false`, i.e. nonzero digit ↦ `true`)
gives the bit vectors `List.ofFn (letterEquiv k x)`.

## Far words (two nested `wordsT` calls plus index reads)

`farWordsT (tally h, tally k, tally (2^k), tally ((2^k)^h))` enumerates
all `FarRectangles.Word h k = Fin h → Letter k` in the exact `List.ofFn`
order of `wordEquiv h k : Fin ((2^k)^h) ≃ FarRectangles.Word h k`.

Construction: the first (inner) `wordsT (tally 2, tally k, tally (2^k))`
gives the letter tally words; the second (outer)
`wordsT (tally (2^k), tally h, tally ((2^k)^h))` gives, for every index
`I`, the list of `h` letter indices (`Fin (2^k)` digits, as tallies).
A `polyPush` over the outer words reads, at each position `j`, the
`tally`-indexed letter word from the inner list (`Code.Iter.pick`),
and maps its tallies through `bitOf`.  No masks or keys are used.

Namespace `AdaptiveTape.StrokeMinor.BitWords34`.  No downstream imports
beyond the canonical tally pack and rectangle definitions; no
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.BitWords34

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open AdaptiveTape.NativePrice
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.LabelPack30

/-! ## Nonempty tally ↦ `true` -/

/-- `false` on the empty tally, `true` on any nonempty tally. -/
def bitOf (t : Tally) : Bool :=
  match t with
  | [] => false
  | _ :: _ => true

theorem bitOf_poly : Poly bitOf := by
  have h := (Easy.listCase (X := Unit) (Y := Bool) false (Easy.const true)).poly
  have heq : bitOf =
      (List.casesOn (motive := fun _ : Tally => Bool) · false (fun _ _ => true)) := by
    funext t
    cases t <;> rfl
  rw [heq]
  exact h

theorem bitOf_tally (d : ℕ) : bitOf (tally d) = decide (d ≠ 0) := by
  cases d with
  | zero => rfl
  | succ d =>
    have h : tally (d + 1) = () :: tally d := rfl
    rw [h]
    rfl

/-- On a base-2 digit, `bitOf` is `decide (d = 1)`. -/
theorem bitOf_tally_two {d : ℕ} (hd : d < 2) :
    bitOf (tally d) = decide (d = 1) := by
  rw [bitOf_tally]
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-! ## The letter equivalence (`Fin (2^k) ≃ Letter k`) -/

/-- The index-to-letter equivalence: unpack `x : Fin (2^k)` into `k`
base-2 digits (`packEquiv.symm`, big-endian) and read digit `1` as
`true` (`finTwoEquiv`). -/
noncomputable def letterEquiv (k : ℕ) : Fin (2 ^ k) ≃ LetterRectangles.Letter k :=
  (Digits.packEquiv 2 k).symm.trans
    (Equiv.piCongrRight fun _ => finTwoEquiv)

/-- `Letter k ≃ Fin (2^k)`, the inverse direction. -/
noncomputable def letterEquivInv (k : ℕ) : LetterRectangles.Letter k ≃ Fin (2 ^ k) :=
  (letterEquiv k).symm

theorem letterEquiv_apply (k : ℕ) (x : Fin (2 ^ k)) (j : Fin k) :
    letterEquiv k x j =
      decide ((((Digits.packEquiv 2 k).symm x) j).val = 1) := by
  simp only [letterEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    finTwoEquiv, Equiv.coe_fn_mk]
  set a := ((Digits.packEquiv 2 k).symm x) j with ha
  have ha2 : a.val < 2 := a.isLt
  by_cases h : a.val = 1 <;> simp [h, Fin.ext_iff, beq_iff_eq]

/-- The bit-mapped tally word of `packEquiv 2 k` at `x` is exactly
`List.ofFn (letterEquiv k x)`. -/
theorem tallyWord_bits (k : ℕ) (x : Fin (2 ^ k)) :
    (List.ofFn fun j : Fin k =>
        tally (((Digits.packEquiv 2 k).symm x) j).val).map bitOf =
      List.ofFn (letterEquiv k x) := by
  rw [List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [bitOf_tally_two (((Digits.packEquiv 2 k).symm x) j).isLt, letterEquiv_apply]

/-! ## All letters: `lettersT` -/

/-- All `k`-bit letters as bit vectors, from
`wordsT (tally 2, tally k, tally (2^k))` by mapping nonzero tally
digits to `true`. Input `(tally 2, tally k, tally (2^k))`. -/
def lettersT (q : Tally × Tally × Tally) : List (List Bool) :=
  (wordsT q).map (fun t => t.map bitOf)

theorem lettersT_poly : Poly lettersT := by
  have hbits : Poly (fun l : List Tally => l.map bitOf) :=
    Poly.maps bitOf bitOf_poly
  have hmap : Poly (List.map (fun l : List Tally => l.map bitOf)) :=
    Poly.maps _ hbits
  exact wordsT_poly.compose hmap

/-- **Exact generation of all letters**, in `List.ofFn` order of
`letterEquiv`. -/
theorem lettersT_tally (k : ℕ) :
    lettersT (tally 2, tally k, tally (2 ^ k)) =
      List.ofFn fun x : Fin (2 ^ k) => List.ofFn (letterEquiv k x) := by
  unfold lettersT
  rw [wordsT_tally, List.map_ofFn]
  congr 1
  funext x
  exact tallyWord_bits k x

/-- There are exactly `2^k` letters. -/
theorem lettersT_length (k : ℕ) :
    (lettersT (tally 2, tally k, tally (2 ^ k))).length = 2 ^ k := by
  rw [lettersT_tally, List.length_ofFn]

/-- Entry readback: the `x`-th generated letter is `letterEquiv k x`. -/
theorem lettersT_getElem? (k : ℕ) (x : Fin (2 ^ k)) :
    (lettersT (tally 2, tally k, tally (2 ^ k)))[x.val]? =
      some (List.ofFn (letterEquiv k x)) := by
  rw [lettersT_tally]
  simp [x.isLt]

/-- The prescribed existence form: `Letter k ≃ Fin (2^k)` with the
generated list exactly `List.ofFn` of its inverse. -/
theorem letter_exists_equiv (k : ℕ) :
    ∃ e : LetterRectangles.Letter k ≃ Fin (2 ^ k),
      lettersT (tally 2, tally k, tally (2 ^ k)) =
        List.ofFn fun x : Fin (2 ^ k) => List.ofFn (e.symm x) := by
  refine ⟨letterEquivInv k, ?_⟩
  rw [lettersT_tally]
  rfl

/-! ## Index-read letter and one far word -/

/-- Read the letter at tally index `d` from the common letter-word
list and map its tallies to bits. -/
def readLetter (p : List (List Tally) × Tally) : List Bool :=
  (Iter.pick ([] : List Tally) p).map bitOf

theorem readLetter_poly : Poly readLetter := by
  have hpick : Poly (Iter.pick ([] : List Tally)) := (Iter.facile []).poly
  exact hpick.compose (Poly.maps bitOf bitOf_poly)

/-- The word of letters read from the common list at the tally indices
of the outer word. -/
def readWord (p : List (List Tally) × List Tally) : List (List Bool) :=
  p.2.map (fun d => readLetter (p.1, d))

theorem readWord_poly : Poly readWord := by
  have h : readWord = polyPush readLetter := rfl
  rw [h]
  exact Poly.push ([] : List (List Tally)) ([] : Tally) readLetter_poly

/-! ## The far-word equivalence (`Fin ((2^k)^h) ≃ Word h k`) -/

/-- Unpack `I : Fin ((2^k)^h)` into `h` letter indices (`packEquiv`
over `Fin (2^k)`) and then into letters (`letterEquiv`). -/
noncomputable def wordEquiv (h k : ℕ) : Fin ((2 ^ k) ^ h) ≃ FarRectangles.Word h k :=
  (Digits.packEquiv (2 ^ k) h).symm.trans
    (Equiv.piCongrRight fun _ => letterEquiv k)

/-- `Word h k ≃ Fin ((2^k)^h)`, the inverse direction. -/
noncomputable def wordEquivInv (h k : ℕ) : FarRectangles.Word h k ≃ Fin ((2 ^ k) ^ h) :=
  (wordEquiv h k).symm

theorem wordEquiv_apply (h k : ℕ) (I : Fin ((2 ^ k) ^ h)) (j : Fin h) :
    wordEquiv h k I j =
      letterEquiv k (((Digits.packEquiv (2 ^ k) h).symm I) j) := by
  simp [wordEquiv]

/-! ## All far words: `farWordsT` (nested `wordsT` + `Iter.pick`) -/

/-- One far word: read the letters of the common list at the tally
indices of a single outer word (itself a `polyPush` of `readLetter`). -/
def stepWord (p : List (List Tally) × List Tally) : List (List Bool) :=
  readWord p

theorem stepWord_poly : Poly stepWord := readWord_poly

/-- All far words as lists of bit-vector letters. Input
`(tally h, tally k, tally (2^k), tally ((2^k)^h))`: the inner
`wordsT (tally 2, k-tally, (2^k)-tally)` supplies the letter list, the
outer `wordsT ((2^k)-tally, h-tally, ((2^k)^h)-tally)` supplies the
letter indices, read back by `polyPush stepWord` over `Iter.pick`. -/
def farWordsT (q : Tally × Tally × Tally × Tally) :
    List (List (List Bool)) :=
  polyPush stepWord
    (wordsT (tally 2, q.2.1, q.2.2.1),
      wordsT (q.2.2.1, q.1, q.2.2.2))

theorem farWordsT_poly : Poly farWordsT := by
  have hinner : Poly (fun q : Tally × Tally × Tally × Tally =>
      wordsT (tally 2, q.2.1, q.2.2.1)) := by
    have hprep : Poly (fun q : Tally × Tally × Tally × Tally =>
        (tally 2, q.2.1, q.2.2.1)) := by fun_prop
    exact hprep.compose wordsT_poly
  have houter : Poly (fun q : Tally × Tally × Tally × Tally =>
      wordsT (q.2.2.1, q.1, q.2.2.2)) := by
    have hprep : Poly (fun q : Tally × Tally × Tally × Tally =>
        (q.2.2.1, q.1, q.2.2.2)) := by fun_prop
    exact hprep.compose wordsT_poly
  have hpair : Poly (fun q : Tally × Tally × Tally × Tally =>
      ((wordsT (tally 2, q.2.1, q.2.2.1) : List (List Tally)),
        wordsT (q.2.2.1, q.1, q.2.2.2))) := hinner.pair houter
  have hpush : Poly (polyPush stepWord) :=
    Poly.push ([] : List (List Tally)) ([] : List Tally) stepWord_poly
  exact hpair.compose hpush

/-- **Exact generation of all far words**, in `List.ofFn` order of
`wordEquiv`: two nested `wordsT` calls and `Iter.pick` index reads. -/
theorem farWordsT_tally (h k : ℕ) :
    farWordsT (tally h, tally k, tally (2 ^ k), tally ((2 ^ k) ^ h)) =
      List.ofFn fun I : Fin ((2 ^ k) ^ h) =>
        List.ofFn fun j : Fin h => List.ofFn (wordEquiv h k I j) := by
  have hread : ∀ d : Fin (2 ^ k),
      readLetter
        ((List.ofFn fun i : Fin (2 ^ k) =>
            List.ofFn fun t : Fin k =>
              tally (((Digits.packEquiv 2 k).symm i) t).val),
          tally d.val) =
        List.ofFn (letterEquiv k d) := by
    intro d
    unfold readLetter
    rw [Iter.entry]
    exact tallyWord_bits k d
  unfold farWordsT polyPush stepWord readWord
  rw [wordsT_tally (2 ^ k) h, wordsT_tally 2 k]
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  funext I
  congr 1
  funext j
  rw [hread (((Digits.packEquiv (2 ^ k) h).symm I) j), wordEquiv_apply]

/-- There are exactly `(2^k)^h` far words. -/
theorem farWordsT_length (h k : ℕ) :
    (farWordsT (tally h, tally k, tally (2 ^ k), tally ((2 ^ k) ^ h))).length =
      (2 ^ k) ^ h := by
  rw [farWordsT_tally, List.length_ofFn]

/-- Entry readback: the `I`-th generated far word is `wordEquiv h k I`. -/
theorem farWordsT_getElem? (h k : ℕ) (I : Fin ((2 ^ k) ^ h)) :
    (farWordsT (tally h, tally k, tally (2 ^ k), tally ((2 ^ k) ^ h)))[I.val]? =
      some (List.ofFn fun j : Fin h => List.ofFn (wordEquiv h k I j)) := by
  rw [farWordsT_tally]
  simp [I.isLt]

/-- The prescribed existence form: `Word h k ≃ Fin ((2^k)^h)` with the
generated list exactly `List.ofFn` of its inverse. -/
theorem word_exists_equiv (h k : ℕ) :
    ∃ e : FarRectangles.Word h k ≃ Fin ((2 ^ k) ^ h),
      farWordsT (tally h, tally k, tally (2 ^ k), tally ((2 ^ k) ^ h)) =
        List.ofFn fun I : Fin ((2 ^ k) ^ h) =>
          List.ofFn fun j : Fin h => List.ofFn (e.symm I j) := by
  refine ⟨wordEquivInv h k, ?_⟩
  rw [farWordsT_tally]
  rfl

/-! ## Main theorems, all parameters varying -/

/-- **Main (letters)**: `lettersT` is `Poly`, on
`(tally 2, tally k, tally (2^k))` it is exactly the `List.ofFn` list of
all letters under `Letter k ≃ Fin (2^k)`, in order. -/
theorem letters_generation_main (k : ℕ) :
    Poly lettersT ∧
    (lettersT (tally 2, tally k, tally (2 ^ k)) =
      List.ofFn fun x : Fin (2 ^ k) => List.ofFn (letterEquiv k x)) ∧
    (lettersT (tally 2, tally k, tally (2 ^ k))).length = 2 ^ k := by
  exact ⟨lettersT_poly, lettersT_tally k, lettersT_length k⟩

/-- **Main (far words)**: `farWordsT` is `Poly`, on
`(tally h, tally k, tally (2^k), tally ((2^k)^h))` it is exactly the
`List.ofFn` list of all far words under `Word h k ≃ Fin ((2^k)^h)`, in
order, built from two nested `wordsT` calls plus `Iter.pick` reads. -/
theorem farWords_generation_main (h k : ℕ) :
    Poly farWordsT ∧
    (farWordsT (tally h, tally k, tally (2 ^ k), tally ((2 ^ k) ^ h)) =
      List.ofFn fun I : Fin ((2 ^ k) ^ h) =>
        List.ofFn fun j : Fin h => List.ofFn (wordEquiv h k I j)) ∧
    (farWordsT (tally h, tally k, tally (2 ^ k),
      tally ((2 ^ k) ^ h))).length = (2 ^ k) ^ h := by
  exact ⟨farWordsT_poly, farWordsT_tally h k, farWordsT_length h k⟩

#print axioms bitOf_poly
#print axioms lettersT_poly
#print axioms lettersT_tally
#print axioms letter_exists_equiv
#print axioms readLetter_poly
#print axioms readWord_poly
#print axioms farWordsT_poly
#print axioms farWordsT_tally
#print axioms word_exists_equiv
#print axioms letters_generation_main
#print axioms farWords_generation_main

end AdaptiveTape.StrokeMinor.BitWords34
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
