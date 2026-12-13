/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan
import AdaptiveNativeTileSizes

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Zeroing all bits of a block, keeping its exact shape

`zeros src` for `src : List (List Word)` (a digit block: records of words)
replaces every bit by `false`, preserving every record length and every
word length.  It is `Easy` (a linear scan), the pair `src + zeros src` is
`Easy`, serialization sizes are preserved at word, record and block level
(hence `size (src, zeros src) = 2 * size src + 1`), the flattened word
count is preserved, the value at every word index of the output is `0`,
and `RecordBound` (hence also `DigitBound`) is preserved.  This is the
scratch block needed by the tile loop.
-/

namespace AdaptiveTape.NativeTileClear

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeTileSizes

noncomputable section

/-- Zero one word, keeping its length: every bit becomes `false`. -/
def zeroWord (wd : Word) : Word :=
  wd.map (fun _ => false)

/-- Zero every word of a record, keeping the number of words. -/
def zerosRecord (r : List Word) : List Word :=
  r.map zeroWord

/-- Zero every bit of every word of every record, keeping the shape. -/
def zeros (src : List (List Word)) : List (List Word) :=
  src.map zerosRecord

/-! ## §1. Words -/

theorem zeroWord_eq (wd : Word) :
    zeroWord wd = List.replicate wd.length false := by
  induction wd with
  | nil => rfl
  | cons b bs ih => simp [zeroWord, List.replicate_succ, ih]

theorem zeroWord_length (wd : Word) : (zeroWord wd).length = wd.length := by
  simp [zeroWord]

theorem zeroWord_value (wd : Word) : value (zeroWord wd) = 0 := by
  rw [zeroWord_eq]
  simp

theorem zeroWord_size (wd : Word) : size (zeroWord wd) = size wd := by
  rw [size_word, size_word, zeroWord_length]

theorem zeroWord_easy : Easy zeroWord := by
  show Easy (fun wd : Word => wd.map (fun _ => false))
  exact Easy.identity.compose (Easy.const false).mapping

/-! ## §2. Records -/

theorem zerosRecord_length (r : List Word) :
    (zerosRecord r).length = r.length := by
  simp [zerosRecord]

theorem zerosRecord_size (r : List Word) : size (zerosRecord r) = size r := by
  induction r with
  | nil => simp [zerosRecord, size_nil]
  | cons wd r ih =>
    have h : zerosRecord (wd :: r) = zeroWord wd :: zerosRecord r := rfl
    rw [h, size_cons, size_cons, zeroWord_size, ih]

theorem zerosRecord_value_of_mem {r : List Word} {wd : Word}
    (hwd : wd ∈ zerosRecord r) : value wd = 0 := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hwd
  exact zeroWord_value w

/-- The word of a zeroed record at an arbitrary index is the zeroed
original word. -/
theorem zerosRecord_getElem? (r : List Word) (i : ℕ) :
    (zerosRecord r)[i]? = (r[i]?).map zeroWord := by
  simp [zerosRecord]

theorem zerosRecord_getElem (r : List Word) (i : ℕ) (hi : i < (zerosRecord r).length) :
    (zerosRecord r)[i]'hi = zeroWord (r[i]'(by rwa [zerosRecord_length] at hi)) := by
  simp [zerosRecord]

/-- The value at an arbitrary word index of a zeroed record is `0`. -/
theorem zerosRecord_word_value (r : List Word) (i : ℕ) (hi : i < (zerosRecord r).length) :
    value ((zerosRecord r)[i]'hi) = 0 := by
  rw [zerosRecord_getElem]
  exact zeroWord_value _

/-- Length of the word at an arbitrary index is preserved. -/
theorem zerosRecord_word_length (r : List Word) (i : ℕ) (hi : i < (zerosRecord r).length) :
    ((zerosRecord r)[i]'hi).length
      = (r[i]'(by rwa [zerosRecord_length] at hi)).length := by
  rw [zerosRecord_getElem, zeroWord_length]

theorem zerosRecord_easy : Easy zerosRecord := by
  show Easy (fun r : List Word => r.map zeroWord)
  exact Easy.identity.compose zeroWord_easy.mapping

/-! ## §3. Blocks (`src : List (List Word)`) -/

theorem zeros_length (src : List (List Word)) :
    (zeros src).length = src.length := by
  simp [zeros]

theorem zeros_size (src : List (List Word)) : size (zeros src) = size src := by
  induction src with
  | nil => simp [zeros, size_nil]
  | cons r src ih =>
    have h : zeros (r :: src) = zerosRecord r :: zeros src := rfl
    rw [h, size_cons, size_cons, zerosRecord_size, ih]

/-- Serialization of the pair: exactly twice the source plus the pair node. -/
theorem pair_size (src : List (List Word)) :
    size (src, zeros src) = 2 * size src + 1 := by
  rw [size_prod, zeros_size]
  ring

theorem zeros_getElem? (src : List (List Word)) (i : ℕ) :
    (zeros src)[i]? = (src[i]?).map zerosRecord := by
  simp [zeros]

/-- Length of the record at an arbitrary index is preserved. -/
theorem zeros_record_length (src : List (List Word)) (i : ℕ)
    (hi : i < (zeros src).length) :
    ((zeros src)[i]'hi).length
      = (src[i]'(by rwa [zeros_length] at hi)).length := by
  have h : (zeros src)[i]'hi
      = zerosRecord (src[i]'(by rwa [zeros_length] at hi)) := by
    simp [zeros]
  rw [h, zerosRecord_length]

/-- Every word of every record of `zeros src` has value `0` (membership form,
valid at arbitrary record/word positions). -/
theorem zeros_word_value_of_mem {src : List (List Word)} {wd : Word}
    (hwd : wd ∈ (zeros src).flatten) : value wd = 0 := by
  rw [List.mem_flatten] at hwd
  obtain ⟨r', hr', hwd⟩ := hwd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact zerosRecord_value_of_mem hwd

/-- Zero value and per-word length preservation at arbitrary record and
word indices (index form). -/
theorem zeros_word_value (src : List (List Word)) (i : ℕ)
    (hi : i < (zeros src).length) (j : ℕ)
    (hj : j < ((zeros src)[i]'hi).length) :
    value (((zeros src)[i]'hi)[j]'hj) = 0 := by
  have hmem : ((zeros src)[i]'hi)[j]'hj ∈ (zeros src).flatten :=
    List.mem_flatten.mpr ⟨(zeros src)[i]'hi, List.getElem_mem _, List.getElem_mem _⟩
  exact zeros_word_value_of_mem hmem

theorem zeros_word_length (src : List (List Word)) (i : ℕ)
    (hi : i < (zeros src).length) (j : ℕ)
    (hj : j < ((zeros src)[i]'hi).length) :
    (((zeros src)[i]'hi)[j]'hj).length
      = ((src[i]'(by rwa [zeros_length] at hi))[j]'(by
          rw [← zeros_record_length src i hi]; exact hj)).length := by
  have hi' : i < src.length := by rwa [zeros_length] at hi
  have hj' : j < (src[i]'hi').length := by
    rw [← zeros_record_length src i hi]; exact hj
  have hrec : (zeros src)[i]'hi = zerosRecord (src[i]'hi') := by simp [zeros]
  have hword : ((zeros src)[i]'hi)[j]'hj
      = (zerosRecord (src[i]'hi'))[j]'(by rwa [hrec] at hj) := by
    congr 1
  rw [hword, zerosRecord_word_length]

/-- The flattened word count is preserved. -/
theorem zeros_flatten_length (src : List (List Word)) :
    (zeros src).flatten.length = src.flatten.length := by
  induction src with
  | nil => rfl
  | cons r src ih =>
    have h : zeros (r :: src) = zerosRecord r :: zeros src := rfl
    rw [h]
    simp only [List.flatten_cons, List.length_append, zerosRecord_length, ih]

theorem zeros_easy : Easy zeros := by
  show Easy (fun src : List (List Word) => src.map zerosRecord)
  exact Easy.identity.compose zerosRecord_easy.mapping

/-- **Easy pair `src + zeros src`** (source kept once, as data, alongside
its zeroed shape). -/
theorem pair_zeros_easy : Easy (fun src : List (List Word) => (src, zeros src)) :=
  Easy.identity.pair zeros_easy

/-! ## §4. Bounds preserved -/

/-- `RecordBound k w` is preserved by zeroing a record. -/
theorem zerosRecord_recordBound {k w : ℕ} {r : List Word}
    (hr : RecordBound k w r) : RecordBound k w (zerosRecord r) := by
  refine ⟨?_, ?_⟩
  · rw [zerosRecord_length]; exact hr.1
  · intro wd hwd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hwd
    rw [zeroWord_length]
    exact hr.2 o ho

/-- Hence `DigitBound S k w` is preserved by zeroing a whole block. -/
theorem zeros_digitBound {S k w : ℕ} {src : List (List Word)}
    (hsrc : DigitBound S k w src) : DigitBound S k w (zeros src) := by
  refine ⟨?_, ?_⟩
  · rw [zeros_length]; exact hsrc.1
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact zerosRecord_recordBound (hsrc.2 r hr)

#print axioms zeroWord_value
#print axioms zerosRecord_word_value
#print axioms zeros_size
#print axioms pair_size
#print axioms zeros_flatten_length
#print axioms pair_zeros_easy
#print axioms zerosRecord_recordBound
#print axioms zeros_digitBound
#print axioms zeros_word_value
#print axioms zeros_word_length

end

end AdaptiveTape.NativeTileClear
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
