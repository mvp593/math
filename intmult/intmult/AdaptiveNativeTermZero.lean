/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathSem

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

noncomputable section

/-- The zero accumulator with the same shape as `x`: every word replaced
by the empty word `[]`, preserving the number of records and the number
of words in each record. -/
def zeroLike : Buffer → Buffer :=
  fun x => x.map (fun r => r.map (fun _ => ([] : Word)))

/-- Initial term state for a tick sequence: the immutable source `x`
itself, paired with the zero accumulator `zeroLike x`. -/
def initTerms (x : Buffer) : Buffer × Buffer :=
  (x, zeroLike x)

theorem zeroLike_length (x : Buffer) : (zeroLike x).length = x.length := by
  simp [zeroLike]

theorem zeroLike_record_length (r : List Word) :
    (r.map (fun _ => ([] : Word))).length = r.length := by
  simp

/-- Membership form: every word of a zeroed record is `[]`. -/
theorem mem_zeroLike_record {r : List Word} {wd : Word}
    (hwd : wd ∈ r.map (fun _ => ([] : Word))) : wd = [] := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hwd
  rfl

/-- `Full` is preserved by `zeroLike`: record count and words-per-record
are unchanged, and every word is `[]` (length `0 ≤ w`). -/
theorem full_zeroLike {l : Limits} {x : Buffer} (hx : Full l x) :
    Full l (zeroLike x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zeroLike_length]; exact hx.len
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    refine ⟨?_, ?_⟩
    · rw [zeroLike_record_length, hx.full r hr]
    · intro wd hwd
      rw [mem_zeroLike_record hwd]
      simp
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    rw [zeroLike_record_length]
    exact hx.full r hr

/-- The word read from `zeroLike x` at any record/word coordinate is `[]`. -/
theorem zeroLike_word_getD (x : Buffer) (j t : ℕ) :
    (((zeroLike x)[j]?.getD [])[t]?.getD []) = ([] : Word) := by
  cases h : x[j]? with
  | none => simp [zeroLike, h]
  | some r =>
    have h2 : (zeroLike x)[j]? = some (r.map (fun _ => ([] : Word))) := by
      simp [zeroLike, h]
    rw [h2]
    simp only [Option.getD_some]
    cases ht : r[t]? with
    | none =>
      have : (r.map (fun _ => ([] : Word)))[t]? = none := by
        rw [List.getElem?_map, ht]
        rfl
      rw [this]; rfl
    | some w =>
      have : (r.map (fun _ => ([] : Word)))[t]? = some ([] : Word) := by
        rw [List.getElem?_map, ht]
        rfl
      rw [this]; rfl

/-- **Flat read of the zero accumulator is zero at every word coordinate
`t`** (no bound `t < l.k` needed). -/
theorem readFlat_zeroLike {n : ℕ} (M : ℕ) (x : Buffer) (hx : x.length = n)
    (t : ℕ) :
    readFlat M (zeroLike x) ((zeroLike_length x).trans hx) t = 0 := by
  funext j
  rw [readFlat_apply, zeroLike_word_getD]
  show ((value ([] : Word)) : ZMod M) = 0
  have h : value ([] : Word) = 0 := rfl
  rw [h]; simp

/-- Pointwise form: the flat read at record `j`, word `t`, is `0`. -/
theorem readFlat_zeroLike_apply {n : ℕ} (M : ℕ) (x : Buffer) (hx : x.length = n)
    (t : ℕ) (j : Fin n) :
    readFlat M (zeroLike x) ((zeroLike_length x).trans hx) t j = 0 := by
  rw [readFlat_apply, zeroLike_word_getD]
  show ((value ([] : Word)) : ZMod M) = 0
  have h : value ([] : Word) = 0 := rfl
  rw [h]; simp

/-- `zeroLike` is `Easy`: close under `List.map` twice from the constant
empty word. -/
theorem zeroLike_easy : Easy zeroLike := by
  have h1 : Easy (fun r : List Word => r.map (fun _ : Word => ([] : Word))) :=
    (Easy.const ([] : Word)).mapping
  exact h1.mapping

/-- `initTerms` is `Easy` (pair the identity with `zeroLike`). -/
theorem initTerms_easy : Easy initTerms :=
  Easy.identity.pair zeroLike_easy

/-- The source component of `initTerms` is the immutable input itself. -/
theorem initTerms_fst (x : Buffer) : (initTerms x).1 = x := rfl

/-- The accumulator component of `initTerms` is the zero accumulator. -/
theorem initTerms_snd (x : Buffer) : (initTerms x).2 = zeroLike x := rfl

/-- Both components of the initial term state are `Full` whenever the
source is. -/
theorem full_initTerms {l : Limits} {x : Buffer} (hx : Full l x) :
    Full l (initTerms x).1 ∧ Full l (initTerms x).2 :=
  ⟨hx, full_zeroLike hx⟩

/-- Flat read of the accumulator component of `initTerms` is zero at
every word coordinate `t`. -/
theorem readFlat_initTerms_snd {n : ℕ} (M : ℕ) (x : Buffer) (hx : x.length = n)
    (t : ℕ) :
    readFlat M (initTerms x).2 ((zeroLike_length x).trans hx) t
      = 0 :=
  readFlat_zeroLike M x hx t

#print axioms full_zeroLike
#print axioms readFlat_zeroLike
#print axioms readFlat_zeroLike_apply
#print axioms zeroLike_easy
#print axioms initTerms_easy
#print axioms full_initTerms
#print axioms readFlat_initTerms_snd

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
