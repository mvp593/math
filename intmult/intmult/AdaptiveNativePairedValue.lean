/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldZmod
import AdaptiveNativeDigitOrdinal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# `liveFieldStream (p, a, dst, aligned, [])` realises one `pairedUpdate`

Chapter 03 / N1 (`intmult-handoff/completion-proof/03-native-predictor-repair.md`):
a bank addressed by `(prefix, digit, suffix)` sits at flat ordinal
`(p * b + h) * S + r`, and one paired update sends destination digit `h2` to
`dst p h2 r + c * src p h1 r` at the same `(p, r)`, leaving every other digit
unchanged (`AdaptiveNativeDigitOrdinal.pairedUpdate`).

This file shows the live field stream with empty rectangle stream,
`liveFieldStream (p, a, dst, aligned, [])`, realises exactly that paired
update over `ZMod P` (`P = value p`), pointwise at every `(pr, h, r)` and
word coordinate `t : ℕ` (independent of `r`):

* records of `dst` / `src` / `aligned` are flat banks along
  `AdaptiveNativeDigitOrdinal.idx`, read with zero-padding (`getD []`) at
  an independent word coordinate `t`;
* the caller-supplied alignment hypothesis says the aligned record at the
  `h2` slot carries, at every coordinate `t`, the word of the *original*
  source list `src` on digit `h1` (same `(pr, r)`), and the aligned record
  at every other digit slot is empty — so at `h ≠ h2` the stream output is
  the old destination word, and at `h = h2` it is `dst + a * src`
  (the empty rectangle contributes `0`, via `liveFieldStream_zmod_pad`);
* the stream has `dst.length` records, each of length the corresponding
  `dst` record, and every output word has length `p.length`
  (via `liveFieldCombine_length`).

No tape / `BoundedTask` statement is made or needed here, and no aligned
list is constructed: alignment is a hypothesis on the supplied list.
-/

namespace AdaptiveNativePairedValue

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativeDigitOrdinal

variable {P Pd b S : ℕ}

/-! ## Banks along `idx`, read over `ZMod P` with zero-padding -/

/-- The destination bank at word coordinate `t : ℕ` (independent of the
suffix `r`): at `(pr, h, r)`, the `t`-th word of the record of `dst` at
flat ordinal `idx pr h r`, zero-padded, read over `ZMod P`. -/
def dstBank (dst : List (List Word)) (t : ℕ) : TBank Pd b S (ZMod P) :=
  fun pr h r => wordValZ P ((dst[(idx pr h r).val]?.getD [])[t]?.getD [])

/-- The source bank at word coordinate `t`, read from the *original*
source list `src` (distinct from the `aligned` list fed to the stream)
the same way. -/
def srcBank (src : List (List Word)) (t : ℕ) : TBank Pd b S (ZMod P) :=
  fun pr h r => wordValZ P ((src[(idx pr h r).val]?.getD [])[t]?.getD [])

/-- The aligned bank at word coordinate `t`: what the stream actually
reads as its source stream. -/
def alignedBank (aligned : List (List Word)) (t : ℕ) : TBank Pd b S (ZMod P) :=
  fun pr h r => wordValZ P ((aligned[(idx pr h r).val]?.getD [])[t]?.getD [])

/-- The empty word has value `0` over `ZMod P`. -/
theorem wordValZ_nil : wordValZ P ([] : Word) = 0 := by
  have h : value ([] : Word) = 0 := rfl
  simp [wordValZ, h]

/-- Zero-padding an empty list at any index gives the empty list. -/
theorem getD_nil {α : Type*} (n : ℕ) (d : α) :
    (([] : List α)[n]?.getD d) = d := by
  cases n <;> rfl

/-- An empty record contributes value `0` at every coordinate. -/
theorem wordValZ_empty_record (i : ℕ) :
    wordValZ P (([] : List Word)[i]?.getD []) = 0 := by
  rw [getD_nil]
  exact wordValZ_nil

/-! ## The `z`-th stream record is one `liveFieldCombine` -/

private theorem zipFair_length_paired {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X × List Y) : (zipFair x y l).length = l.1.length := by
  obtain ⟨aa, bb⟩ := l
  simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take, List.length_zip,
    List.length_append, List.length_replicate]
  omega

private theorem zipFair_get_paired {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (aa : List X) (bb : List Y) (i : ℕ) (hi : i < aa.length) :
    (zipFair x y (aa, bb))[i]'(by rw [zipFair_length_paired]; exact hi)
      = (aa[i]'hi, bb[i]?.getD y) := by
  by_cases hb : i < bb.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi,
      List.getElem_append_right, Nat.le_of_not_gt hb]

/-- The `z`-th record of `liveFieldStream (p, a, dst, aligned, [])` is
`liveFieldCombine` of the `z`-th destination record, the (zero-padded)
`z`-th aligned record, and the empty rectangle record. -/
theorem liveFieldStream_paired_get {p a : Word} {dst aligned : List (List Word)} {z : ℕ}
    (hz : z < (liveFieldStream (p, a, dst, aligned, [])).length) :
    (liveFieldStream (p, a, dst, aligned, []))[z]'hz
      = liveFieldCombine (p, a,
          dst[z]'(by
            have h1 : (liveFieldStream (p, a, dst, aligned, [])).length = dst.length :=
              liveFieldStream_length _
            exact h1 ▸ hz),
          aligned[z]?.getD [], ([] : List (List Word))[z]?.getD []) := by
  have hzacc : z < dst.length := by
    have h1 : (liveFieldStream (p, a, dst, aligned, [])).length = dst.length :=
      liveFieldStream_length _
    exact h1 ▸ hz
  have hlenI : (zipFair ([] : List Word) ([] : List Word) (dst, aligned)).length
      = dst.length := zipFair_length_paired _ _ _
  have hzI : z < (zipFair ([] : List Word) ([] : List Word) (dst, aligned)).length := by
    rw [hlenI]; exact hzacc
  have hlen2 : (liveFieldStream (p, a, dst, aligned, [])).length
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (dst, aligned), [])).length := by
    simp [liveFieldStream]
  have h1 : (liveFieldStream (p, a, dst, aligned, []))[z]'hz
      = (fun t => liveFieldCombine (p, a, t.1.1, t.1.2, t.2))
          ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
            (zipFair ([] : List Word) ([] : List Word) (dst, aligned), []))[z]'(hlen2 ▸ hz)) := by
    simp [liveFieldStream]
  rw [h1,
    zipFair_get_paired ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
      _ [] z hzI,
    zipFair_get_paired ([] : List Word) ([] : List Word) dst aligned z hzacc]

/-! ## Lengths: records and output words -/

/-- **Lengths of the paired stream.** The stream has `dst.length` records;
the `z`-th output record has the length of the `z`-th destination record;
every output word has length `p.length` (the modulus word length). -/
theorem liveFieldStream_paired_lengths (p a : Word) (dst aligned : List (List Word)) :
    (liveFieldStream (p, a, dst, aligned, [])).length = dst.length ∧
      ∀ z (hz : z < (liveFieldStream (p, a, dst, aligned, [])).length),
        ((liveFieldStream (p, a, dst, aligned, []))[z]'hz).length
          = (dst[z]'(by
              have h1 : (liveFieldStream (p, a, dst, aligned, [])).length = dst.length :=
                liveFieldStream_length _
              exact h1 ▸ hz)).length ∧
        ∀ i (hi : i < ((liveFieldStream (p, a, dst, aligned, []))[z]'hz).length),
          (((liveFieldStream (p, a, dst, aligned, []))[z]'hz)[i]'hi).length = p.length := by
  constructor
  · exact liveFieldStream_zmod_length p a dst aligned []
  · intro z hz
    have hzacc : z < dst.length := by
      have h1 : (liveFieldStream (p, a, dst, aligned, [])).length = dst.length :=
        liveFieldStream_length _
      exact h1 ▸ hz
    have hget := liveFieldStream_paired_get (p := p) (a := a) (dst := dst)
      (aligned := aligned) (z := z) hz
    have hcl := liveFieldCombine_length
      (p, a, dst[z]'hzacc, aligned[z]?.getD [], ([] : List (List Word))[z]?.getD [])
    constructor
    · rw [hget]; exact hcl.1
    · intro i hi
      have hi' : i < (liveFieldCombine (p, a, dst[z]'hzacc, aligned[z]?.getD [],
          ([] : List (List Word))[z]?.getD [])).length := hget ▸ hi
      have hlen := hcl.2 i hi'
      have hword : ((liveFieldStream (p, a, dst, aligned, []))[z]'hz)[i]'hi
          = (liveFieldCombine (p, a, dst[z]'hzacc, aligned[z]?.getD [],
              ([] : List (List Word))[z]?.getD []))[i]'hi' := by
        simp only [hget]
      rw [hword]; exact hlen

/-! ## Pointwise realisation of one paired update -/

/-- **The paired stream realises `pairedUpdate` pointwise over `ZMod P`.**

Fix a prime modulus `P = value p` (so `ZMod P` is the field), a scalar word
`a`, digits `h1 h2`, and record lists `dst` (destination), `src` (original
source) and `aligned` (the list actually fed to the stream as its source
stream), all flat along `idx`.  Assume the alignment hypothesis:

* at digit `h2`, the aligned record at `(pr, r)`, at every word coordinate
  `t : ℕ`, equals the *original* source word at `(pr, h1, r)`, coordinate
  `t` (`halign2`: `aligned[h2] = src[h1]`, `src` distinct from `aligned`);
* at every digit `h ≠ h2`, the aligned record is empty (`halign_other`).

Then for every `(pr, h, r)` and every word coordinate `t : ℕ` in range of
the output record at flat ordinal `idx pr h r`, the output word read over
`ZMod P` equals `pairedUpdate (srcBank src t) (dstBank dst t) h1 h2
(wordValZ P a) pr h r`: at `h = h2` it is `dst pr h2 r + a * src pr h1 r`
(at coordinate `t`), and at every other digit it is the old destination
word.  The rectangle stream is `[]`, contributing `0`. -/
theorem liveFieldStream_pairedUpdate_pointwise [Fact P.Prime] {p a : Word}
    (hP : 0 < P) (hpP : value p = P) {dst src aligned : List (List Word)}
    {h1 h2 : Fin b}
    (halign2 : ∀ (pr : Fin Pd) (r : Fin S) (t : ℕ),
      (aligned[(idx pr h2 r).val]?.getD [])[t]?.getD []
        = (src[(idx pr h1 r).val]?.getD [])[t]?.getD [])
    (halign_other : ∀ (pr : Fin Pd) (h : Fin b) (r : Fin S), h ≠ h2 →
      (aligned[(idx pr h r).val]?.getD []) = [])
    (pr : Fin Pd) (h : Fin b) (r : Fin S) (t : ℕ)
    (hz : (idx pr h r).val < (liveFieldStream (p, a, dst, aligned, [])).length)
    (ht : t < ((liveFieldStream (p, a, dst, aligned, []))[(idx pr h r).val]'hz).length) :
    wordValZ P
        (((liveFieldStream (p, a, dst, aligned, []))[(idx pr h r).val]'hz)[t]'ht)
      = pairedUpdate (srcBank (Pd := Pd) (b := b) (S := S) src t)
          (dstBank (Pd := Pd) (b := b) (S := S) dst t) h1 h2 (wordValZ P a) pr h r := by
  have hpad := liveFieldStream_zmod_pad hP hpP a dst aligned []
    (idx pr h r).val t hz ht
  have hrect : wordValZ P
      ((([] : List (List Word))[(idx pr h r).val]?.getD [])[t]?.getD []) = 0 := by
    rw [getD_nil, getD_nil]
    exact wordValZ_nil
  by_cases hh : h = h2
  · subst hh
    rw [halign2 pr r t, hrect] at hpad
    rw [hpad, pairedUpdate_at]
    simp [dstBank, srcBank]
  · have hempty := halign_other pr h r hh
    rw [hempty] at hpad
    have hsrc0 : wordValZ P (([] : List Word)[t]?.getD []) = 0 :=
      wordValZ_empty_record t
    rw [hsrc0, hrect] at hpad
    rw [hpad, pairedUpdate_of_ne _ _ _ _ _ _ _ _ hh]
    simp [dstBank]

/-- Flat form at destination digit `h2`: the output word at ordinal
`(idx pr h2 r).val`, word coordinate `t : ℕ` (independent of `r`), is the
flat paired-update value
`toFlat (pairedUpdate (srcBank src t) (dstBank dst t) h1 h2 c) (idx pr h2 r)`
with `src` the original source list, distinct from `aligned`. -/
theorem liveFieldStream_pairedUpdate_flat [Fact P.Prime] {p a : Word}
    (hP : 0 < P) (hpP : value p = P) {dst src aligned : List (List Word)}
    {h1 h2 : Fin b}
    (halign2 : ∀ (pr : Fin Pd) (r : Fin S) (t : ℕ),
      (aligned[(idx pr h2 r).val]?.getD [])[t]?.getD []
        = (src[(idx pr h1 r).val]?.getD [])[t]?.getD [])
    (halign_other : ∀ (pr : Fin Pd) (h : Fin b) (r : Fin S), h ≠ h2 →
      (aligned[(idx pr h r).val]?.getD []) = [])
    (pr : Fin Pd) (r : Fin S) (t : ℕ)
    (hz : (idx pr h2 r).val < (liveFieldStream (p, a, dst, aligned, [])).length)
    (ht : t < ((liveFieldStream (p, a, dst, aligned, []))[(idx pr h2 r).val]'hz).length) :
    wordValZ P
        (((liveFieldStream (p, a, dst, aligned, []))[(idx pr h2 r).val]'hz)[t]'ht)
      = toFlat (pairedUpdate (srcBank (Pd := Pd) (b := b) (S := S) src t)
          (dstBank (Pd := Pd) (b := b) (S := S) dst t) h1 h2 (wordValZ P a)) (idx pr h2 r) := by
  have hpt := liveFieldStream_pairedUpdate_pointwise hP hpP halign2 halign_other
    pr h2 r t hz ht
  rw [hpt, pairedUpdate_at, pairedUpdate_flat, toFlat_idx, toFlat_idx]

#print axioms liveFieldStream_paired_lengths
#print axioms liveFieldStream_paired_get
#print axioms liveFieldStream_pairedUpdate_pointwise
#print axioms liveFieldStream_pairedUpdate_flat

end AdaptiveNativePairedValue
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
