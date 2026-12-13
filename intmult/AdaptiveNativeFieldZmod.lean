/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeLiveFieldStep
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Exact `ZMod P` coordinate readback of the live field step / combine / stream

Upstream (`AdaptiveNativeLiveFieldStep`) proves the *natural-number* modular
readbacks `liveFieldStep_value`, `liveFieldCombine_value`,
`liveFieldStream_value`: every output coordinate word has
`value = ((acc + a*src) % P + (P - rect % P)) % P` (zero-padding missing
coordinates).  This file casts those exact identities into `ZMod P`, where
the `% P` wrappers disappear (`ZMod.natCast_mod`) and the `P - x % P` term
is `-x`, giving the paired field semantics

* step:    `out_i = acc_i + a * src_i`                       in `ZMod P`,
* combine: `out_i = acc_i + a * src_i - rect_i`              in `ZMod P`,
* stream:  the same identity at every stream ordinal `z` and coordinate `i`.

Here `P := value p` for the modulus word `p` (assumption `value p = P`,
`0 < P`); no primality is needed for these ring identities (for prime `P`,
`ZMod P` is the base field — the extension-coordinate semantics wanted by
the N0 paired field update).  The aligned forms assume
`acc.length = src.length = rect.length` and read coordinates directly
(`acc[i]`, `src[i]`, `rect[i]`, no padding); the padded forms (double
`getD []`, i.e. coordinate `0` when missing) hold without any length
hypothesis and are stated/proved first.
-/

namespace AdaptiveTape.NativeFieldZmod

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLiveFieldStep

noncomputable section

/-- A coordinate word read as an element of `ZMod P` via its value. -/
abbrev wordValZ (P : ℕ) (w : Word) : ZMod P := (value w : ZMod P)

private theorem cast_sub_mod {P : ℕ} (hP : 0 < P) (x : ℕ) :
    ((P - x % P : ℕ) : ZMod P) = -(x : ZMod P) := by
  rw [Nat.cast_sub (Nat.mod_lt x hP).le, ZMod.natCast_mod, ZMod.natCast_self]
  simp

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) (i : ℕ)
    (hi : i < l.length) : l[i]?.getD d = l[i]'hi := by
  rw [List.getElem?_eq_getElem]; rfl

/-! ## Padded (`getD []`) forms — no length hypotheses -/

/-- `liveFieldStep` over `ZMod P`, padded form:
`value(out i) = value(acc i) + value(a) * value(src i)` in `ZMod P`. -/
theorem liveFieldStep_zmod_pad {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (acc src : List Word) (i : ℕ)
    (hi : i < (liveFieldStep (p, a, acc, src)).length) :
    wordValZ P ((liveFieldStep (p, a, acc, src))[i]'hi)
      = wordValZ P (acc[i]?.getD []) + wordValZ P a * wordValZ P (src[i]?.getD []) := by
  have h := liveFieldStep_value (p, a, acc, src) (by rw [hpP]; exact hP) i hi
  have hc := congrArg (fun n : ℕ => (n : ZMod P)) h
  rw [hpP] at hc
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod] at hc
  exact hc

/-- `liveFieldCombine` over `ZMod P`, padded form:
`value(out i) = value(acc i) + value(a) * value(src i) - value(rect i)`. -/
theorem liveFieldCombine_zmod_pad {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (acc src rect : List Word) (i : ℕ)
    (hi : i < (liveFieldCombine (p, a, acc, src, rect)).length) :
    wordValZ P ((liveFieldCombine (p, a, acc, src, rect))[i]'hi)
      = wordValZ P (acc[i]?.getD []) + wordValZ P a * wordValZ P (src[i]?.getD [])
        - wordValZ P (rect[i]?.getD []) := by
  have h := liveFieldCombine_value (p, a, acc, src, rect) (by rw [hpP]; exact hP) i hi
  have hc := congrArg (fun n : ℕ => (n : ZMod P)) h
  rw [hpP] at hc
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod] at hc
  rw [cast_sub_mod hP] at hc
  rw [sub_eq_add_neg]
  exact hc

/-- `liveFieldStream` over `ZMod P`, padded form, at stream ordinal `z`,
coordinate `i`: same three-term field identity on the `z`-th records. -/
theorem liveFieldStream_zmod_pad {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (accs srcs rects : List (List Word)) (z i : ℕ)
    (hz : z < (liveFieldStream (p, a, accs, srcs, rects)).length)
    (hi : i < ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length) :
    wordValZ P (((liveFieldStream (p, a, accs, srcs, rects))[z]'hz)[i]'hi)
      = wordValZ P ((accs[z]?.getD [])[i]?.getD [])
        + wordValZ P a * wordValZ P ((srcs[z]?.getD [])[i]?.getD [])
        - wordValZ P ((rects[z]?.getD [])[i]?.getD []) := by
  have h := liveFieldStream_value (p, a, accs, srcs, rects) (by rw [hpP]; exact hP)
    (by exact trivial) z hz i hi
  have hc := congrArg (fun n : ℕ => (n : ZMod P)) h
  rw [hpP] at hc
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod] at hc
  rw [cast_sub_mod hP] at hc
  rw [sub_eq_add_neg]
  exact hc

/-! ## Aligned forms: `acc`/`src`/`rect` of equal length, direct coordinates -/

/-- **Aligned step readback over `ZMod P`.**  If `src.length = acc.length`
then at every `i < acc.length`,
`(value ((liveFieldStep (p,a,acc,src)) i) : ZMod P)
   = value(acc i) + value(a) * value(src i)`. -/
theorem liveFieldStep_zmod {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (acc src : List Word) (hlen : src.length = acc.length) (i : ℕ)
    (hiacc : i < acc.length)
    (hi : i < (liveFieldStep (p, a, acc, src)).length) :
    wordValZ P ((liveFieldStep (p, a, acc, src))[i]'hi)
      = wordValZ P (acc[i]'hiacc) + wordValZ P a
        * wordValZ P (src[i]'(hlen.symm ▸ hiacc)) := by
  have h := liveFieldStep_zmod_pad hP hpP a acc src i hi
  rwa [getD_eq_getElem acc [] i hiacc,
    getD_eq_getElem src [] i (hlen.symm ▸ hiacc)] at h

/-- **Aligned combine readback over `ZMod P`.**  If
`src.length = rect.length = acc.length` then at every `i < acc.length`,
`(value ((liveFieldCombine (p,a,acc,src,rect)) i) : ZMod P)
   = value(acc i) + value(a) * value(src i) - value(rect i)`
— the N0 paired field update `acc += a•src` followed by rectangle
subtraction, over the base field `ZMod P` (a field when `P` is prime). -/
theorem liveFieldCombine_zmod {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (acc src rect : List Word)
    (hlenS : src.length = acc.length) (hlenR : rect.length = acc.length) (i : ℕ)
    (hiacc : i < acc.length)
    (hi : i < (liveFieldCombine (p, a, acc, src, rect)).length) :
    wordValZ P ((liveFieldCombine (p, a, acc, src, rect))[i]'hi)
      = wordValZ P (acc[i]'hiacc) + wordValZ P a
          * wordValZ P (src[i]'(hlenS.symm ▸ hiacc))
        - wordValZ P (rect[i]'(hlenR.symm ▸ hiacc)) := by
  have h := liveFieldCombine_zmod_pad hP hpP a acc src rect i hi
  rwa [getD_eq_getElem acc [] i hiacc,
    getD_eq_getElem src [] i (hlenS.symm ▸ hiacc),
    getD_eq_getElem rect [] i (hlenR.symm ▸ hiacc)] at h

/-- Lengths of the aligned outputs (from upstream): output record length
`acc.length`, every output coordinate word of length `p.length`. -/
theorem liveFieldCombine_zmod_lengths (p a : Word) (acc src rect : List Word) :
    (liveFieldCombine (p, a, acc, src, rect)).length = acc.length ∧
      ∀ i (hi : i < (liveFieldCombine (p, a, acc, src, rect)).length),
        ((liveFieldCombine (p, a, acc, src, rect))[i]'hi).length = p.length :=
  liveFieldCombine_length (p, a, acc, src, rect)

theorem liveFieldStep_zmod_lengths (p a : Word) (acc src : List Word) :
    (liveFieldStep (p, a, acc, src)).length = acc.length ∧
      ∀ i (hi : i < (liveFieldStep (p, a, acc, src)).length),
        ((liveFieldStep (p, a, acc, src))[i]'hi).length = p.length :=
  liveFieldStep_length (p, a, acc, src)

/-! ## Stream lift: aligned streams, coordinate readback at every ordinal -/

/-- **Aligned stream readback over `ZMod P`.**  For aligned streams
(`srcs.length = rects.length = accs.length`, and the `z`-th records of
`srcs`/`rects` have the same length as the `z`-th record of `accs`), at
every record ordinal `z` and coordinate `i` of the output record,
`value(out z i) = value(accs z i) + value(a) * value(srcs z i)
                 - value(rects z i)` in `ZMod P`
(records/coordinate read with zero-pad `[]` outside their range, which
the aligned hypotheses make vacuous in range). -/
theorem liveFieldStream_zmod {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (accs srcs rects : List (List Word))
    (_hlenS : srcs.length = accs.length) (_hlenR : rects.length = accs.length)
    (_hrec : ∀ z : ℕ, (srcs[z]?.getD []).length = (accs[z]?.getD []).length ∧
      (rects[z]?.getD []).length = (accs[z]?.getD []).length)
    (z i : ℕ)
    (hz : z < (liveFieldStream (p, a, accs, srcs, rects)).length)
    (hi : i < ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length) :
    wordValZ P (((liveFieldStream (p, a, accs, srcs, rects))[z]'hz)[i]'hi)
      = wordValZ P ((accs[z]?.getD [])[i]?.getD [])
        + wordValZ P a * wordValZ P ((srcs[z]?.getD [])[i]?.getD [])
        - wordValZ P ((rects[z]?.getD [])[i]?.getD []) :=
  liveFieldStream_zmod_pad hP hpP a accs srcs rects z i hz hi

/-- Stream output length is the number of accumulator records. -/
theorem liveFieldStream_zmod_length (p a : Word)
    (accs srcs rects : List (List Word)) :
    (liveFieldStream (p, a, accs, srcs, rects)).length = accs.length :=
  liveFieldStream_length (p, a, accs, srcs, rects)

#print axioms liveFieldStep_zmod
#print axioms liveFieldCombine_zmod
#print axioms liveFieldStream_zmod

end

end AdaptiveTape.NativeFieldZmod
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
