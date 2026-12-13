/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire
import AdaptiveNativeFlatMatrix
import AdaptiveNativeFlatIndex

/-!
# `Action.out` readback on the diagonal mask (source digit, before clock update)

The mask word matrix at selected digit `sel : Fin a.i.b` has entries
`bitWord (decide (h = j ∧ j = sel))`: the width-one word `[true]` (value `1`)
exactly at the selected diagonal entry `(sel, sel)`, and the width-one word
`[false]` (value `0`) at every other entry.  Every entry has length `1 ≤ w`
(hypothesis `hw : 1 ≤ a.i.w`), so the matrix is legal at shape `a.i` and its
`legalFactors` enumeration (length `a.i.b ^ 2`) decodes over the prime
`ZMod M` (`M = value a.p`) to the controlled diagonal mask
`fun j h => if h = j then (if j = sel then 1 else 0) else 0`
(`AdaptiveNativeClockWrap.matrixPairs`).

For an actual `Action a` whose factor list is exactly those legal factors,
the destination bank of `a.out` at word coordinate `t`, prefix `pr`, output
digit `h` and suffix `r` is therefore the *source* bank entry at the same
digit `h` when `h = sel`, and `0` otherwise: the diagonal mask is applied to
the source digits as they are before any clock update (no clock-advance
permutation is involved).  The factor list and decoded list have length
`a.i.b ^ 2`.  No hypothesis is made about `a.out`; `hw`, `hval` and `hfs`
concern only the inputs (width bound, prime modulus, factor list).
-/

open AdaptiveTape.NativeLabelWire
open AdaptiveTape.NativeFieldZmod
open AdaptiveTape.NativeTileInject

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue

noncomputable section

variable {M : ℕ} [Fact M.Prime]

/-- The width-one diagonal-mask word at the selected digit `sel`:
`[true]` on the selected diagonal entry, `[false]` elsewhere. -/
def maskWord {b : ℕ} (sel : Fin b) (j h : Fin b) : Word :=
  bitWord (decide (h = j ∧ j = sel))

/-- Every mask entry has length one. -/
theorem maskWord_length {b : ℕ} (sel : Fin b) (j h : Fin b) :
    (maskWord sel j h).length = 1 := by
  simp [maskWord, bitWord]

/-- The mask entries obey the width bound from `hw : 1 ≤ i.w`. -/
def maskWordBound {i : Shape} (sel : Fin i.b) (hw : 1 ≤ i.w) :
    ∀ j h, (maskWord sel j h).length ≤ i.w :=
  fun j h => by rw [maskWord_length]; exact hw

/-- The mask word read over `ZMod M` is `1` at the selected diagonal entry
and `0` elsewhere. -/
theorem wordValZ_maskWord {b : ℕ} (sel : Fin b) (j h : Fin b) :
    wordValZ M (maskWord sel j h)
      = if h = j ∧ j = sel then (1 : ZMod M) else 0 := by
  by_cases hc : h = j ∧ j = sel
  · rw [if_pos hc]
    have hd : decide (h = j ∧ j = sel) = true := by simp [hc]
    show ((value (maskWord sel j h) : ℕ) : ZMod M) = 1
    rw [maskWord, hd, value_bitWord_true]
    exact Nat.cast_one
  · rw [if_neg hc]
    have hd : decide (h = j ∧ j = sel) = false := by simp [hc]
    show ((value (maskWord sel j h) : ℕ) : ZMod M) = 0
    rw [maskWord, hd, value_bitWord_false]
    exact Nat.cast_zero

/-- Coefficient form of the mask: the controlled diagonal matrix with
`d j = if j = sel then 1 else 0`. -/
theorem wordValZ_maskWord_diag {b : ℕ} (sel : Fin b) (j h : Fin b) :
    wordValZ M (maskWord sel j h)
      = if h = j then (if j = sel then (1 : ZMod M) else 0) else 0 := by
  rw [wordValZ_maskWord]
  by_cases hj : h = j
  · by_cases hs : j = sel <;> simp [hj, hs]
  · simp [hj]

/-- Decoding depends only on the underlying factor values. -/
theorem decodedFactors_eq_of_map_val_eq_diag {i : Shape}
    {x y : List {f : Factor // legal i f}}
    (h : x.map Subtype.val = y.map Subtype.val) :
    decodedFactors (M := M) x = decodedFactors (M := M) y := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => simp at h
  | cons hf x ih =>
      cases y with
      | nil => simp at h
      | cons hg y =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨hval, htail⟩ := h
          have hdec : decodeFactor (M := M) hf = decodeFactor (M := M) hg := by
            obtain ⟨fv, fv1, fv2, hfv⟩ := hf
            obtain ⟨gv, gv1, gv2, hgv⟩ := hg
            simp only [] at hval
            subst hval
            rfl
          rw [decodedFactors_cons, decodedFactors_cons, hdec, ih htail]

/-- **Decoded mask factors.**  The decoded legal factors of the diagonal
mask word matrix are exactly the `matrixPairs` enumeration of the
controlled diagonal coefficients, of length `a.i.b ^ 2`. -/
theorem decodedFactors_diagMask {i : Shape} (sel : Fin i.b) (hw : 1 ≤ i.w) :
    decodedFactors (M := M)
        (legalFactors (maskWord sel) (maskWordBound sel hw))
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j h => if h = j then (if j = sel then (1 : ZMod M) else 0) else 0)
    ∧ (decodedFactors (M := M)
        (legalFactors (maskWord sel) (maskWordBound sel hw))).length = i.b ^ 2 := by
  refine ⟨?_, decodedFactors_legalFactors_length _ _⟩
  rw [decodedFactors_legalFactors]
  congr 1
  funext j h
  exact wordValZ_maskWord_diag sel j h

/-- **Length `b ^ 2` of the mask action's factors.** -/
theorem Action.fs_length_diagMask (a : Action) (sel : Fin a.i.b) (hw : 1 ≤ a.i.w)
    (hfs : a.fs = (legalFactors (maskWord sel)
      (maskWordBound sel hw)).map Subtype.val) :
    a.fs.length = a.i.b ^ 2
      ∧ (decodedFactors (M := M) a.factors).length = a.i.b ^ 2 := by
  have hlen : a.fs.length = a.i.b ^ 2 := by
    rw [hfs, List.length_map, legalFactors_length, pow_two]
  refine ⟨hlen, ?_⟩
  rw [decodedFactors_length]
  have hfac : a.factors.length = a.fs.length := by
    have h2 := congrArg List.length a.factors_map_val
    rwa [List.length_map] at h2
  rw [hfac, hlen]

/-- **Diagonal-mask readback of `Action.out` (on source digits, before any
clock update).**  For prime `M = value a.p`, width `1 ≤ a.i.w`, and
`a.fs` exactly the width-one diagonal-mask legal factors at the selected
digit `sel`, the destination bank of `a.out` over `ZMod M` at every word
coordinate `t < a.i.k` is the source bank at the same `(pr, h, r)` if
`h = sel`, and `0` otherwise. -/
theorem Action.dstBank_out_diagMask (a : Action) (sel : Fin a.i.b)
    (hw : 1 ≤ a.i.w) (hval : value a.p = M)
    (hfs : a.fs = (legalFactors (maskWord sel)
      (maskWordBound sel hw)).map Subtype.val)
    {t : ℕ} (ht : t < a.i.k) (pr : Fin a.i.P) (h : Fin a.i.b) (r : Fin a.i.S) :
    @dstBank M a.i.P a.i.b a.i.S a.out t pr h r
      = if h = sel then
          @srcBank M a.i.P a.i.b a.i.S a.src t pr h r
        else 0 := by
  have hdec : decodedFactors (M := M) a.factors
      = decodedFactors (M := M)
          (legalFactors (maskWord sel) (maskWordBound sel hw)) := by
    apply decodedFactors_eq_of_map_val_eq_diag
    rw [a.factors_map_val, hfs]
  have hbank := a.dstBank_out_eq_runPairs hval ht
  have hpt := congrFun (congrFun (congrFun hbank pr) h) r
  rw [hdec] at hpt
  rw [(decodedFactors_diagMask sel hw).1] at hpt
  rw [hpt, AdaptiveNativeClockWrap.runPairs_diagPairs_zero]
  by_cases hh : h = sel
  · subst hh
    simp
  · simp [hh]

#print axioms maskWord_length
#print axioms wordValZ_maskWord_diag
#print axioms decodedFactors_diagMask
#print axioms Action.fs_length_diagMask
#print axioms Action.dstBank_out_diagMask

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
