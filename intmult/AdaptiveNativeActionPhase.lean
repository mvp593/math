/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatIndex
import AdaptiveNativeFlatMatrix

/-!
# Exact `Action.out` joint phase (actual action, not abstract `runPairs`)

For an actual `Action a` at the joint clock×basis shape
`a.i = tileShape P c d S k w hb hpos` (radix `b = c * d`) whose factor list
is exactly `a.fs = (legalFactors (tileWordMatrix AW) …).map Subtype.val`
(prescribed basis words `AW i j' j` for old clock `i`, empty off the clock
advance), the destination bank of the *actual* output `a.out` at word
coordinate `t < a.i.k`, joint destination `(clockAdvance i, j')`, equals
`∑ j, wordValZ M (AW i j' j) * (srcBank a.src t) pr (jointIdx i j) r`:
the basis matrix prescribed for the **old** clock `i` acts while the clock
advances in the same tile (wrap `c-1 ↦ 0` stated separately).  The actual
factor list has length `(c * d) ^ 2`.

Proof route: `Action.dstBank_out_eq_runPairs` turns `a.out` into
`runPairs (srcBank a.src t) 0 (decodedFactors a.factors)`; the hypothesis
on `a.fs` identifies `decodedFactors a.factors` with
`decodedFactors (legalFactors (tileWordMatrix AW) …)` (decoding depends
only on the underlying factor values); then
`runPairs_decodedFactors_tileWordMatrix` evaluates the joint tile.
The main theorem is stated for `a := Action.mk (tileShape …) …`, i.e. with
`a.i` definitionally the joint shape.
-/

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod

noncomputable section

variable {M : ℕ} [Fact M.Prime]

/-- Decoding depends only on the underlying factor values: if two attached
legal-factor lists (at the same shape) have the same values, their decoded
pair lists agree. -/
theorem decodedFactors_eq_of_map_val_eq {i : Shape}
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

variable {c d P S k w : ℕ} [NeZero c]

/-- **Exact joint phase of `Action.out`.**  For the actual action
`a = Action.mk (tileShape P c d S k w hb hpos) …` whose factors are exactly
the values of `legalFactors (tileWordMatrix AW) …`, at every word coordinate
`t < k`, prefix `pr`, old clock `i`, basis output `j'` and suffix `r`: the
destination entry of `a.out` at joint destination `(clockAdvance i, j')`
is `∑ j, wordValZ M (AW i j' j) * src pr (jointIdx i j) r` with
`src = srcBank a.src t`.  The old clock selects `AW i` while the clock
advances `i ↦ clockAdvance i` in the same tile. -/
theorem Action.dstBank_out_jointPhase (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w)
    (prefix_pos : 0 < P) (p : Word) (hp : p.length ≤ w)
    (src : List (List Word)) (len : src.length = P * (c * d) * S)
    (bound : ∀ r ∈ src, NativeTileSizes.RecordBound k w r)
    (full : ∀ r ∈ src, r.length = k)
    (hfs : (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val
      = (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val)
    (valid : ∀ f ∈ (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val,
      legal (tileShape P c d S k w hb hpos) f)
    (hval : value p = M) {t : ℕ} (ht : t < k)
    (pr : Fin P) (i : Fin c) (j' : Fin d) (r : Fin S) :
    let a : Action := ⟨tileShape P c d S k w hb hpos, prefix_pos, p, hp,
      (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val,
      valid, src, len, bound, full⟩
    @dstBank M P (c * d) S a.out t pr
        (AdaptiveNativeTilePhase.jointIdx (AdaptiveNativeDigitOrdinal.clockAdvance i) j') r
      = ∑ j : Fin d, wordValZ M (AW i j' j)
          * (@srcBank M P (c * d) S src t pr
              (AdaptiveNativeTilePhase.jointIdx i j) r) := by
  intro a
  have hdec : decodedFactors (M := M) a.factors
      = decodedFactors (M := M)
          (legalFactors (i := tileShape P c d S k w hb hpos)
            (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)) := by
    apply decodedFactors_eq_of_map_val_eq
    rw [a.factors_map_val]
  have hbank := a.dstBank_out_eq_runPairs hval ht
  have hpt := congrFun (congrFun (congrFun hbank pr)
    (AdaptiveNativeTilePhase.jointIdx (AdaptiveNativeDigitOrdinal.clockAdvance i) j')) r
  rw [hdec] at hpt
  exact hpt.trans (runPairs_decodedFactors_tileWordMatrix (M := M) P hb hpos AW hAW _ pr i j' r)

/-- **Wrap form at old clock `c - 1`.**  At joint destination clock `0`
(the wrap `clockAdvance ⟨c-1, _⟩ = 0`), the actual `Action.out` entry is
given by the basis matrix `AW ⟨c-1, _⟩` prescribed for the last old clock,
acting on source entries at joint indices `(⟨c-1, _⟩, j)`. -/
theorem Action.dstBank_out_jointPhase_wrap (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w)
    (prefix_pos : 0 < P) (p : Word) (hp : p.length ≤ w)
    (src : List (List Word)) (len : src.length = P * (c * d) * S)
    (bound : ∀ r ∈ src, NativeTileSizes.RecordBound k w r)
    (full : ∀ r ∈ src, r.length = k)
    (valid : ∀ f ∈ (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val,
      legal (tileShape P c d S k w hb hpos) f)
    (hval : value p = M) {t : ℕ} (ht : t < k)
    (pr : Fin P) (j' : Fin d) (r : Fin S) :
    let a : Action := ⟨tileShape P c d S k w hb hpos, prefix_pos, p, hp,
      (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val,
      valid, src, len, bound, full⟩
    @dstBank M P (c * d) S a.out t pr
        (AdaptiveNativeTilePhase.jointIdx (0 : Fin c) j') r
      = ∑ j : Fin d,
          wordValZ M (AW ⟨c - 1, by have hc := NeZero.pos c; omega⟩ j' j)
          * (@srcBank M P (c * d) S src t pr
              (AdaptiveNativeTilePhase.jointIdx
                ⟨c - 1, by have hc := NeZero.pos c; omega⟩ j) r) := by
  intro a
  have hlast : AdaptiveNativeDigitOrdinal.clockAdvance
        (⟨c - 1, by have hc := NeZero.pos c; omega⟩ : Fin c) = 0 :=
    AdaptiveNativeDigitOrdinal.clockAdvance_last (NeZero.pos c)
  have h := Action.dstBank_out_jointPhase hb hpos AW hAW prefix_pos p hp src len
    bound full rfl valid hval ht pr ⟨c - 1, by have hc := NeZero.pos c; omega⟩ j' r
  rw [hlast] at h
  exact h

/-- **Length `b²`.**  For any actual action `a` with `a.i` the joint shape
and `a.fs` the values of `legalFactors (tileWordMatrix AW) …`, `a.fs.length`
and the decoded pair list length are exactly `(c * d) ^ 2`. -/
theorem Action.fs_length_joint (hb : 0 < c * d) (hpos : 0 < S)
    (AW : Fin c → Fin d → Fin d → Word)
    (hAW : ∀ i j' j, (AW i j' j).length ≤ w)
    (a : Action) (hi : a.i = tileShape P c d S k w hb hpos)
    (hfs : a.fs = (legalFactors (i := tileShape P c d S k w hb hpos)
        (tileWordMatrix AW) (tileWordMatrix_length_le AW hAW)).map Subtype.val) :
    a.fs.length = (c * d) ^ 2 ∧
      (decodedFactors (M := M) a.factors).length = (c * d) ^ 2 := by
  have hlen : a.fs.length = (c * d) ^ 2 := by
    rw [hfs, List.length_map, legalFactors_length, pow_two]
  refine ⟨hlen, ?_⟩
  rw [decodedFactors_length]
  have hfac : a.factors.length = a.fs.length := by
    have h2 := congrArg List.length a.factors_map_val
    rwa [List.length_map] at h2
  rw [hfac, hlen]

#print axioms decodedFactors_eq_of_map_val_eq
#print axioms Action.dstBank_out_jointPhase
#print axioms Action.dstBank_out_jointPhase_wrap
#print axioms Action.fs_length_joint

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
