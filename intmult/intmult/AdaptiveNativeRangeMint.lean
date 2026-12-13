/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree
import AdaptiveNativeMintMask

/-!
# Poly generation of the range-mask factors

Generalising `AdaptiveNativeMintMask` from a single selected digit to a
half-open digit interval `[lo, hi)`: from the compact input
`(tally b, tally lo, tally hi)` alone, the width-one range-mask matrix
`rangeMaskWord lo hi` (the diagonal mask restricted to `lo ≤ i < hi`,
cf. the `clockTest id right lo hi` token of the pencil formula,
03 §2) is generated as lists of words by nested `polyPush` maps over
the checked `rowSchedule`, and `mintMatrixFactors_poly` then mints
exactly `rangeFactors`, the packed legal factors of `rangeMaskWord`.
-/

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.NativeTileInject

noncomputable section

/-- The width-one range-mask word at digits `i, j : Fin b`: `[true]`
(value `1`) exactly on the diagonal entries with `lo ≤ i < hi`, and
`[false]` (value `0`) elsewhere. -/
def rangeMaskWord {b : ℕ} (lo hi : ℕ) (i j : Fin b) : Word :=
  if i = j ∧ lo ≤ i.val ∧ i.val < hi then [true] else [false]

/-- Every range-mask entry has length one. -/
theorem rangeMaskWord_length {b : ℕ} (lo hi : ℕ) (i j : Fin b) :
    (rangeMaskWord lo hi i j).length = 1 := by
  unfold rangeMaskWord
  split <;> simp

/-- The range-mask entries obey the width bound from `hw : 1 ≤ i.w`. -/
def rangeMaskWordBound {i : Shape} (lo hi : ℕ) (hw : 1 ≤ i.w) :
    ∀ j h : Fin i.b, (rangeMaskWord lo hi j h).length ≤ i.w :=
  fun j h => by rw [rangeMaskWord_length]; exact hw

theorem rangeMaskWord_eq_bitWord {b : ℕ} (lo hi : ℕ) (i j : Fin b) :
    rangeMaskWord lo hi i j =
      bitWord (decide (i = j ∧ lo ≤ i.val ∧ i.val < hi)) := by
  unfold rangeMaskWord bitWord
  by_cases hc : i = j ∧ lo ≤ i.val ∧ i.val < hi
  · obtain ⟨rfl, h1, h2⟩ := hc
    simp [h1, h2]
  · simp [hc]

/-- One range-mask entry from `((tally b, tally lo, tally hi),
(tally i, tally j))`: the width-one word `[true]` iff
`j = i ∧ lo ≤ i ∧ i < hi` (by tally lengths). -/
def rangeEntryWord (q : (Tally × Tally × Tally) × (Tally × Tally)) : Word :=
  bitWord ((decide (q.2.2.length = q.2.1.length)) &&
    ((!(decide (q.2.1.length < q.1.2.1.length))) &&
      (decide (q.2.1.length < q.1.2.2.length))))

theorem rangeEntryWord_poly : Poly rangeEntryWord := by
  have hand : Poly (fun p : Bool × Bool => p.1 && p.2) :=
    (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly
  have eEq : Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
      decide (q.2.2.length = q.2.1.length)) :=
    (show Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
        (q.2.2, q.2.1)) from by fun_prop).compose Iter.linked.poly
  have eGe : Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
      !(decide (q.2.1.length < q.1.2.1.length))) :=
    ((show Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
        (q.2.1, q.1.2.1)) from by fun_prop).compose Iter.small_easy.poly).compose
      Iter.negate.poly
  have eLt : Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
      decide (q.2.1.length < q.1.2.2.length)) :=
    (show Poly (fun q : (Tally × Tally × Tally) × (Tally × Tally) =>
        (q.2.1, q.1.2.2)) from by fun_prop).compose Iter.small_easy.poly
  exact ((eEq.pair ((eGe.pair eLt).compose hand)).compose hand).compose
    bitWord_easy.poly

/-- One range-mask entry with the row tally carried in the context. -/
def rangeEntryOf (p : (((Tally × Tally × Tally) × Tally) × Tally)) : Word :=
  rangeEntryWord (p.1.1, (p.1.2, p.2))

theorem rangeEntryOf_poly : Poly rangeEntryOf :=
  (show Poly (fun p : (((Tally × Tally × Tally) × Tally) × Tally) =>
      (p.1.1, (p.1.2, p.2))) from by fun_prop).compose rangeEntryWord_poly

/-- One entry, on tallies, is exactly `rangeMaskWord lo hi`. -/
theorem rangeEntryOf_tally {b : ℕ} (lo hi : ℕ) (i j : Fin b) :
    rangeEntryOf (((tally b, tally lo, tally hi), tally i.val), tally j.val) =
      rangeMaskWord lo hi i j := by
  unfold rangeEntryOf rangeEntryWord
  rw [rangeMaskWord_eq_bitWord]
  congr 1
  simp only [tally_length]
  apply Bool.eq_iff_iff.mpr
  simp only [Fin.ext_iff, Bool.and_eq_true, Bool.not_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨hji, hge, hlt⟩
    refine ⟨hji.symm, ?_, hlt⟩
    by_contra hcon
    have hfalse : decide (i.val < lo) = true := decide_eq_true (by omega)
    rw [hfalse] at hge
    simp at hge
  · rintro ⟨hij, hge, hlt⟩
    refine ⟨hij.symm, ?_, hlt⟩
    have hfalse : decide (i.val < lo) = false := by simp [hge, not_lt.mpr hge]
    rw [hfalse]
    rfl

/-- One range-mask row: entries over the output-digest schedule of
`tally b`. -/
def rangeRow (q : (Tally × Tally × Tally) × Tally) : List Word :=
  polyPush rangeEntryOf (q, rowSchedule q.1.1)

theorem rangeRow_poly : Poly rangeRow := by
  have hsched : Poly (fun q : (Tally × Tally × Tally) × Tally =>
      rowSchedule q.1.1) :=
    (show Poly (fun q : (Tally × Tally × Tally) × Tally => q.1.1)
      from by fun_prop).compose rowSchedule_poly
  have hprep : Poly (fun q : (Tally × Tally × Tally) × Tally =>
      (q, rowSchedule q.1.1)) :=
    Poly.identity.pair hsched
  have hpush : Poly (polyPush rangeEntryOf) :=
    Poly.push (((tally 0, tally 0, tally 0), tally 0)) (tally 0)
      rangeEntryOf_poly
  exact hprep.compose hpush

/-- The full range-mask matrix as lists of words, from
`(tally b, tally lo, tally hi)`. -/
def rangeMatrix (q : Tally × Tally × Tally) : List (List Word) :=
  polyPush rangeRow (q, rowSchedule q.1)

theorem rangeMatrix_poly : Poly rangeMatrix := by
  have hsched : Poly (fun q : Tally × Tally × Tally => rowSchedule q.1) :=
    (show Poly (fun q : Tally × Tally × Tally => q.1) from by fun_prop).compose
      rowSchedule_poly
  have hprep : Poly (fun q : Tally × Tally × Tally => (q, rowSchedule q.1)) :=
    Poly.identity.pair hsched
  have hpush : Poly (polyPush rangeRow) :=
    Poly.push (tally 0, tally 0, tally 0) (tally 0) rangeRow_poly
  exact hprep.compose hpush

/-- The minting generator of the range-mask factors. -/
def mintRangeFactors (q : Tally × Tally × Tally) : List Factor :=
  mintMatrixFactors (q.1, rangeMatrix q)

theorem mintRangeFactors_poly : Poly mintRangeFactors :=
  (Poly.fstCompose (f := fun q : Tally × Tally × Tally => q) Poly.identity).pair
    rangeMatrix_poly |>.compose mintMatrixFactors_poly

/-- The generated range-mask matrix is exactly `rangeMaskWord lo hi`
as lists. -/
theorem rangeMatrix_tally {b : ℕ} (lo hi : ℕ) :
    rangeMatrix (tally b, tally lo, tally hi) =
      List.ofFn (fun i : Fin b => List.ofFn (rangeMaskWord lo hi i)) := by
  have hsched : rowSchedule (tally b) =
      (List.finRange b).map (fun j : Fin b => tally j.val) := by
    rw [rowSchedule_tally, ← finRange_map_val b]
    simp only [List.map_map]
    rfl
  unfold rangeMatrix rangeRow polyPush
  rw [hsched, List.ofFn_eq_map]
  simp only [List.map_map, Function.comp_apply]
  congr 1
  funext i
  rw [hsched, List.ofFn_eq_map]
  simp only [polyPush, List.map_map, Function.comp_apply]
  congr 1
  funext j
  exact rangeEntryOf_tally lo hi i j

/-- The packed legal factors of the range-mask word matrix. -/
def rangeFactors {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b) (hS : 0 < S)
    (hw : 1 ≤ l.w) (lo hi : ℕ) : List Factor :=
  (legalFactors (i := diagShape l P b S hb hS) (rangeMaskWord lo hi)
    (rangeMaskWordBound (i := diagShape l P b S hb hS) lo hi hw)).map
      Subtype.val

/-- **The mint generates `rangeFactors` from
`(tally b, tally lo, tally hi)`.** -/
theorem mintRangeFactors_tally {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    mintRangeFactors (tally b, tally lo, tally hi) =
      rangeFactors P hb hS hw lo hi := by
  unfold mintRangeFactors rangeFactors
  rw [rangeMatrix_tally lo hi]
  exact mintMatrixFactors_eq_legalFactors (i := diagShape l P b S hb hS)
    (rangeMaskWord lo hi)
    (rangeMaskWordBound (i := diagShape l P b S hb hS) lo hi hw)

/-- **Poly generation of `rangeFactors` for the interval `[lo, hi)`.** -/
theorem rangeFactors_poly {l : Limits} (P : ℕ) {b S : ℕ} (hb : 0 < b)
    (hS : 0 < S) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    mintRangeFactors (tally b, tally lo, tally hi) =
      rangeFactors P hb hS hw lo hi ∧ Poly mintRangeFactors :=
  ⟨mintRangeFactors_tally P hb hS hw lo hi, mintRangeFactors_poly⟩

#print axioms rangeMaskWord_length
#print axioms rangeEntryWord_poly
#print axioms rangeEntryOf_tally
#print axioms rangeMatrix_tally
#print axioms mintRangeFactors_poly
#print axioms mintRangeFactors_tally
#print axioms rangeFactors_poly

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
