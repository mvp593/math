/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.ReconstructionAccuracy
import IntegerFactoring.EliminationMinorBound
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.List.OfFn

namespace IntegerFactoring

open scoped BigOperators Matrix

/-- The rational matrix represented by a square list of integer equations. -/
def relationSquareMatrix (rows : List RelationEquation) : Matrix (Fin rows.length) (Fin rows.length) ℚ :=
  fun i j => (rows[i].1[j.val]?.getD 0 : Int)

def relationSquareRhs (rows : List RelationEquation) (i : Fin rows.length) : ℚ := rows[i].2

def rationalizeRelationPoint (point : ScaledRelationPoint) : List ℚ :=
  point.2.map fun (a : Int) => (a : ℚ) / (point.1 : ℚ)

def squareInputBits (rows : List RelationEquation) : Nat :=
  ((rows.flatMap augmentedCoefficients).map fun a => a.natAbs.size).foldr max 0

private theorem mem_le_foldr_max {b : Nat} {xs : List Nat} (h : b ∈ xs) :
    b ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact (ih h).trans (Nat.le_max_right ..)

/-- Bound the continued-fraction rounds directly from the selected integer minor. -/
def squareMinorReconstructionSlots (rows : List RelationEquation) : List Bool :=
  let width := rows.length
  let pivotBits := (width.size + squareInputBits rows) * width + 1
  List.replicate (width * (max (pivotBits + (width + 1).size) 0 + 2) + 1) true

theorem squareMinorReconstructionSlots_sufficient {rows : List RelationEquation} {point : ScaledRelationPoint}
    (hwidth : ∀ row ∈ rows, row.1.length = rows.length)
    (hsolve : solveRelationSystem rows.length rows [] = some point) :
    point.1.natAbs < 2 ^ (squareMinorReconstructionSlots rows).length := by
  have hcoeff (row : RelationEquation) (hr : row ∈ rows) (a : Int) (ha : a ∈ augmentedCoefficients row) :
      a.natAbs ≤ 2 ^ squareInputBits rows := by
    have hm : a.natAbs.size ∈ (rows.flatMap augmentedCoefficients).map (fun v => v.natAbs.size) :=
      List.mem_map.mpr ⟨a, List.mem_flatMap.mpr ⟨row, hr, ha⟩, rfl⟩
    exact (Nat.lt_size_self a.natAbs).le.trans (Nat.pow_le_pow_right (by decide) (mem_le_foldr_max hm))
  have hb := (solveRelationSystem_output_size (freeBits := 0) hwidth hcoeff (by simp) hsolve).1
  have hs : point.1.natAbs.size ≤ (squareMinorReconstructionSlots rows).length := by
    simpa only [squareMinorReconstructionSlots, List.length_replicate] using hb
  exact Nat.lt_of_lt_of_le (Nat.lt_size_self point.1.natAbs) (Nat.pow_le_pow_right (by decide) hs)

theorem ofFn_getD_of_length {α : Type*} (xs : List α) (default : α) {n : Nat} (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs[i.val]?.getD default) = xs := by
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

theorem rationalRelationDot_ofFn {n : Nat} (a : Fin n → Int) (x : Fin n → ℚ) :
    rationalRelationDot (List.ofFn a) (List.ofFn x) = ∑ i, (a i : ℚ) * x i := by
  induction n with
  | zero => simp [rationalRelationDot]
  | succ n ih =>
    simp only [List.ofFn_succ, rationalRelationDot, Fin.sum_univ_succ]
    rw [ih]

theorem relationSquareMatrix_mulVec_iff {rows : List RelationEquation} {x : Fin rows.length → ℚ}
    (hwidth : ∀ row ∈ rows, row.1.length = rows.length) :
    relationSquareMatrix rows *ᵥ x = relationSquareRhs rows ↔
      ∀ row ∈ rows, rationalRelationDot row.1 (List.ofFn x) = row.2 := by
  have hrow (i : Fin rows.length) : (relationSquareMatrix rows *ᵥ x) i =
      rationalRelationDot rows[i].1 (List.ofFn x) := by
    let coeffs := rows[i].1
    have hw : coeffs.length = rows.length := hwidth _ (List.getElem_mem i.isLt)
    have h := rationalRelationDot_ofFn (fun j : Fin rows.length => coeffs[j.val]?.getD 0) x
    rw [ofFn_getD_of_length coeffs 0 hw] at h
    exact h.symm
  constructor
  · intro h row hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hrow ⟨i, hi⟩).symm.trans (congrFun h ⟨i, hi⟩)
  · intro h
    funext i
    exact (hrow i).trans (h _ (List.getElem_mem i.isLt))

private theorem rationalRelationDot_div_scale (coeffs nums : List Int) (scale : Int) :
    rationalRelationDot coeffs (nums.map fun (a : Int) => (a : ℚ) / (scale : ℚ)) =
      (relationDot coeffs nums : ℚ) / (scale : ℚ) := by
  induction coeffs generalizing nums with
  | nil => simp [rationalRelationDot, relationDot]
  | cons a rest ih =>
    cases nums with
    | nil => simp [rationalRelationDot, relationDot]
    | cons n ns =>
      simp only [List.map_cons, rationalRelationDot, relationDot, ih,
        Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]

theorem rationalizeRelationPoint_satisfies {point : ScaledRelationPoint} {rows : List RelationEquation}
    (hscale : point.1 ≠ 0) (h : satisfiesEquations rows point.2 point.1) :
    ∀ row ∈ rows, rationalRelationDot row.1 (rationalizeRelationPoint point) = row.2 := by
  intro row hr
  have he : relationDot row.1 point.2 = row.2 * point.1 := Int.sub_eq_zero.mp (h row hr)
  have hscale' : (point.1 : ℚ) ≠ 0 := by exact_mod_cast hscale
  unfold rationalizeRelationPoint
  rw [rationalRelationDot_div_scale, he, Int.cast_mul, mul_div_cancel_right₀ _ hscale']

/-- A nonsingular square system has a solution in the executable solver.
Clearing the rational solution's denominators supplies the completeness witness. -/
theorem solveRelationSystem_of_square_det_ne_zero {rows : List RelationEquation}
    (hwidth : ∀ row ∈ rows, row.1.length = rows.length)
    (hdet : (relationSquareMatrix rows).det ≠ 0) (free : List Int) :
    ∃ point, solveRelationSystem rows.length rows free = some point := by
  let M := relationSquareMatrix rows
  let x := M⁻¹ *ᵥ relationSquareRhs rows
  have hx : M *ᵥ x = relationSquareRhs rows := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨hpos, hlen, hsol⟩ := clearRationalRelation (List.ofFn x) ((relationSquareMatrix_mulVec_iff hwidth).mp hx)
  have hne : Int.ofNat (commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))) ≠ 0 := by
    exact Int.ofNat_ne_zero.mpr hpos.ne'
  exact solveRelationSystem_complete free hne (hlen.trans List.length_ofFn) hsol

/-- Reading the solver's scaled values as rationals gives a solution of the
same square matrix, in the selected column order. -/
theorem solveRelationSystem_square_solution {rows : List RelationEquation} {free : List Int}
    {point : ScaledRelationPoint}
    (hwidth : ∀ row ∈ rows, row.1.length = rows.length)
    (hsolve : solveRelationSystem rows.length rows free = some point) :
    ∃ x : Fin rows.length → ℚ, rationalizeRelationPoint point = List.ofFn x ∧
      relationSquareMatrix rows *ᵥ x = relationSquareRhs rows := by
  obtain ⟨hscale, hlen, hs⟩ := solveRelationSystem_sound hsolve
  let ys := rationalizeRelationPoint point
  let x (i : Fin rows.length) : ℚ := ys[i.val]?.getD 0
  have hy : ys.length = rows.length := by simp [ys, rationalizeRelationPoint, hlen]
  have he : List.ofFn x = ys := ofFn_getD_of_length ys 0 hy
  refine ⟨x, he.symm, (relationSquareMatrix_mulVec_iff hwidth).mpr ?_⟩
  rw [he]
  exact rationalizeRelationPoint_satisfies hscale hs

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
