/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMarking
import IntegerFactoring.ProjectedLogRows
import IntegerFactoring.AffineObservationAccuracy
import Mathlib.Data.List.OfFn

namespace IntegerFactoring

def candidateRootRefinementSlots (bits precision : Nat) : List Bool :=
  List.replicate (9905 * factoringHeight bits + (precision + 5)) true

def candidateLogSeriesTerms (bits precision : Nat) : Nat :=
  (10000 * factoringHeight bits + 3).size + (precision + 5)

def candidateLogWeightBits (bits precision : Nat) : Nat :=
  precision + 3 + (factoringDegree bits).size + (10000 * factoringHeight bits).size

/-- Evaluate the two logarithmic projections on the retained marks in solver order. -/
def candidateArchimedeanColumns (n : Nat) (fields : List Int × List Int) (marks : List RelationColumn)
    (precision : List Bool) (terms logBits weightBits : Nat) : Option (List (List Int)) := do
  let left ← factoringRefinedBrackets n fields.1 false precision
  let right ← factoringRefinedBrackets n fields.2 true precision
  projectedLogColumns marks left right terms logBits weightBits

theorem candidateArchimedeanColumns_shape {n : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {precision : List Bool} {terms logBits weightBits : Nat}
    {out : List (List Int)}
    (h : candidateArchimedeanColumns n fields marks precision terms logBits weightBits = some out) :
    out.length = marks.length ∧
      ∀ col ∈ out, col.length = 2 * (factoringDegree (factoringLog n) - 1) := by
  unfold candidateArchimedeanColumns at h
  obtain ⟨left, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨right, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hCount, hSize⟩ := projectedLogColumns_shape h
  refine ⟨hCount, fun col hcol => ?_⟩
  rw [hSize col hcol, factoringRefinedBrackets_length hl, factoringRefinedBrackets_length hr, Nat.two_mul]

def candidateLogSystemFromFamily (n : Nat) (fields : List Int × List Int)
    (marks : List RelationColumn) (family : AffineRelationFamily) (precision : List Bool)
    (terms logBits weightBits : Nat) : Option (AffineRelationFamily × List RelationEquation) := do
  let columns ← candidateArchimedeanColumns n fields marks precision terms logBits weightBits
  let rhs := List.replicate (2 * (factoringDegree (factoringLog n) - 1)) 0
  let rows ← projectedLogEquations columns rhs
  return (family, rows.map (restrictRelationEquation family))

theorem candidateLogSystemFromFamily_shape {n : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily} {precision : List Bool}
    {terms logBits weightBits : Nat} {out : AffineRelationFamily × List RelationEquation}
    (h : candidateLogSystemFromFamily n fields marks family precision terms logBits weightBits = some out) :
    out.1 = family ∧ out.2.length = 2 * (factoringDegree (factoringLog n) - 1) := by
  unfold candidateLogSystemFromFamily at h
  obtain ⟨columns, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  change some (family, rows.map (restrictRelationEquation family)) = some out at h
  cases Option.some.inj h
  refine ⟨rfl, ?_⟩
  have hlength := congrArg List.length (projectedLogEquations_shape hrows).2.1
  simpa only [List.length_map, List.length_replicate] using hlength

/-- Build the rounded logarithmic rows in the free coordinates of the exact
finite system. The finite particular solution supplies the new right-hand sides. -/
def candidateLogSystem (n target : Nat) (fields : List Int × List Int) (precision : List Bool)
    (terms logBits weightBits : Nat) : Option (AffineRelationFamily × List RelationEquation) := do
  let (marks, family) ← candidateFiniteFamily n target fields
  candidateLogSystemFromFamily n fields marks family precision terms logBits weightBits

theorem candidateLogSystem_of_columns {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily} {precision : List Bool}
    {terms logBits weightBits : Nat} {columns : List (List Int)}
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hc : candidateArchimedeanColumns n fields marks precision terms logBits weightBits = some columns) :
    ∃ rows, candidateLogSystem n target fields precision terms logBits weightBits = some (family, rows) ∧
      rows.length = 2 * (factoringDegree (factoringLog n) - 1) ∧
      ∀ row ∈ rows, row.1.length = family.2.2.length := by
  let count := 2 * (factoringDegree (factoringLog n) - 1)
  let rhs := List.replicate count (0 : Int)
  have hsize (c : List Int) (h : c ∈ columns) : c.length = rhs.length := by
    simpa only [rhs, List.length_replicate] using (candidateArchimedeanColumns_shape hc).2 c h
  have hcheck : columns.all (fun c => decide (c.length = rhs.length)) = true :=
    List.all_eq_true.mpr (fun c h => decide_eq_true (hsize c h))
  let rows := projectedLogEquations columns rhs
  have hrows : rows.isSome = true := by simp [rows, projectedLogEquations, hcheck]
  obtain ⟨rounded, hr⟩ := Option.isSome_iff_exists.mp hrows
  have hrounded := (projectedLogEquations_shape hr).2.1
  have hlength : rounded.length = count := by
    have h := congrArg List.length hrounded
    simpa only [List.length_map, rhs, List.length_replicate] using h
  refine ⟨rounded.map (restrictRelationEquation family), ?_, by simpa only [List.length_map] using hlength, ?_⟩
  · have hr' : projectedLogEquations columns (List.replicate (2 * (factoringDegree (factoringLog n) - 1)) 0) =
        some rounded := hr
    simp [candidateLogSystem, candidateLogSystemFromFamily, hf, hc, hr', Bind.bind, Option.bind, Pure.pure]
  · intro row hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [restrictRelationEquation]

/-- The solver row reads the given log coordinate across all marks and
restricts this integer equation to the actual affine family. -/
theorem candidateLogSystem_getElem? {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily} {precision : List Bool}
    {terms logBits weightBits : Nat} {columns : List (List Int)} {rows : List RelationEquation}
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hc : candidateArchimedeanColumns n fields marks precision terms logBits weightBits = some columns)
    (h : candidateLogSystem n target fields precision terms logBits weightBits = some (family, rows))
    (i : Nat) (hi : i < 2 * (factoringDegree (factoringLog n) - 1)) :
    rows[i]? = some (restrictRelationEquation family (columns.map (fun c => c[i]?.getD 0), 0)) := by
  let rhs := List.replicate (2 * (factoringDegree (factoringLog n) - 1)) (0 : Int)
  cases hr : projectedLogEquations columns rhs with
  | none =>
    dsimp only [rhs] at hr
    have hempty : candidateLogSystem n target fields precision terms logBits weightBits = none := by
      simp [candidateLogSystem, candidateLogSystemFromFamily, hf, hc, hr, Bind.bind, Option.bind]
    rw [hempty] at h
    cases h
  | some rounded =>
    dsimp only [rhs] at hr
    have hsome : candidateLogSystem n target fields precision terms logBits weightBits =
        some (family, rounded.map (restrictRelationEquation family)) := by
      simp [candidateLogSystem, candidateLogSystemFromFamily, hf, hc, hr, Bind.bind, Option.bind, Pure.pure]
    have hrows : rows = _ := congrArg Prod.snd (Option.some.inj (h.symm.trans hsome))
    rw [hrows, List.getElem?_map, projectedLogEquations_getElem? hr,
      List.getElem?_replicate_of_lt hi] <;> rfl

/-- A coordinatewise error bound on the projected mark columns controls
the corresponding row of the actual affine system sent to the solver. -/
theorem candidateLogSystem_row_error {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily} {precision : List Bool}
    {terms logBits weightBits : Nat} {columns : List (List Int)} {rows : List RelationEquation}
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hc : candidateArchimedeanColumns n fields marks precision terms logBits weightBits = some columns)
    (h : candidateLogSystem n target fields precision terms logBits weightBits = some (family, rows))
    (i : Nat) (hi : i < 2 * (factoringDegree (factoringLog n) - 1))
    (exactValues : Fin marks.length → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hclose : ∀ j : Fin marks.length,
      |(((columns[j.val]?.getD [])[i]?.getD 0 : Int) : ℝ) / (2 : ℝ) ^ logBits - exactValues j| ≤ eps) :
    let row := rows[i]?.getD ([], 0)
    let vals := List.ofFn exactValues
    (∀ j (hj : j < family.2.2.length),
      |(row.1[j]?.getD 0 : ℝ) / (2 : ℝ) ^ logBits - realObservationDot family.2.2[j] vals| ≤
        (family.2.2[j].map (fun (a : Int) => |(a : ℝ)|)).sum * eps) ∧
    |(row.2 : ℝ) / (2 : ℝ) ^ logBits - (-realObservationDot family.2.1 vals)| ≤
      (family.2.1.map (fun (a : Int) => |(a : ℝ)|)).sum * eps := by
  dsimp only
  rw [candidateLogSystem_getElem? hf hc h i hi, Option.getD_some]
  apply restrictZeroRelationEquation_error heps family
  have hlen : columns.length = marks.length := (candidateArchimedeanColumns_shape hc).1
  apply List.forall₂_of_length_eq_of_get (by simp [hlen])
  intro j hj₁ hj₂
  have hj : j < columns.length := by simpa only [List.length_map] using hj₁
  have hm : j < marks.length := hlen ▸ hj
  simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
    List.getElem?_eq_getElem hj, Option.getD_some] using hclose ⟨j, hm⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
