/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationColumns
import IntegerFactoring.AffineRelationFamily

namespace IntegerFactoring

/-- Read an incidence row across the retained marks in their solver order. -/
def incidenceEquation (key : IncidenceKey) (rhs : Int) (columns : List (List IncidenceKey)) : RelationEquation :=
  (columns.map (fun support => if incidenceEntry support key then 1 else 0), rhs)

theorem incidenceEquation_width (key : IncidenceKey) (rhs : Int) (columns : List (List IncidenceKey)) :
    (incidenceEquation key rhs columns).1.length = columns.length := by
  simp [incidenceEquation]

def finiteRelationEquations (columns : List RelationColumn) (left right : List (IncidenceKey × Int)) :
    List RelationEquation :=
  let leftEquations := left.map fun row => incidenceEquation row.1 row.2 (columns.map fun c => c.2.1)
  let rightEquations := right.map fun row => incidenceEquation row.1 row.2 (columns.map fun c => c.2.2)
  leftEquations ++ rightEquations

theorem finiteRelationEquations_width {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    {r : RelationEquation} (hr : r ∈ finiteRelationEquations columns left right) :
    r.1.length = columns.length := by
  unfold finiteRelationEquations at hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp only [incidenceEquation_width, List.length_map]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp only [incidenceEquation_width, List.length_map]

theorem finiteRelationEquations_coeff_le_one {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    (hl : ∀ p ∈ left, p.2.natAbs ≤ 1) (hr : ∀ p ∈ right, p.2.natAbs ≤ 1)
    {row : RelationEquation} (h : row ∈ finiteRelationEquations columns left right) :
    row.2.natAbs ≤ 1 ∧ ∀ a ∈ row.1, a.natAbs ≤ 1 := by
  have bound (key : IncidenceKey) (rhs : Int) (cols : List (List IncidenceKey)) (ht : rhs.natAbs ≤ 1) :
      (incidenceEquation key rhs cols).2.natAbs ≤ 1 ∧
        ∀ a ∈ (incidenceEquation key rhs cols).1, a.natAbs ≤ 1 := by
    refine ⟨ht, fun a ha => ?_⟩
    obtain ⟨support, _, rfl⟩ := List.mem_map.mp ha
    change (if incidenceEntry support key then (1 : Int) else 0).natAbs ≤ 1
    split <;> decide
  unfold finiteRelationEquations at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact bound _ _ _ (hl p hp)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact bound _ _ _ (hr p hp)

/-- Include both fields' finite rows and the supplied integer observations
of the logarithmic rows. The order fixes the variable attached to each mark. -/
def solveMarkedRelation (columns : List RelationColumn) (left right : List (IncidenceKey × Int))
    (logRows : List RelationEquation) (free : List Int) : Option ScaledRelationPoint :=
  solveRelationSystem columns.length (finiteRelationEquations columns left right ++ logRows) free

theorem solveMarkedRelation_sound {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    {logRows : List RelationEquation} {free : List Int} {point : ScaledRelationPoint}
    (h : solveMarkedRelation columns left right logRows free = some point) :
    point.1 ≠ 0 ∧ point.2.length = columns.length ∧
      (∀ row ∈ left, equationDefect (incidenceEquation row.1 row.2 (columns.map fun c => c.2.1)) point.2 point.1 = 0) ∧
      (∀ row ∈ right, equationDefect (incidenceEquation row.1 row.2 (columns.map fun c => c.2.2)) point.2 point.1 = 0) ∧
      satisfiesEquations logRows point.2 point.1 := by
  unfold solveMarkedRelation finiteRelationEquations at h
  obtain ⟨hn, hl, hs⟩ := solveRelationSystem_sound h
  refine ⟨hn, hl, ?_, ?_, ?_⟩
  · intro row hr
    exact hs _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row, hr, rfl⟩)))))
  · intro row hr
    exact hs _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row, hr, rfl⟩)))))
  · intro row hr
    exact hs row (List.mem_append.mpr (Or.inr hr))

def buildMarkedAffineFamily (columns : List RelationColumn) (left right : List (IncidenceKey × Int)) :
    Option AffineRelationFamily :=
  buildAffineRelationFamily columns.length (finiteRelationEquations columns left right)

/-- Eliminate the finite equations once and solve the logarithmic system in
the coordinates of its free directions. -/
def solveAffineMarkedRelation (columns : List RelationColumn) (left right : List (IncidenceKey × Int))
    (logRows : List RelationEquation) (free : List Int) : Option ScaledRelationPoint :=
  (buildMarkedAffineFamily columns left right).elim none (fun fam => solveRestrictedRelation fam logRows free)

theorem solveAffineMarkedRelation_sound {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    {logRows : List RelationEquation} {free : List Int} {out : ScaledRelationPoint}
    (h : solveAffineMarkedRelation columns left right logRows free = some out) :
    out.1 ≠ 0 ∧ out.2.length = columns.length ∧
      satisfiesEquations (finiteRelationEquations columns left right) out.2 out.1 ∧
      satisfiesEquations logRows out.2 out.1 := by
  cases hf : buildMarkedAffineFamily columns left right with
  | none => simp [solveAffineMarkedRelation, hf] at h
  | some fam =>
    exact solveRestrictedRelation_sound hf (by simpa [solveAffineMarkedRelation, hf] using h)

theorem solveAffineMarkedRelation_complete {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    {logRows : List RelationEquation} (free : List Int) (point : ScaledRelationPoint)
    (hn : point.1 ≠ 0) (hw : point.2.length = columns.length)
    (hfinite : satisfiesEquations (finiteRelationEquations columns left right) point.2 point.1)
    (hlog : satisfiesEquations logRows point.2 point.1) :
    ∃ out, solveAffineMarkedRelation columns left right logRows free = some out := by
  obtain ⟨fam, hf⟩ := buildAffineRelationFamily_complete hn hw hfinite
  obtain ⟨out, hs⟩ := solveRestrictedRelation_complete hf free point hn hw hfinite hlog
  exact ⟨out, by simp [solveAffineMarkedRelation, buildMarkedAffineFamily, hf, hs]⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
