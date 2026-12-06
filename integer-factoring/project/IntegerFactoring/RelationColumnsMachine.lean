/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationColumns
import IntegerFactoring.MarkEvaluationMachine
import IntegerFactoring.DyadicRoundingMachine
import IntegerFactoring.RelationEliminationMachine
import IntegerFactoring.RelationSystem
import ToTuring.Lib.List2

namespace IntegerFactoring

open Groundwork
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem markResidue_polyT : PolyT (fun p : ℤ × ℕ => markResidue p.1 p.2) :=
  signedRemainder_polyT.congr (fun p => (markResidue_eq_emod p.1 p.2).symm)

theorem incidenceSupport_polyT : PolyT (fun p : ℤ × List (ℕ × ℕ) => incidenceSupport p.1 p.2) := by
  let P := Int × List (Nat × Nat)
  have tick := PolyT.id' (α := P × (Nat × Nat))
  have data := PolyT.snd tick
  have prime := PolyT.fst data
  have residue := PolyT.comp markResidue_polyT (PolyT.prodMk (PolyT.fst (PolyT.fst tick)) prime)
  exact PolyT.filterMap (f := fun (p : P) (e : Nat × Nat) => if e.2 = 1 then
    some (e.1, markResidue p.1 e.1) else none)
    (PolyT.ite' (PolyT.decide_eq (PolyT.snd data) (PolyT.const 1))
      (PolyT.some' (PolyT.prodMk prime residue)) (PolyT.const none)) (PolyT.snd PolyT.id')

theorem relationColumn_polyT : PolyT (fun p : ℤ × Option PairedRows => relationColumn p.1 p.2) := by
  let P := ℤ × Option PairedRows
  have input := PolyT.id' (α := P × PairedRows)
  have point := PolyT.fst (PolyT.fst input)
  have rows := PolyT.snd input
  have hl := PolyT.comp incidenceSupport_polyT (PolyT.prodMk point (PolyT.fst rows))
  have hr := PolyT.comp incidenceSupport_polyT (PolyT.prodMk point (PolyT.snd rows))
  exact PolyT.optionMap (f := fun (p : P) (r : PairedRows) =>
    (p.1, incidenceSupport p.1 r.1, incidenceSupport p.1 r.2))
    (PolyT.prodMk point (PolyT.prodMk hl hr)) (PolyT.snd PolyT.id')

theorem binaryRelationColumns_polyT :
    PolyT (fun p : MarkingParameters × List ℤ => binaryRelationColumns p.1 p.2) := by
  let visit (p : (MarkingParameters × List ℤ) × ℤ) :=
    evaluateBinaryMark p.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
  have hv : PolyT visit :=
    PolyT.comp (g := fun p : (MarkingParameters × List ℤ) × ℤ => (p.2, p.1.1))
      evaluateBinaryMark_polyT (by fun_prop)
  have hc : PolyT (fun p : (MarkingParameters × List ℤ) × ℤ => relationColumn p.2 (visit p)) :=
    PolyT.comp (g := fun p : (MarkingParameters × List ℤ) × ℤ => (p.2, visit p))
      relationColumn_polyT (PolyT.prodMk (PolyT.snd PolyT.id') hv)
  exact PolyT.filterMap (f := fun p x => relationColumn x (visit (p, x))) hc (PolyT.snd PolyT.id')

/-- The consecutive signed integer positions in one cell. The slot list
is the unary representation of the cell width. -/
def integerMarkCell (start : ℤ) (slots : List Bool) : List ℤ :=
  (List.range slots.length).map fun (i : Nat) => start + (i : ℤ)

theorem mem_integerMarkCell {x start : ℤ} {slots : List Bool} :
    x ∈ integerMarkCell start slots ↔ start ≤ x ∧ x < start + (slots.length : ℤ) := by
  simp only [integerMarkCell, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨(x - start).toNat, by omega, by omega⟩

theorem integerMarkCell_polyT : PolyT (fun p : ℤ × List Bool => integerMarkCell p.1 p.2) := by
  unfold integerMarkCell
  exact PolyT.map (by fun_prop) (PolyT.range (Unary.of_length (by fun_prop)))

/-- Scan one cell after imposing coprimality with the supplied sieve modulus. -/
def cellRelationColumns (parameters : MarkingParameters) (start : ℤ) (slots : List Bool)
    (sieve : ℕ) : List RelationColumn :=
  binaryRelationColumns parameters ((integerMarkCell start slots).filter fun x => decide (x.natAbs.gcd sieve = 1))

theorem cellRelationColumns_polyT :
    PolyT (fun p : MarkingParameters × ℤ × List Bool × ℕ => cellRelationColumns p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := MarkingParameters × ℤ × List Bool × ℕ
  have hcell : PolyT (fun p : P => integerMarkCell p.2.1 p.2.2.1) :=
    PolyT.comp (g := fun p : P => (p.2.1, p.2.2.1)) integerMarkCell_polyT (by fun_prop)
  have hgcd : PolyT (fun p : P × ℤ => p.2.natAbs.gcd p.1.2.2.2) :=
    PolyT.comp (g := fun p : P × ℤ => (p.2.natAbs, p.1.2.2.2)) gcd_polyT (by dsimp [P]; fun_prop)
  have hfiltered : PolyT (fun p : P =>
      (integerMarkCell p.2.1 p.2.2.1).filter fun x => decide (x.natAbs.gcd p.2.2.2 = 1)) :=
    PolyT.filter (by fun_prop) hcell
  exact PolyT.comp binaryRelationColumns_polyT (PolyT.prodMk (by fun_prop) hfiltered)

theorem mem_cellRelationColumns {parameters : MarkingParameters} {start x : ℤ} {slots : List Bool}
    {sieve : ℕ} {left right : List IncidenceKey} :
    (x, left, right) ∈ cellRelationColumns parameters start slots sieve ↔
      (start ≤ x ∧ x < start + (slots.length : ℤ)) ∧ x.natAbs.gcd sieve = 1 ∧
      ∃ rows, evaluateBinaryMark x parameters.1 parameters.2.1 parameters.2.2.1 parameters.2.2.2 = some rows ∧
        incidenceSupport x rows.1 = left ∧ incidenceSupport x rows.2 = right := by
  simp only [cellRelationColumns, binaryRelationColumns, mem_collectRelationColumns, List.mem_filter,
    mem_integerMarkCell, decide_eq_true_eq, and_assoc]

theorem incidenceEntry_polyT :
    PolyT (fun p : List IncidenceKey × IncidenceKey => incidenceEntry p.1 p.2) := by
  let P := List IncidenceKey × IncidenceKey
  have tick := PolyT.id' (α := P × IncidenceKey)
  exact PolyT.any (f := fun (p : P) member => decide (member = p.2))
    (PolyT.decide_eq (PolyT.snd tick) (PolyT.snd (PolyT.fst tick))) (PolyT.fst PolyT.id')

theorem finiteIncidenceColumns_polyT :
    PolyT (fun p : List IncidenceKey × List IncidenceKey × List RelationColumn =>
      finiteIncidenceColumns p.1 p.2.1 p.2.2) := by
  let P := List IncidenceKey × List IncidenceKey × List RelationColumn
  let S := P × RelationColumn
  have hleft : PolyT (fun p : S => p.1.1.map (incidenceEntry p.2.2.1)) :=
    PolyT.map (f := fun (p : S) k => incidenceEntry p.2.2.1 k)
      (PolyT.comp (g := fun p : S × IncidenceKey => (p.1.2.2.1, p.2)) incidenceEntry_polyT (by dsimp [S, P]; fun_prop)) (by dsimp [S, P]; fun_prop)
  have hright : PolyT (fun p : S => p.1.2.1.map (incidenceEntry p.2.2.2)) :=
    PolyT.map (f := fun (p : S) k => incidenceEntry p.2.2.2 k)
      (PolyT.comp (g := fun p : S × IncidenceKey => (p.1.2.2.2, p.2)) incidenceEntry_polyT (by dsimp [S, P]; fun_prop)) (by dsimp [S, P]; fun_prop)
  unfold finiteIncidenceColumns
  exact PolyT.map (PolyT.append hleft hright) (by fun_prop)

theorem incidenceEquation_polyT :
    PolyT (fun p : (IncidenceKey × Int) × List (List IncidenceKey) => incidenceEquation p.1.1 p.1.2 p.2) := by
  unfold incidenceEquation
  apply PolyT.prodMk _ (by fun_prop)
  refine PolyT.map (l := fun p : (IncidenceKey × Int) × List (List IncidenceKey) => p.2) ?_ (by fun_prop)
  have he : PolyT (fun p : ((IncidenceKey × Int) × List (List IncidenceKey)) × List IncidenceKey =>
      incidenceEntry p.2 p.1.1.1) := PolyT.comp (g := fun p : ((IncidenceKey × Int) × List (List IncidenceKey)) × List IncidenceKey => (p.2, p.1.1.1)) incidenceEntry_polyT (by fun_prop)
  fun_prop

theorem finiteRelationEquations_polyT :
    PolyT (fun p : List RelationColumn × List (IncidenceKey × Int) × List (IncidenceKey × Int) =>
      finiteRelationEquations p.1 p.2.1 p.2.2) := by
  let P := List RelationColumn × List (IncidenceKey × Int) × List (IncidenceKey × Int)
  let Q := P × (IncidenceKey × Int)
  have leftColumns : PolyT (fun p : P => p.1.map (fun c => c.2.1)) := by dsimp [P]; fun_prop
  have rightColumns : PolyT (fun p : P => p.1.map (fun c => c.2.2)) := by dsimp [P]; fun_prop
  have leftRow : PolyT (fun q : Q => incidenceEquation q.2.1 q.2.2 (q.1.1.map (fun c => c.2.1))) :=
    PolyT.comp (g := fun q : Q => (q.2, q.1.1.map (fun c => c.2.1))) incidenceEquation_polyT
      (PolyT.prodMk (PolyT.snd PolyT.id') (PolyT.comp leftColumns (PolyT.fst PolyT.id')))
  have rightRow : PolyT (fun q : Q => incidenceEquation q.2.1 q.2.2 (q.1.1.map (fun c => c.2.2))) :=
    PolyT.comp (g := fun q : Q => (q.2, q.1.1.map (fun c => c.2.2))) incidenceEquation_polyT
      (PolyT.prodMk (PolyT.snd PolyT.id') (PolyT.comp rightColumns (PolyT.fst PolyT.id')))
  exact PolyT.append (PolyT.map (l := fun p : P => p.2.1) leftRow (by fun_prop))
    (PolyT.map (l := fun p : P => p.2.2) rightRow (by fun_prop))

private abbrev MarkedRelationInput := List RelationColumn × List (IncidenceKey × Int) ×
  List (IncidenceKey × Int) × List RelationEquation × List Int

/-- Assemble the finite incidence equations and run the exact rectangular
solver on the supplied logarithmic rows. -/
def solveCheckedMarkedRelation (columns : List RelationColumn) (left right : List (IncidenceKey × Int))
    (logRows : List RelationEquation) (free : List Int) : Option ScaledRelationPoint :=
  solveRelationSystemSlots (columns.map fun _ => false) (finiteRelationEquations columns left right ++ logRows) free

theorem solveCheckedMarkedRelation_eq {columns : List RelationColumn} {left right : List (IncidenceKey × Int)}
    {logRows : List RelationEquation} (free : List Int)
    (hlog : ∀ r ∈ logRows, r.1.length = columns.length) :
    solveCheckedMarkedRelation columns left right logRows free = solveMarkedRelation columns left right logRows free := by
  have hw : ∀ r ∈ finiteRelationEquations columns left right ++ logRows,
      r.1.length = (columns.map fun _ => false).length := by
    intro r hr
    rw [List.length_map]
    exact (List.mem_append.mp hr).elim finiteRelationEquations_width (hlog r)
  simpa only [solveCheckedMarkedRelation, solveMarkedRelation, List.length_map] using
    solveRelationSystemSlots_rectangular _ _ free hw

theorem solveCheckedMarkedRelation_polyT :
    PolyT (fun p : MarkedRelationInput =>
      solveCheckedMarkedRelation p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hrows : PolyT (fun p : MarkedRelationInput => finiteRelationEquations p.1 p.2.1 p.2.2.1) :=
    PolyT.comp (g := fun p : MarkedRelationInput => (p.1, p.2.1, p.2.2.1)) finiteRelationEquations_polyT (by fun_prop)
  unfold solveCheckedMarkedRelation
  exact PolyT.comp (g := fun p : MarkedRelationInput => ((p.1.map fun _ => false, finiteRelationEquations p.1 p.2.1 p.2.2.1 ++ p.2.2.2.1), p.2.2.2.2)) solveRelationSystemSlots_polyT (by fun_prop)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
