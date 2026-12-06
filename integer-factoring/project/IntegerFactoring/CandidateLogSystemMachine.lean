/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLogSystem
import IntegerFactoring.FactoringScheduleMachine
import IntegerFactoring.ProjectedLogRowsMachine

namespace IntegerFactoring

open Groundwork

abbrev CandidateLogInput :=
  Nat × (List Int × List Int) × List RelationColumn × List Bool × List Bool × List Bool × List Bool

attribute [local irreducible] factoringRefinedBrackets projectedLogColumns relationDot projectedLogEquations

set_option maxHeartbeats 4000000 in
theorem candidateArchimedeanColumns_polyT :
    PolyT (fun p : CandidateLogInput => candidateArchimedeanColumns p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1.length p.2.2.2.2.2.1.length p.2.2.2.2.2.2.length) := by
  let P := CandidateLogInput
  let Q := P × List DyadicBracket
  let R := Q × List DyadicBracket
  have input := PolyT.id' (α := P)
  have tail := PolyT.snd input
  have precision := PolyT.fst (PolyT.snd (PolyT.snd tail))
  have hl : PolyT (fun p : P => factoringRefinedBrackets p.1 p.2.1.1 false p.2.2.2.1) :=
    (PolyT.comp factoringRefinedBrackets_polyT (PolyT.prodMk (PolyT.fst input) (PolyT.prodMk
      (PolyT.fst (PolyT.fst tail)) (PolyT.prodMk (PolyT.const false) precision)))).congr (fun _ => rfl)
  let right (p : P) := factoringRefinedBrackets p.1 p.2.1.2 true p.2.2.2.1
  have hb : PolyT right := (PolyT.comp factoringRefinedBrackets_polyT (PolyT.prodMk (PolyT.fst input)
    (PolyT.prodMk (PolyT.snd (PolyT.fst tail)) (PolyT.prodMk (PolyT.const true) precision)))).congr (fun _ => rfl)
  have hr : PolyT (fun q : Q => factoringRefinedBrackets q.1.1 q.1.2.1.2 true q.1.2.2.2.1) :=
    PolyT.comp (f := right) hb (PolyT.fst (PolyT.id' (α := Q)))
  let emit (r : R) := projectedLogColumns r.1.1.2.2.1 r.1.2 r.2
    r.1.1.2.2.2.2.1.length r.1.1.2.2.2.2.2.1.length r.1.1.2.2.2.2.2.2.length
  have out := PolyT.id' (α := R)
  have left := PolyT.fst out
  have problem := PolyT.fst left
  have fields := PolyT.snd (PolyT.snd problem)
  have logSlots := PolyT.snd (PolyT.snd fields)
  have hout : PolyT emit := PolyT.comp projectedLogColumns_polyT (PolyT.prodMk (PolyT.fst fields)
    (PolyT.prodMk (PolyT.snd left) (PolyT.prodMk (PolyT.snd out) logSlots)))
  have logRight := PolyT.optionBind (f := fun (q : Q) r => emit (q, r)) hout hr
  exact (PolyT.optionBind (f := fun (p : P) l => (right p).bind (fun r => emit ((p, l), r)))
    logRight hl).congr (fun _ => rfl)

attribute [local irreducible] candidateArchimedeanColumns

set_option maxHeartbeats 4000000 in
private theorem mapRelationDots_polyT :
    PolyT (fun p : List Int × List (List Int) => p.2.map (relationDot p.1)) := by
  let P := List Int × List (List Int)
  have input := PolyT.id' (α := P × List Int)
  have dot : PolyT (fun q : P × List Int => relationDot q.1.1 q.2) :=
    PolyT.comp relationDot_polyT (PolyT.prodMk (PolyT.fst (PolyT.fst input)) (PolyT.snd input))
  exact PolyT.map (f := fun (p : P) direction => relationDot p.1 direction) dot (PolyT.snd PolyT.id')

set_option maxHeartbeats 4000000 in
private theorem restrictRelationEquation_polyT :
    PolyT (fun p : AffineRelationFamily × RelationEquation => restrictRelationEquation p.1 p.2) := by
  let P := AffineRelationFamily × RelationEquation
  have input := PolyT.id' (α := P)
  have family := PolyT.fst input
  have row := PolyT.snd input
  have hc : PolyT (fun p : P => p.1.2.2.map (relationDot p.2.1)) :=
    PolyT.comp (f := fun p : List Int × List (List Int) => p.2.map (relationDot p.1))
      mapRelationDots_polyT (PolyT.prodMk (PolyT.fst row) (PolyT.snd (PolyT.snd family)))
  have hb : PolyT (fun p : P => relationDot p.2.1 p.1.2.1) :=
    PolyT.comp relationDot_polyT (PolyT.prodMk (PolyT.fst row) (PolyT.fst (PolyT.snd family)))
  exact PolyT.prodMk hc (PolyT.subZ (PolyT.mulZ (PolyT.snd row) (PolyT.fst family)) hb)

attribute [local irreducible] restrictRelationEquation

set_option maxHeartbeats 4000000 in
theorem candidateLogSystemFromFamily_polyT :
    PolyT (fun p : CandidateLogInput × AffineRelationFamily =>
      candidateLogSystemFromFamily p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2.1
        p.1.2.2.2.2.1.length p.1.2.2.2.2.2.1.length p.1.2.2.2.2.2.2.length) := by
  let P := CandidateLogInput × AffineRelationFamily
  let Q := P × List (List Int)
  let R := Q × List RelationEquation
  let deg (q : Q) := factoringDegree (factoringLog q.1.1.1)
  have input := PolyT.id' (α := Q)
  have hd : Unary deg := factoringInputDegree_unary.comp (PolyT.fst (PolyT.fst (PolyT.fst input)))
  have hpred : Unary (fun q : Q => deg q - 1) :=
    Unary.of_le hd (PolyT.sub hd.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..)
  have hrhs : PolyT (fun q : Q => List.replicate (2 * (deg q - 1)) (0 : Int)) :=
    (PolyT.map (f := fun (_ : Q) (_ : Unit) => (0 : Int)) (PolyT.const 0) ((Unary.const 2).mul hpred)).congr
      (fun _ => by simp only [List.map_replicate])
  let equations (q : Q) := projectedLogEquations q.2 (List.replicate (2 * (deg q - 1)) 0)
  have he : PolyT (fun q : Q => projectedLogEquations q.2 (List.replicate (2 * (deg q - 1)) 0)) :=
    PolyT.comp projectedLogEquations_polyT (PolyT.prodMk (PolyT.snd input) hrhs)
  have hf : PolyT (fun p : P => candidateArchimedeanColumns p.1.1 p.1.2.1
      p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1.length p.1.2.2.2.2.2.1.length p.1.2.2.2.2.2.2.length) :=
    PolyT.comp candidateArchimedeanColumns_polyT (PolyT.fst (PolyT.id' (α := P)))
  have out := PolyT.id' (α := R)
  have family := PolyT.snd (PolyT.fst (PolyT.fst out))
  have tick := PolyT.id' (α := R × RelationEquation)
  let restrictRow (r : R) (row : RelationEquation) := restrictRelationEquation r.1.1.2 row
  have hrows : PolyT (fun r : R => r.2.map (restrictRelationEquation r.1.1.2)) :=
    PolyT.map (f := restrictRow) (PolyT.comp restrictRelationEquation_polyT
      (PolyT.prodMk (PolyT.comp family (PolyT.fst tick)) (PolyT.snd tick))) (PolyT.snd out)
  let finish (q : Q) (rows : List RelationEquation) := (q.1.2, rows.map (restrictRelationEquation q.1.2))
  have hret : PolyT (fun r : R => (r.1.1.2, r.2.map (restrictRelationEquation r.1.1.2))) :=
    PolyT.prodMk family hrows
  have hmap := PolyT.optionMap (f := finish) hret he
  exact (PolyT.optionBind (f := fun (p : P) columns => (equations (p, columns)).map (finish (p, columns)))
    hmap hf).congr (fun p => by
      cases h : candidateArchimedeanColumns p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
          p.1.2.2.2.2.1.length p.1.2.2.2.2.2.1.length p.1.2.2.2.2.2.2.length with
      | none => simp only [candidateLogSystemFromFamily, h, Bind.bind, Option.bind]
      | some columns =>
        cases heq : projectedLogEquations columns (List.replicate (2 * (factoringDegree (factoringLog p.1.1) - 1)) 0) <;>
          simp only [candidateLogSystemFromFamily, h, heq, equations, finish, deg, Bind.bind, Option.bind,
            Option.map_none, Option.map_some, Pure.pure])

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
