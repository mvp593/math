/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicRootsMachine
import IntegerFactoring.HelmertProjectionMachine
import IntegerFactoring.ProjectedLogRows

namespace IntegerFactoring

open Groundwork

private abbrev MarkLogInput :=
  Int × List DyadicBracket × List DyadicBracket × List Nat × List Nat × List Bool × List Bool × List Bool

set_option maxHeartbeats 8000000 in
private theorem projectMarkLogs_polyT :
    PolyT (fun p : MarkLogInput => projectMarkLogs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1.length p.2.2.2.2.2.2.1.length p.2.2.2.2.2.2.2.length) := by
  let P := MarkLogInput
  let Q := P × List Int
  let R := Q × List Int
  let rightLog (q : Q) := rootLogColumn q.1.1 q.1.2.2.1 q.1.2.2.2.2.2.1.length q.1.2.2.2.2.2.2.1.length
  let finish (r : R) := projectHelmert r.1.1.2.2.2.1 r.1.2 r.1.1.2.2.2.2.2.2.2.length ++
    projectHelmert r.1.1.2.2.2.2.1 r.2 r.1.1.2.2.2.2.2.2.2.length
  have input := PolyT.id' (α := P)
  have mark := PolyT.fst input
  have brackets := PolyT.snd input
  have weights := PolyT.snd (PolyT.snd brackets)
  have precision := PolyT.snd (PolyT.snd weights)
  have logSlots := PolyT.prodMk (PolyT.fst precision) (PolyT.fst (PolyT.snd precision))
  have hl := PolyT.comp rootLogColumn_polyT (PolyT.prodMk mark (PolyT.prodMk (PolyT.fst brackets) logSlots))
  have inQ := PolyT.fst (PolyT.id' (α := Q))
  have hr : PolyT rightLog := PolyT.comp rootLogColumn_polyT (PolyT.comp
    (PolyT.prodMk mark (PolyT.prodMk (PolyT.fst (PolyT.snd brackets)) logSlots)) inQ)
  have inputR := PolyT.id' (α := R)
  have inR := PolyT.fst (PolyT.fst inputR)
  have rounding := PolyT.comp (PolyT.snd (PolyT.snd precision)) inR
  have hp := PolyT.comp projectHelmert_polyT (PolyT.prodMk (PolyT.comp (PolyT.fst weights) inR)
    (PolyT.prodMk (PolyT.snd (PolyT.fst inputR)) rounding))
  have hq := PolyT.comp projectHelmert_polyT (PolyT.prodMk (PolyT.comp (PolyT.fst (PolyT.snd weights)) inR)
    (PolyT.prodMk (PolyT.snd inputR) rounding))
  have projected : PolyT (fun r : R => some (finish r)) := PolyT.some' (PolyT.append hp hq)
  have inner := PolyT.optionBind (f := fun (q : Q) r => some (finish (q, r))) projected hr
  exact (PolyT.optionBind (f := fun (p : P) l => (rightLog (p, l)).bind (fun r => some (finish ((p, l), r))))
    inner hl).congr (fun _ => rfl)

abbrev ProjectedLogInput :=
  List RelationColumn × List DyadicBracket × List DyadicBracket × List Bool × List Bool × List Bool

theorem projectedLogColumns_polyT :
    PolyT (fun p : ProjectedLogInput => projectedLogColumns p.1 p.2.1 p.2.2.1
      p.2.2.2.1.length p.2.2.2.2.1.length p.2.2.2.2.2.length) := by
  let P := ProjectedLogInput
  let Prepared := P × List Nat × List Nat
  let Q := Prepared × RelationColumn
  have input := PolyT.id' (α := P)
  have brackets := PolyT.snd input
  have precision := PolyT.snd (PolyT.snd brackets)
  have hrounding := PolyT.snd (PolyT.snd precision)
  have hleft := PolyT.fst brackets
  have hright := PolyT.fst (PolyT.snd brackets)
  have hslots {f : P → List DyadicBracket} (hf : PolyT f) :
      Unary (fun p : P => (f p).length - 1) :=
    have hu := Unary.of_length hf
    Unary.of_le hu (PolyT.sub hu.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..)
  have hl : PolyT (fun p : P => helmertWeightsFrom 1 p.2.2.2.2.2.length (p.2.1.length - 1)) :=
    (PolyT.comp helmertWeightsFrom_polyT (PolyT.prodMk (PolyT.const 1) (PolyT.prodMk hrounding (hslots hleft)))).congr
      (fun p => by simp)
  have hr : PolyT (fun p : P => helmertWeightsFrom 1 p.2.2.2.2.2.length (p.2.2.1.length - 1)) :=
    (PolyT.comp helmertWeightsFrom_polyT (PolyT.prodMk (PolyT.const 1) (PolyT.prodMk hrounding (hslots hright)))).congr
      (fun p => by simp)
  have hp : PolyT (fun p : P => (p,
      helmertWeightsFrom 1 p.2.2.2.2.2.length (p.2.1.length - 1),
      helmertWeightsFrom 1 p.2.2.2.2.2.length (p.2.2.1.length - 1))) :=
    PolyT.prodMk PolyT.id' (PolyT.prodMk hl hr)
  have inputQ := PolyT.id' (α := Q)
  have prep := PolyT.fst inputQ
  have source := PolyT.fst prep
  have hs : PolyT (fun q : Q => (q.2.1, q.1.1.2.1, q.1.1.2.2.1, q.1.2.1, q.1.2.2, q.1.1.2.2.2)) :=
    PolyT.prodMk (PolyT.fst (PolyT.snd inputQ)) (PolyT.prodMk (PolyT.comp (f := fun p : P => p.2.1) hleft source)
      (PolyT.prodMk (PolyT.comp (f := fun p : P => p.2.2.1) hright source) (PolyT.prodMk (PolyT.fst (PolyT.snd prep))
        (PolyT.prodMk (PolyT.snd (PolyT.snd prep)) (PolyT.comp (f := fun p : P => p.2.2.2) precision source)))))
  let visit (p : Prepared) (column : RelationColumn) :=
    projectMarkLogs column.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2
      p.1.2.2.2.1.length p.1.2.2.2.2.1.length p.1.2.2.2.2.2.length
  have hver : PolyT (fun q : Q => visit q.1 q.2) :=
    (PolyT.comp projectMarkLogs_polyT hs).congr (fun _ => rfl)
  have hrun := optionMapM_polyT (f := visit) hver (PolyT.fst (PolyT.fst (PolyT.id' (α := Prepared))))
  exact (PolyT.comp hrun hp).congr (fun _ => rfl)

private theorem logEquationRows_eq_map (columns : List (List Int)) (rhs : List Int) :
    logEquationRowsFrom columns 0 rhs = ((List.range rhs.length).zip rhs).map
      (fun p => (columns.map (fun c => c[p.1]?.getD 0), p.2)) := by
  apply List.ext_getElem?
  intro j
  rw [logEquationRowsFrom_getElem?, Nat.zero_add, List.getElem?_map, List.zip_eq_zipWith,
    List.getElem?_zipWith]
  by_cases hj : j < rhs.length
  · rw [List.getElem?_range hj, List.getElem?_eq_getElem hj] <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    cases (List.range rhs.length)[j]? <;> rfl

theorem projectedLogEquations_polyT :
    PolyT (fun p : List (List Int) × List Int => projectedLogEquations p.1 p.2) := by
  let P := List (List Int) × List Int
  let Q := P × Nat × Int
  have input := PolyT.id' (α := P)
  have hi : PolyT (fun p : P => List.range p.2.length) :=
    PolyT.range (Unary.of_length (PolyT.snd input))
  have hr := PolyT.zip hi (PolyT.snd input)
  have read := PolyT.id' (α := Q × List Int)
  have index := PolyT.fst (PolyT.snd (PolyT.fst read))
  have columns := PolyT.fst (PolyT.fst (PolyT.id' (α := Q)))
  have hc : PolyT (fun q : Q => q.1.1.map fun c => c[q.2.1]?.getD 0) :=
    PolyT.map (f := fun (q : Q) (c : List Int) => c[q.2.1]?.getD 0)
      (PolyT.getD (PolyT.snd read) index (PolyT.const 0)) columns
  have he := PolyT.map (f := fun (p : P) (row : Nat × Int) => (p.1.map (fun c => c[row.1]?.getD 0), row.2))
    (PolyT.prodMk hc (PolyT.snd (PolyT.snd (PolyT.id' (α := Q))))) hr
  have hguard : PolyT (fun p : P => p.1.all fun c => decide (c.length = p.2.length)) :=
    let data := PolyT.id' (α := P × List Int)
    PolyT.all (f := fun (p : P) (c : List Int) => decide (c.length = p.2.length))
      (PolyT.decide_eq (PolyT.length (PolyT.snd data)) (PolyT.length (PolyT.snd (PolyT.fst data)))) (PolyT.fst input)
  exact (PolyT.ite' (PolyT.decide_eq_true hguard) (PolyT.some' he) (PolyT.const none)).congr fun p => by
    rw [projectedLogEquations, logEquationRows_eq_map]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
