/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.HelmertProjection
import IntegerFactoring.RootLogObservations
import IntegerFactoring.RelationSystem

namespace IntegerFactoring

def projectMarkLogs (x : Int) (left right : List DyadicBracket) (wl wr : List Nat)
    (terms logBits weightBits : Nat) : Option (List Int) := do
  let l ← rootLogColumn x left terms logBits
  let r ← rootLogColumn x right terms logBits
  pure (projectHelmert wl l weightBits ++ projectHelmert wr r weightBits)

private theorem projectMarkLogs_length {x : Int} {left right : List DyadicBracket} {wl wr : List Nat}
    {terms logBits weightBits : Nat} {out : List Int}
    (hl : wl.length = left.length - 1) (hr : wr.length = right.length - 1)
    (h : projectMarkLogs x left right wl wr terms logBits weightBits = some out) :
    out.length = (left.length - 1) + (right.length - 1) := by
  cases hleft : rootLogColumn x left terms logBits with
  | none => simp [projectMarkLogs, hleft, Bind.bind, Option.bind] at h
  | some l =>
    cases hright : rootLogColumn x right terms logBits with
    | none => simp [projectMarkLogs, hleft, hright, Bind.bind, Option.bind] at h
    | some r =>
      have heq : projectHelmert wl l weightBits ++ projectHelmert wr r weightBits = out := by
        simpa [projectMarkLogs, hleft, hright, Bind.bind, Option.bind, Pure.pure] using h
      subst out
      have hn := rootLogColumn_length hleft
      have hm := rootLogColumn_length hright
      rw [List.length_append, projectHelmert_length _ _ _ (by rw [hn]; exact hl),
        projectHelmert_length _ _ _ (by rw [hm]; exact hr), hn, hm]

/-- Project the logarithms of every retained mark, sharing the coefficients
for each field across all its columns. Failure at any mark rejects the matrix. -/
def projectedLogColumns (marks : List RelationColumn) (left right : List DyadicBracket)
    (terms logBits weightBits : Nat) : Option (List (List Int)) :=
  let wl := helmertWeightsFrom 1 weightBits (left.length - 1)
  let wr := helmertWeightsFrom 1 weightBits (right.length - 1)
  marks.mapM fun m => projectMarkLogs m.1 left right wl wr terms logBits weightBits

/-- The executable visits retained marks in list order and concatenates their
two projected root-log lists in field order. -/
theorem projectedLogColumns_of_rootLogs (marks : List RelationColumn) (left right : List DyadicBracket)
    (terms logBits weightBits : Nat) (P : Nat → List Int → Prop) :
    let wl := helmertWeightsFrom 1 weightBits (left.length - 1)
    let wr := helmertWeightsFrom 1 weightBits (right.length - 1)
    (∀ i (hi : i < marks.length), ∃ l r,
      rootLogColumn marks[i].1 left terms logBits = some l ∧
      rootLogColumn marks[i].1 right terms logBits = some r ∧
      P i (projectHelmert wl l weightBits ++ projectHelmert wr r weightBits)) →
    ∃ out, projectedLogColumns marks left right terms logBits weightBits = some out ∧
      ∀ i < marks.length, ∃ col, out[i]? = some col ∧ P i col := by
  intro wl wr h
  change ∃ out,
    marks.mapM (fun m => projectMarkLogs m.1 left right wl wr terms logBits weightBits) = some out ∧
      ∀ i < marks.length, ∃ col, out[i]? = some col ∧ P i col
  apply optionMapM_of_entries
  intro i hi
  obtain ⟨l, r, hl, hr, hp⟩ := h i hi
  refine ⟨_, ?_, hp⟩
  change projectMarkLogs marks[i].1 left right wl wr terms logBits weightBits = _
  simp only [projectMarkLogs, hl, hr, Bind.bind, Option.bind, Pure.pure]

theorem projectedLogColumns_shape {marks : List RelationColumn} {left right : List DyadicBracket}
    {terms logBits weightBits : Nat} {out : List (List Int)}
    (h : projectedLogColumns marks left right terms logBits weightBits = some out) :
    out.length = marks.length ∧ ∀ v ∈ out, v.length = (left.length - 1) + (right.length - 1) := by
  let wl := helmertWeightsFrom 1 weightBits (left.length - 1)
  let wr := helmertWeightsFrom 1 weightBits (right.length - 1)
  let visit := fun m : RelationColumn => projectMarkLogs m.1 left right wl wr terms logBits weightBits
  change marks.mapM visit = some out at h
  induction marks generalizing out with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
    subst out
    simp
  | cons mark rest ih =>
    rw [List.mapM_cons] at h
    cases hv : visit mark with
    | none => simp [hv, Bind.bind, Option.bind] at h
    | some v =>
      cases ht : rest.mapM visit with
      | none => simp [hv, ht, Bind.bind, Option.bind] at h
      | some tail =>
        have heq : v :: tail = out := by simpa [hv, ht, Bind.bind, Option.bind, Pure.pure] using h
        subst out
        have hv' : v.length = (left.length - 1) + (right.length - 1) :=
          projectMarkLogs_length (helmertWeightsFrom_length _ _ _) (helmertWeightsFrom_length _ _ _) hv
        obtain ⟨hlen, htail⟩ := ih ht
        exact ⟨congrArg (· + 1) hlen, fun row hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hv'
          · exact htail row hm⟩

def logEquationRowsFrom (columns : List (List Int)) (i : Nat) : List Int → List RelationEquation
  | [] => []
  | target :: rest => (columns.map (fun c => c[i]?.getD 0), target) :: logEquationRowsFrom columns (i + 1) rest

private theorem logEquationRowsFrom_shape (columns : List (List Int)) (i : Nat) (rhs : List Int) :
    let rows := logEquationRowsFrom columns i rhs
    rows.map Prod.snd = rhs ∧ ∀ row ∈ rows, row.1.length = columns.length := by
  induction rhs generalizing i with
  | nil => simp [logEquationRowsFrom]
  | cons target rest ih =>
    have h := ih (i + 1)
    dsimp only at h
    refine ⟨by simp [logEquationRowsFrom, h.1], ?_⟩
    intro row hr
    rw [logEquationRowsFrom] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact h.2 row hr

/-- Materialize the integer rows with a supplied right-hand side. The width
guard ensures a missing observation cannot be read as a zero entry. -/
def projectedLogEquations (columns : List (List Int)) (rhs : List Int) : Option (List RelationEquation) :=
  if columns.all (fun c => decide (c.length = rhs.length)) then some (logEquationRowsFrom columns 0 rhs) else none

theorem projectedLogEquations_shape {columns : List (List Int)} {rhs : List Int}
    {rows : List RelationEquation} (h : projectedLogEquations columns rhs = some rows) :
    (∀ c ∈ columns, c.length = rhs.length) ∧ rows.map Prod.snd = rhs ∧
      ∀ row ∈ rows, row.1.length = columns.length := by
  unfold projectedLogEquations at h
  split at h
  · rename_i hv
    have he := Option.some.inj h
    subst rows
    refine ⟨?_, logEquationRowsFrom_shape columns 0 rhs⟩
    intro c hm
    exact of_decide_eq_true (List.all_eq_true.mp hv c hm)
  · cases h

theorem logEquationRowsFrom_getElem? (columns : List (List Int)) (rhs : List Int) (start i : Nat) :
    (logEquationRowsFrom columns start rhs)[i]? =
      (rhs[i]?).map (fun target => (columns.map (fun c => c[start + i]?.getD 0), target)) := by
  induction rhs generalizing start i with
  | nil => rfl
  | cons target rest ih =>
    cases i with
    | zero => simp [logEquationRowsFrom]
    | succ i =>
      simp only [logEquationRowsFrom, List.getElem?_cons_succ, ih]
      rw [show start + 1 + i = start + (i + 1) by omega]

theorem projectedLogEquations_getElem? {columns : List (List Int)} {rhs : List Int} {rows : List RelationEquation}
    (h : projectedLogEquations columns rhs = some rows) (i : Nat) :
    rows[i]? = (rhs[i]?).map (fun target => (columns.map (fun c => c[i]?.getD 0), target)) := by
  unfold projectedLogEquations at h
  split at h
  · have he := Option.some.inj h
    subst rows
    simpa only [Nat.zero_add] using logEquationRowsFrom_getElem? columns rhs 0 i
  · cases h

theorem projectedLogEquations_read {columns : List (List Int)} {rhs : List Int} {rows : List RelationEquation}
    (h : projectedLogEquations columns rhs = some rows) (i : Nat) :
    (rows[i]?).map Prod.fst = (rhs[i]?).map (fun _ => columns.map (fun c => c[i]?.getD 0)) := by
  rw [projectedLogEquations_getElem? h]
  cases rhs[i]? <;> rfl

/-- The candidate supplies the retained marks, refined root brackets and the
right-hand side of the rounded logarithmic system. -/
def candidateLogEquations (marks : List RelationColumn) (left right : List DyadicBracket)
    (terms logBits weightBits : Nat) (rhs : List Int) : Option (List RelationEquation) := do
  let columns ← projectedLogColumns marks left right terms logBits weightBits
  projectedLogEquations columns rhs

theorem candidateLogEquations_shape {marks : List RelationColumn} {left right : List DyadicBracket}
    {terms logBits weightBits : Nat} {rhs : List Int} {rows : List RelationEquation}
    (h : candidateLogEquations marks left right terms logBits weightBits rhs = some rows) :
    rows.map Prod.snd = rhs ∧ ∀ row ∈ rows, row.1.length = marks.length := by
  cases hc : projectedLogColumns marks left right terms logBits weightBits with
  | none => simp [candidateLogEquations, hc, Bind.bind, Option.bind] at h
  | some columns =>
    have he : projectedLogEquations columns rhs = some rows := by
      simpa [candidateLogEquations, hc, Bind.bind, Option.bind] using h
    obtain ⟨_, hrhs, hwidth⟩ := projectedLogEquations_shape he
    exact ⟨hrhs, fun r hr => (hwidth r hr).trans (projectedLogColumns_shape hc).1⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
