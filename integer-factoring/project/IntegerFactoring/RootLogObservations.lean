/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicRoots
import IntegerFactoring.DyadicLogs
import IntegerFactoring.FactoringSchedule

namespace IntegerFactoring

private theorem optionMapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, Bind.bind, Option.bind] at h
    | some first =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht, Bind.bind, Option.bind] at h
      | some tail =>
        have he : first :: tail = ys := by simpa [hx, ht, Bind.bind, Option.bind] using h
        subst ys
        simp [ih ht]

/-- Root-distance observation at a retained integer mark. A zero distance
cannot be sent to the logarithm. -/
def rootLogObservation (x : Int) (root : DyadicBracket) (terms bits : Nat) : Option Int :=
  let q := markRootDistance x root
  if q.1 = 0 ∨ q.2 = 0 then none else some (dyadicLogObservation q.1 q.2 terms bits)

theorem rootLogObservation_spec {x : Int} {root : DyadicBracket} {terms bits : Nat} {value : Int} :
    rootLogObservation x root terms bits = some value ↔
      0 < (markRootDistance x root).1 ∧ 0 < (markRootDistance x root).2 ∧
        dyadicLogObservation (markRootDistance x root).1 (markRootDistance x root).2 terms bits = value := by
  unfold rootLogObservation
  dsimp only
  split <;> rename_i h
  · have hz : ¬(0 < (markRootDistance x root).1 ∧ 0 < (markRootDistance x root).2) := by omega
    exact ⟨(fun he => by cases he), fun he => (hz ⟨he.1, he.2.1⟩).elim⟩
  · have hp : 0 < (markRootDistance x root).1 ∧ 0 < (markRootDistance x root).2 := by omega
    simp [hp, and_assoc]

/-- Validate all root brackets before constructing the candidate's columns. -/
def refineRootBrackets (coeffs : List Int) (slots : List Bool) (brackets : List DyadicBracket) :
    Option (List DyadicBracket) := brackets.mapM (refineRootBracket coeffs slots)

theorem refineRootBrackets_of_valid {coeffs : List Int} (slots : List Bool) (brackets : List DyadicBracket)
    (h : ∀ q ∈ brackets, validBracket coeffs q) :
    refineRootBrackets coeffs slots brackets = some (brackets.map (refineDyadicBracket coeffs slots)) := by
  induction brackets with
  | nil => rfl
  | cons q qs ih =>
    rw [refineRootBrackets, List.mapM_cons]
    change (refineRootBracket coeffs slots q >>= fun head =>
      refineRootBrackets coeffs slots qs >>= fun tail => pure (head :: tail)) = _
    rw [refineRootBracket_of_valid slots (h q (.head _)), ih (fun r hr => h r (List.mem_cons_of_mem _ hr))] <;> rfl

/-- Generate the initial intervals and refine them for one constructed
candidate field. The precision schedule pays for the bisection steps. -/
def factoringRefinedBrackets (n : Nat) (coeffs : List Int) (second : Bool) (precision : List Bool) :
    Option (List DyadicBracket) :=
  let bits := factoringLog n
  refineRootBrackets coeffs precision (candidateInitialBrackets (factoringDegree bits) (factoringWidth bits)
    second (factoringBracketBits bits))

theorem factoringRefinedBrackets_length {n : Nat} {coeffs : List Int} {second : Bool} {precision : List Bool}
    {out : List DyadicBracket} (h : factoringRefinedBrackets n coeffs second precision = some out) :
    out.length = factoringDegree (factoringLog n) := by
  unfold factoringRefinedBrackets refineRootBrackets at h
  have hl := optionMapM_length h
  simpa only [candidateInitialBrackets_length] using hl

/-- One unprojected logarithmic column, in the same order as the field's roots. -/
def rootLogColumn (x : Int) (roots : List DyadicBracket) (terms bits : Nat) : Option (List Int) :=
  roots.mapM fun root => rootLogObservation x root terms bits

theorem rootLogColumn_length {x : Int} {roots : List DyadicBracket} {terms bits : Nat} {column : List Int}
    (h : rootLogColumn x roots terms bits = some column) : column.length = roots.length := by
  unfold rootLogColumn at h
  exact optionMapM_length h

theorem optionMapM_of_entries {α β : Type} (f : α → Option β) (xs : List α) (P : Nat → β → Prop)
    (h : ∀ i (hi : i < xs.length), ∃ v, f xs[i] = some v ∧ P i v) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ i < xs.length, ∃ v, ys[i]? = some v ∧ P i v := by
  induction xs generalizing P with
  | nil => exact ⟨[], rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons x xs ih =>
    obtain ⟨v, hv, hp⟩ := h 0 (by simp)
    change f x = some v at hv
    have htail (i : Nat) (hi : i < xs.length) :
        ∃ w, f xs[i] = some w ∧ P (i + 1) w := h (i + 1) (by simpa using hi)
    obtain ⟨tail, ht, hs⟩ := ih (fun i => P (i + 1)) htail
    refine ⟨v :: tail, ?_, fun i hi => ?_⟩
    · rw [List.mapM_cons, hv, ht] <;> rfl
    · cases i with
      | zero => exact ⟨v, rfl, hp⟩
      | succ i => exact hs i (by simpa using hi)

/-- A successful observation at every root gives the full column and
preserves any index-dependent property of these observations. -/
theorem rootLogColumn_of_entries (x : Int) (roots : List DyadicBracket) (terms bits : Nat)
    (P : Nat → Int → Prop)
    (h : ∀ i (hi : i < roots.length), ∃ v, rootLogObservation x roots[i] terms bits = some v ∧ P i v) :
    ∃ logs, rootLogColumn x roots terms bits = some logs ∧
      ∀ i < roots.length, ∃ v, logs[i]? = some v ∧ P i v :=
  optionMapM_of_entries (fun q => rootLogObservation x q terms bits) roots P h

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
