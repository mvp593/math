/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.List.Sublists

namespace IntegerFactoring

/-- Count the recursive visits of the selection tree, including empty branches. -/
def minorEnumerationCalls : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, w + 1 => minorEnumerationCalls d w + minorEnumerationCalls (d + 1) w + 1

private theorem minorEnumerationCalls_pos (d w : Nat) : 0 < minorEnumerationCalls d w := by
  cases d <;> cases w <;> simp [minorEnumerationCalls]

-- A task records the number still to select, the remaining columns, and
-- the already selected prefix in reverse order.
abbrev MinorSelectionTask := Nat × List Nat × List Nat
abbrev MinorSweepState := List MinorSelectionTask ⊕ List Nat

/-- Try the exclusion branch first, as in `List.sublistsLen`. A successful
selection replaces the pending stack and subsequent steps leave it alone. -/
def minorSweepStep (visit : List Nat → Option Nat) : MinorSweepState → MinorSweepState
  | .inl [] => .inl []
  | .inl ((0, _, chosen) :: rest) =>
      if (visit chosen.reverse).isSome then .inr chosen.reverse else .inl rest
  | .inl ((_ + 1, [], _) :: rest) => .inl rest
  | .inl ((k + 1, a :: remaining, chosen) :: rest) =>
      .inl ((k + 1, remaining, chosen) :: (k, remaining, a :: chosen) :: rest)
  | .inr selected => .inr selected

/-- Return the first successful visit within the supplied number of slots.
The column list and the slots are explicit inputs to the machine. -/
def minorSweep (visit : List Nat → Option Nat) (dimension : Nat)
    (columns : List Nat) (slots : List Unit) : Option Nat :=
  (slots.foldl (fun s _ => minorSweepStep visit s) (.inl [(dimension, columns, [])])).elim
    (fun _ => none) visit

private def taskSelections (task : MinorSelectionTask) : List (List Nat) :=
  (task.2.1.sublistsLen task.1).map (fun tail => task.2.2.reverse ++ tail)

private def minorSweepValue (visit : List Nat → Option Nat) : MinorSweepState → Option Nat
  | .inl rest => (rest.flatMap taskSelections).findSome? visit
  | .inr selected => visit selected

private theorem taskSelections_cons (k a : Nat) (remaining chosen : List Nat) :
    taskSelections (k + 1, a :: remaining, chosen) =
      taskSelections (k + 1, remaining, chosen) ++ taskSelections (k, remaining, a :: chosen) := by
  simp only [taskSelections, List.sublistsLen_succ_cons, List.map_append, List.map_map,
    Function.comp_def, List.reverse_cons, List.append_assoc] <;> rfl

private theorem minorSweepStep_preserves (visit : List Nat → Option Nat) (state : MinorSweepState) :
    minorSweepValue visit (minorSweepStep visit state) = minorSweepValue visit state := by
  rcases state with pending | selected
  · rcases pending with _ | ⟨⟨k, remaining, chosen⟩, rest⟩
    · rfl
    · cases k with
      | zero =>
        cases hv : visit chosen.reverse <;>
          simp [minorSweepStep, minorSweepValue, taskSelections, hv]
      | succ k =>
        cases remaining with
        | nil => simp [minorSweepStep, minorSweepValue, taskSelections]
        | cons a remaining =>
          simp only [minorSweepStep, minorSweepValue, List.flatMap_cons, taskSelections_cons, List.append_assoc]
  · rfl

private def taskWork (task : MinorSelectionTask) : Nat :=
  minorEnumerationCalls task.1 task.2.1.length

private def minorSweepWork : MinorSweepState → Nat
  | .inl rest => (rest.map taskWork).sum
  | .inr _ => 0

private theorem minorSweepStep_work (visit : List Nat → Option Nat) (state : MinorSweepState) :
    minorSweepWork (minorSweepStep visit state) ≤ minorSweepWork state - 1 := by
  rcases state with pending | selected
  · rcases pending with _ | ⟨⟨k, remaining, chosen⟩, rest⟩
    · simp [minorSweepStep, minorSweepWork]
    · cases k with
      | zero =>
        cases hv : visit chosen.reverse <;>
          simp [minorSweepStep, minorSweepWork, taskWork, minorEnumerationCalls, hv] <;> omega
      | succ k =>
        cases remaining <;>
          simp [minorSweepStep, minorSweepWork, taskWork, minorEnumerationCalls] <;> omega
  · simp [minorSweepStep, minorSweepWork]

private theorem minorSweepValue_fold (visit : List Nat → Option Nat) (slots : List Unit) (s : MinorSweepState) :
    minorSweepValue visit (slots.foldl (fun t _ => minorSweepStep visit t) s) = minorSweepValue visit s := by
  induction slots generalizing s with
  | nil => rfl
  | cons _ rest ih =>
    exact (ih (minorSweepStep visit s)).trans (minorSweepStep_preserves visit s)

private theorem minorSweepWork_fold (visit : List Nat → Option Nat) (slots : List Unit) (s : MinorSweepState) :
    minorSweepWork (slots.foldl (fun t _ => minorSweepStep visit t) s) ≤ minorSweepWork s - slots.length := by
  induction slots generalizing s with
  | nil => simp
  | cons _ rest ih =>
    have h := (ih (minorSweepStep visit s)).trans
      (Nat.sub_le_sub_right (minorSweepStep_work visit s) rest.length)
    simpa only [List.foldl_cons, List.length_cons, Nat.sub_sub, Nat.add_comm] using h

theorem minorSweep_eq_findSome (visit : List Nat → Option Nat) (dimension : Nat)
    (columns : List Nat) (slots : List Unit)
    (hfuel : minorEnumerationCalls dimension columns.length ≤ slots.length) :
    minorSweep visit dimension columns slots = (columns.sublistsLen dimension).findSome? visit := by
  let s : MinorSweepState := .inl [(dimension, columns, [])]
  let out := slots.foldl (fun t _ => minorSweepStep visit t) s
  have hinit : minorSweepWork s = minorEnumerationCalls dimension columns.length := by
    simp [s, minorSweepWork, taskWork]
  have hz : minorSweepWork out = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := minorSweepWork_fold visit slots s
    rwa [hinit, Nat.sub_eq_zero_of_le hfuel] at h
  have hv : minorSweepValue visit out = (columns.sublistsLen dimension).findSome? visit := by
    simpa [s, minorSweepValue, taskSelections] using minorSweepValue_fold visit slots s
  change out.elim (fun _ => none) visit = _
  rw [← hv]
  rcases out with pending | selected
  · rcases pending with _ | ⟨task, rest⟩
    · rfl
    · have hp := minorEnumerationCalls_pos task.1 task.2.1.length
      simp only [minorSweepWork, List.map_cons, List.sum_cons, taskWork] at hz
      omega
  · rfl

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
