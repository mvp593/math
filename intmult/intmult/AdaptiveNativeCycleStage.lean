/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI

namespace AdaptiveTape.NativeCycle

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Padding a list with identities does not change its stage function:
indices inside the list read the same entry, and indices at or beyond
its length read `1` on both sides (the padded entries are `1`). -/
theorem stages_padded {b : ℕ} (l : List (Module.End R M)) :
    stages (b := b) (padded l b) = stages (b := b) l := by
  funext i
  unfold stages padded
  by_cases h : i.val < l.length
  · rw [List.getElem?_append_left h]
  · have hle : l.length ≤ i.val := Nat.le_of_not_lt h
    rw [List.getElem?_append_right hle, List.getElem?_eq_none_iff.mpr hle,
      List.getElem?_replicate]
    split <;> rfl

/-- Alias with the other natural name order. -/
theorem padded_stages {b : ℕ} (l : List (Module.End R M)) :
    stages (b := b) (padded l b) = stages (b := b) l :=
  stages_padded l

/-- Every stage is either the default identity or an actual member of the list. -/
theorem stages_eq_one_or_mem {b : ℕ} (l : List (Module.End R M)) (i : ZMod b) :
    stages (b := b) l i = 1 ∨ stages (b := b) l i ∈ l := by
  unfold stages
  cases h : l[i.val]? with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (List.mem_of_getElem? h)

/-- Stages from two pairwise-commuting lists commute at every pair of
clock positions: a stage outside its list is the identity. -/
theorem commute_stages {b : ℕ} (l r : List (Module.End R M))
    (h : ∀ x ∈ l, ∀ y ∈ r, Commute x y) (i j : ZMod b) :
    Commute (stages (b := b) l i) (stages (b := b) r j) := by
  rcases stages_eq_one_or_mem l i with hl | hl
  · rw [hl]; exact Commute.one_left _
  · rcases stages_eq_one_or_mem r j with hr | hr
    · rw [hr]; exact Commute.one_right _
    · exact h _ hl _ hr

/-- Alias with the other natural name order. -/
theorem stages_commute {b : ℕ} (l r : List (Module.End R M))
    (h : ∀ x ∈ l, ∀ y ∈ r, Commute x y) (i j : ZMod b) :
    Commute (stages (b := b) l i) (stages (b := b) r j) :=
  commute_stages l r h i j

#print axioms stages_padded
#print axioms commute_stages
#print axioms stages_eq_one_or_mem

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
