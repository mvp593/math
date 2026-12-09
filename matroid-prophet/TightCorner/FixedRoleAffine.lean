/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import TightCorner.RetainedReconstruction
import TightCorner.PairedPivotAffine

/-! Freeze the affine functions before focal masks are exposed (Chen §5).
A common retained movable set, not a common timing, determines each support.
The coefficients and old scores must also be fixed; ranks in the chronological
ordering alone are *not* suitable affine coefficients. -/

namespace TightCorner
open scoped BigOperators
open OAI.MatroidProphet.Pivots

/-- Admissible orders for one fixed role assignment. The two movable retention sets
can differ, and the old order is required to stay unchanged within each stream. -/
def FixedRoleLayout {α : Type*} [Fintype α] {r q : ℕ} (M : Fin 2 → Matroid α) (b : Fin 2 → ℕ → α)
    (a : Fin 2 → Fin q → α) (keep : Fin 2 → Finset (Fin q))
    (time : Fin 2 → Occurrence r q → ℕ) : Prop :=
  (∀ s, Function.Injective (time s)) ∧ (∀ s, OldOrdered (time s)) ∧
    ∀ s j, Sum.inr j ∈ retained (M s) (b s) (a s) (time s) ↔ j ∈ keep s

private theorem retained_eq_of_fixedRoleLayout {α : Type*} [Fintype α] [DecidableEq α]
    {r q : ℕ} (M : Fin 2 → Matroid α) (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (keep : Fin 2 → Finset (Fin q)) (t u : Fin 2 → Occurrence r q → ℕ)
    (ht : FixedRoleLayout M b a keep t) (hu : FixedRoleLayout M b a keep u) (s : Fin 2) :
    retained (M s) (b s) (a s) (t s) = retained (M s) (b s) (a s) (u s) := by
  have hm (j : Fin q) := (ht.2.2 s j).trans (hu.2.2 s j).symm
  ext o
  cases o with
  | inr j => exact hm j
  | inl i =>
    exact retained_old_eq_of_movable_eq (M s) (b s) (a s) (t s) (u s)
      (hground s) (hground s) (ht.1 s) (hu.1 s) (ht.2.1 s) (hu.2.1 s) hm i

/-- One fixed pair of supports works for all compatible chronological orders.
For every realized stream the score powers need only match on retained occurrences.
The affine dimension `d` counts shared score variables, not all movable occurrences. -/
theorem fixedRole_affine_supports {α : Type*} [Fintype α] [DecidableEq α]
    {r q n d : ℕ} (M : Fin 2 → Matroid α) (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (test : Fin 2 → Fin n → α)
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (keep : Fin 2 → Finset (Fin q)) (coord : Fin 2 → Occurrence r q → Option (Fin d))
    (coef old : Fin 2 → Occurrence r q → ℝ) :
    ∃ S : Fin 2 → Fin n → Finset (Occurrence r q),
      ∀ (time : Fin 2 → Occurrence r q → ℕ), FixedRoleLayout M b a keep time →
        ∀ (R : Fin 2 → Finset (Fin n)) (x : Fin d → ℝ) (pivot : Fin 2 → Fin n → Occurrence r q)
          (exponent : Fin 2 → Occurrence r q → ℕ),
        (∀ s i, IsPivot (M s) (occurrenceLabel (b s) (a s)) (time s) (test s i) (pivot s i)) →
        (∀ s (o p : Occurrence r q), time s o < time s p → exponent s o < exponent s p) →
        (∀ s o, o ∈ retained (M s) (b s) (a s) (time s) →
          |pairedPivotScore coord coef old x s o| = 2 ^ exponent s o) →
        (∀ s i, if i ∈ R s then 0 < pairedPivotScore coord coef old x s (pivot s i)
          else pairedPivotScore coord coef old x s (pivot s i) < 0) →
        (∀ s i, pairedPivotLinear S coord coef s i x + pairedPivotConstant S coord old s i ≠ 0) ∧
          ∀ i, i ∈ R 0 ∩ R 1 ↔
            0 < pairedPivotLinear S coord coef 0 i x + pairedPivotConstant S coord old 0 i ∧
            0 < pairedPivotLinear S coord coef 1 i x + pairedPivotConstant S coord old 1 i := by
  classical
  by_cases h : ∃ t, FixedRoleLayout M b a keep t
  · obtain ⟨base, hbase⟩ := h
    let S : Fin 2 → Fin n → Finset (Occurrence r q) := fun s i =>
      occurrenceSupport (M s) (occurrenceLabel (b s) (a s))
        (retained (M s) (b s) (a s) (base s)) (test s i)
    refine ⟨S, ?_⟩
    intro time ht R x pivot exponent hp hlt hscore hmark
    have hs (s : Fin 2) (i : Fin n) : S s i = occurrenceSupport (M s)
        (occurrenceLabel (b s) (a s)) (retained (M s) (b s) (a s) (time s)) (test s i) := by
      dsimp only [S]
      rw [retained_eq_of_fixedRoleLayout M b a hground keep base time hbase ht s]
    have hraw (s : Fin 2) (i : Fin n) : pivot s i ∈ S s i ∧
        ∀ o ∈ S s i, time s o ≤ time s (pivot s i) := by
      rw [hs]
      exact pivot_mem_support_and_max (M s) (occurrenceLabel (b s) (a s)) (time s)
        (hground s) (ht.1 s) (hp s i)
    have hdom (s : Fin 2) (i : Fin n) :
        (∑ o ∈ (S s i).erase (pivot s i), |pairedPivotScore coord coef old x s o|) <
          |pairedPivotScore coord coef old x s (pivot s i)| := by
      have he (o) (ho : o ∈ S s i) := hscore s o (by
        rw [hs] at ho
        exact (mem_occurrenceSupport.mp ho).1)
      calc
        _ = ∑ o ∈ (S s i).erase (pivot s i), (2 : ℝ) ^ exponent s o :=
          Finset.sum_congr rfl (fun o ho => he o (Finset.mem_of_mem_erase ho))
        _ = ∑ j ∈ ((S s i).erase (pivot s i)).image (exponent s), (2 : ℝ) ^ j := by
          rw [Finset.sum_image]
          intro o _ p _ heq
          rcases lt_trichotomy (time s o) (time s p) with hlt' | he' | hgt'
          · exact False.elim ((hlt s o p hlt').ne heq)
          · exact ht.1 s he'
          · exact False.elim ((hlt s p o hgt').ne heq.symm)
        _ < (2 : ℝ) ^ exponent s (pivot s i) := by
          apply sum_two_pow_lt
          intro j hj
          obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
          refine hlt s o (pivot s i) (lt_of_le_of_ne ((hraw s i).2 o (Finset.mem_of_mem_erase ho)) ?_)
          exact fun htime => Finset.ne_of_mem_erase ho (ht.1 s htime)
        _ = _ := (he _ (hraw s i).1).symm
    have hsign (s : Fin 2) (i : Fin n) :
        if i ∈ R s then 0 < pairedPivotLinear S coord coef s i x + pairedPivotConstant S coord old s i
        else pairedPivotLinear S coord coef s i x + pairedPivotConstant S coord old s i < 0 := by
      rw [← pairedPivot_score_sum_eq S coord coef old x s i]
      by_cases hi : i ∈ R s
      · rw [if_pos hi]
        exact (sum_positive_iff_pivot_positive (S s i) (pairedPivotScore coord coef old x s)
          (hraw s i).1 (hdom s i)).mpr (by simpa only [if_pos hi] using hmark s i)
      · rw [if_neg hi]
        exact (sum_negative_iff_pivot_negative (S s i) (pairedPivotScore coord coef old x s)
          (hraw s i).1 (hdom s i)).mpr (by simpa only [if_neg hi] using hmark s i)
    exact pairedPositiveIntersection_affine_spec
      (fun p => pairedPivotLinear S coord coef p.1 p.2)
      (fun p => pairedPivotConstant S coord old p.1 p.2) R x hsign
  · exact ⟨fun _ _ => ∅, fun time ht => (h ⟨time, ht⟩).elim⟩

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
