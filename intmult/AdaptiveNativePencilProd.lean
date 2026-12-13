/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilTree

namespace AdaptiveTape.NativePairLoop.Path

namespace Formula

/-- Every clause of a formula ends by the formula's `stageLen`. -/
theorem clause_hi_le_stageLen (f : Formula) (q : ℕ) :
    ∀ x ∈ f.clauses q, x.hi ≤ f.stageLen := by
  induction f with
  | leaf cs =>
    intro x hx
    simp only [clauses, List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    simp [stageLen]
  | prod u v hu hv =>
    intro x hx
    simp only [clauses, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have h := hu x hx
      simp only [stageLen]
      omega
    · have h := hv y hy
      simp only [Clause.offset, stageLen]
      omega
  | sum id b u v hu hv =>
    intro x hx
    simp only [clauses, List.mem_append, List.mem_map] at hx
    rcases hx with hx | hx <;>
      · obtain ⟨y, -, rfl⟩ := hx
        simp [decorate, stageLen]

/-- Filtering a list by a predicate that is false on every element gives `[]`. -/
theorem filter_eq_nil_of_forall_false {p : Clause → Bool} (l : List Clause)
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    have hys := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    simp [hy, hys]

/-- A shifted clause is inactive before the shift. -/
theorem filter_map_offset_eq_nil_of_lt {n s : ℕ} (hs : s < n) (l : List Clause) :
    (l.map (Clause.offset n)).filter (Clause.active s) = [] := by
  apply filter_eq_nil_of_forall_false
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have hnot : ¬ (n + y.lo ≤ s ∧ s < n + y.hi) := fun hh => by omega
  simp [Clause.active, Clause.offset, hnot]

/-- Active shifted clauses, read at `s ≥ n`, are the clauses active at `s - n`. -/
theorem map_ops_filter_map_offset {n s : ℕ} (hs : n ≤ s) (l : List Clause) :
    ((l.map (Clause.offset n)).filter (Clause.active s)).map Clause.ops =
      (l.filter (Clause.active (s - n))).map Clause.ops := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : Clause.active (s - n) y = true
    · have h1 : y.lo ≤ s - n ∧ s - n < y.hi := by
        simpa [Clause.active] using h
      have h' : Clause.active s (Clause.offset n y) = true := by
        have hh : n + y.lo ≤ s ∧ s < n + y.hi := ⟨by omega, by omega⟩
        simp [Clause.active, Clause.offset, hh]
      simp only [List.map_cons]
      rw [List.filter_cons_of_pos h', List.filter_cons_of_pos h]
      simp only [List.map_cons, ih]
      rfl
    · have h1 : ¬ (y.lo ≤ s - n ∧ s - n < y.hi) := by
        simpa [Clause.active] using h
      have h' : Clause.active s (Clause.offset n y) = false := by
        have hh : ¬ (n + y.lo ≤ s ∧ s < n + y.hi) := by
          intro h2; exact h1 ⟨by omega, by omega⟩
        simp [Clause.active, Clause.offset, hh]
      simp [h, h', ih]

/-- No clause is active at or beyond the formula's `stageLen`. -/
theorem paths_eq_nil_of_stageLen_le (f : Formula) {s : ℕ}
    (hs : f.stageLen ≤ s) (q : ℕ) : f.paths s q = [] := by
  unfold paths
  have h : (f.clauses q).filter (Clause.active s) = [] := by
    apply filter_eq_nil_of_forall_false
    intro x hx
    have hhi := clause_hi_le_stageLen f q x hx
    simp [Clause.active]
    omega
  rw [h]
  rfl

/-- Paths through a product lie in the left factor before its stage length,
and in the (shifted) right factor afterwards. -/
theorem paths_prod (u v : Formula) (s q : ℕ) :
    (Formula.prod u v).paths s q =
      if s < u.stageLen then u.paths s q else v.paths (s - u.stageLen) q := by
  unfold paths
  simp only [clauses, List.filter_append, List.map_append]
  by_cases hs : s < u.stageLen
  · rw [if_pos hs]
    have hright : ((v.clauses q).map (Clause.offset u.stageLen)).filter
        (Clause.active s) = [] :=
      filter_map_offset_eq_nil_of_lt hs _
    rw [hright]
    simp
  · rw [if_neg hs]
    have hs' : u.stageLen ≤ s := Nat.le_of_not_lt hs
    have hleft : (u.clauses q).filter (Clause.active s) = [] :=
      filter_eq_nil_of_forall_false _ (fun x hx => by
        have hhi := clause_hi_le_stageLen u q x hx
        simp [Clause.active]
        omega)
    rw [hleft, map_ops_filter_map_offset hs']
    simp

/-- At stage `0`, a leaf contributes its coefficients for `q`, in order. -/
theorem paths_leaf_zero (cs : List (ℕ × ℤ)) (q : ℕ) :
    (Formula.leaf cs).paths 0 q =
      (cs.filter fun c => c.1 = q).map fun c => [Tok.coeff c.1 c.2] := by
  unfold paths
  simp only [clauses]
  have hall : ∀ x ∈ (cs.filter fun c => c.1 = q).map
      (fun c => (⟨0, 1, [Tok.coeff c.1 c.2]⟩ : Clause)),
      Clause.active 0 x = true := by
    intro x hx
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨c, -, rfl⟩ := hx
    simp [Clause.active]
  rw [List.filter_eq_self.mpr hall]
  simp only [List.map_map, Function.comp_def]

#print axioms clause_hi_le_stageLen
#print axioms paths_eq_nil_of_stageLen_le
#print axioms paths_prod
#print axioms paths_leaf_zero

end Formula

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
