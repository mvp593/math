/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeRadix
import AdaptiveNativeCycleABI

open AdaptiveTape.NativePairLoop.Path AdaptiveTape.NativeLarge AdaptiveTape.NativeCycle

namespace AdaptiveTape.NativeSite

/-- Computable split of a tile list `ts` at the first entry whose first
component is `id`.  Returns `some (l, b, r)` when that entry is `(id, b)`,
with `l` the entries before it and `r` the entries after it; returns
`none` when no entry has first component `id`.  This locates a sum node
of a pencil formula (completion-proof chapters 03–04) inside the preorder
tile list; under the nodup hypothesis on `ts.map Prod.fst` there is at
most one such entry, so the split is the unique decomposition
`ts = l ++ (id, b) :: r`. -/
def splitAtId : List (ℕ × ℕ) → ℕ → Option (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ))
  | [], _ => none
  | (i, b) :: ts, id =>
      if i = id then some ([], b, ts)
      else (splitAtId ts id).map (fun (l, b', r) => ((i, b) :: l, b', r))

/-- Soundness of a successful split, with no nodup hypothesis: the pieces
reassemble `ts`, and no entry of the left piece has first component `id`
(the split is at the *first* such entry). -/
theorem splitAtId_some_spec {ts : List (ℕ × ℕ)} {id b : ℕ}
    {l r : List (ℕ × ℕ)} (h : splitAtId ts id = some (l, b, r)) :
    ts = l ++ (id, b) :: r ∧ ∀ x ∈ l, x.1 ≠ id := by
  induction ts generalizing l b r with
  | nil => simp [splitAtId] at h
  | cons x ts ih =>
    obtain ⟨i, b₀⟩ := x
    by_cases hi : i = id
    · subst hi
      simp [splitAtId] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, by simp⟩
    · have hmap : (splitAtId ts id).map
          (fun (l, b', r) => ((i, b₀) :: l, b', r)) = some (l, b, r) := by
        simpa [splitAtId, hi] using h
      obtain ⟨⟨l', b', r'⟩, hts, hdecomp⟩ := Option.map_eq_some_iff.mp hmap
      simp only [Prod.mk.injEq] at hdecomp
      obtain ⟨rfl, rfl, rfl⟩ := hdecomp
      obtain ⟨hts2, hl'⟩ := ih hts
      refine ⟨?_, ?_⟩
      · rw [hts2]; simp
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hi
        · exact hl' x hx

/-- Completeness of a successful split, with no nodup hypothesis: any
decomposition `ts = l ++ (id, b) :: r` in which `id` does not occur in
the left piece is exactly the decomposition returned by `splitAtId`. -/
theorem splitAtId_of_append {l r : List (ℕ × ℕ)} {id b : ℕ}
    (hnotin : id ∉ l.map Prod.fst) :
    splitAtId (l ++ (id, b) :: r) id = some (l, b, r) := by
  induction l with
  | nil => simp [splitAtId]
  | cons x l ih =>
    obtain ⟨i, b₀⟩ := x
    have hi : i ≠ id := by
      intro h_eq
      exact hnotin (by simp [h_eq])
    have htail : id ∉ l.map Prod.fst := by
      intro hm
      exact hnotin (by simp [hm])
    simp [splitAtId, hi, ih htail]

/-- Unconditional characterisation of `splitAtId ts id = some (l, b, r)`. -/
theorem splitAtId_eq_some_iff {ts : List (ℕ × ℕ)} {id b : ℕ}
    {l r : List (ℕ × ℕ)} :
    splitAtId ts id = some (l, b, r) ↔
      ts = l ++ (id, b) :: r ∧ id ∉ l.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨hts, hl⟩ := splitAtId_some_spec h
    refine ⟨hts, ?_⟩
    rw [List.mem_map]
    rintro ⟨x, hx, hx1⟩
    exact hl x hx hx1
  · rintro ⟨hts, hnotin⟩
    rw [hts]
    exact splitAtId_of_append hnotin

/-- `splitAtId ts id = none` iff `id` is absent from `ts`. -/
theorem splitAtId_eq_none_iff (ts : List (ℕ × ℕ)) (id : ℕ) :
    splitAtId ts id = none ↔ id ∉ ts.map Prod.fst := by
  induction ts with
  | nil => simp [splitAtId]
  | cons x ts ih =>
    obtain ⟨i, b₀⟩ := x
    by_cases hi : i = id
    · subst hi; simp [splitAtId]
    · simp [splitAtId, hi, Ne.symm hi, ih]

/-- Under the nodup hypothesis on the first components, the split is
exactly the (unique) decomposition `ts = l ++ (id, b) :: r`. -/
theorem splitAtId_eq_some_iff_of_nodup {ts : List (ℕ × ℕ)} {id b : ℕ}
    {l r : List (ℕ × ℕ)} (hnd : (ts.map Prod.fst).Nodup) :
    splitAtId ts id = some (l, b, r) ↔ ts = l ++ (id, b) :: r := by
  constructor
  · intro h
    exact (splitAtId_some_spec h).1
  · intro hts
    rw [hts] at hnd
    simp only [List.map_append, List.map_cons] at hnd
    have hdij := (List.nodup_append'.mp hnd).2.2
    rw [hts]
    apply splitAtId_of_append
    intro hmem
    exact List.disjoint_left.mp hdij hmem (List.mem_cons_self)

#print axioms splitAtId_eq_some_iff
#print axioms splitAtId_eq_none_iff
#print axioms splitAtId_eq_some_iff_of_nodup

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
