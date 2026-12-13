/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncident

/-! # Coordinate order: `coords` is the finite subtype enumeration

For every `h p : ℕ` (all parameters free, nothing hardcoded), and every
decidable predicate `P : Fin h → Prop`, `AdaptiveNativeStrokeIncident.coords P`
- the filtered-`finRange` list of `{i // P i}` used to build the nested
far-rectangle keys `key` / `rowKey` - is a permutation of
`Finset.univ.toList` for the subtype: it lists *exactly* the subtype
elements, each once, in increasing `Fin h` order.  Hence its length is
`Fintype.card {i // P i}`.

Specialising to the support `s : FarRectangles.Support h p`
(`s.val.card = p`) gives the simpable exact lengths used by the stage
routes of chapters 03/04 of `intmult-handoff/completion-proof`:

* active coordinates:      `(coords fun i => i ∈ s.val).length = p`,
* inactive coordinates:    `(coords fun i => i ∉ s.val).length = h - p`,
* active, anchor erased:   `(coords fun i => i ∈ s.val.erase a.val).length = p - 1`
  for `a : s.val` (the anchor `FarRectangles.anchor hp s` is such an `a`),
  stated both for a general `a : s.val` and for the anchor itself.

Finite instances are the explicit `Fintype.subtype` instances over the
support finset, its complement filter, and the erased support finset.
No downstream imports, no Walsh dependency. No `sorry`/`admit`/axioms.
-/

namespace AdaptiveTape.StrokeMinor.CoordOrder

open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor.Incidence

noncomputable section

variable {h p : ℕ} {P : Fin h → Prop} [DecidablePred P]

/-- The `coords` list has no duplicates: it is a filter-map of the
nodup list `List.finRange h` along the injective map `i ↦ ⟨i, _⟩`. -/
theorem nodup_coords : (coords P).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_finRange h)
  intro i j b hi hj
  by_cases hpi : P i
  · by_cases hpj : P j
    · simp [hpi, hpj] at hi hj
      exact Subtype.ext_iff.mp (hi.trans hj.symm)
    · simp [hpi, hpj] at hj
  · simp [hpi] at hi

/-- Generic order theorem: for all `h` and all decidable `P`, `coords P`
is a permutation of `Finset.univ.toList` on `{i // P i}`. -/
theorem coords_perm_univ : (coords P).Perm (Finset.univ.toList : List {i // P i}) := by
  refine List.perm_of_nodup_nodup_toFinset_eq nodup_coords (Finset.nodup_toList _) ?_
  ext j
  simp [List.mem_toFinset, mem_coords j]

/-- Length of `coords P` is the cardinality of the subtype, for any
finite instance on the subtype. -/
theorem coords_length_eq_card [inst : Fintype {i // P i}] :
    (coords P).length = @Fintype.card {i // P i} inst := by
  have hlen := (coords_perm_univ (P := P)).length_eq
  simp only [Finset.length_toList, Finset.card_univ] at hlen
  rw [hlen]
  congr 1
  exact Subsingleton.elim _ _

/-- Specialisation: active coordinates of a support `s` of size `p`
have length exactly `p`. -/
@[simp]
theorem coords_active_length (s : FarRectangles.Support h p) :
    (coords fun i => i ∈ s.val).length = p := by
  have H : ∀ x : Fin h, x ∈ s.val ↔ x ∈ s.val := fun _ => Iff.rfl
  letI : Fintype {i : Fin h // i ∈ s.val} := Fintype.subtype s.val H
  rw [coords_length_eq_card, Fintype.subtype_card s.val H]
  exact s.property

/-- Specialisation: inactive coordinates of a support `s` of size `p`
in `Fin h` have length exactly `h - p`. -/
@[simp]
theorem coords_inactive_length (s : FarRectangles.Support h p) :
    (coords fun i => i ∉ s.val).length = h - p := by
  have H1 : ∀ x : Fin h, x ∈ s.val ↔ x ∈ s.val := fun _ => Iff.rfl
  have H2 : ∀ x : Fin h, x ∈ Finset.univ.filter (fun i => i ∉ s.val) ↔ x ∉ s.val := by
    intro x
    simp
  letI e1 : Fintype {i : Fin h // i ∈ s.val} := Fintype.subtype s.val H1
  letI e2 : Fintype {i : Fin h // i ∉ s.val} :=
    Fintype.subtype (Finset.univ.filter fun i => i ∉ s.val) H2
  rw [coords_length_eq_card]
  have hsum := @Fintype.card_subtype_compl (Fin h) _ (fun i => i ∈ s.val) e1 e2
  rw [Fintype.card_fin, Fintype.subtype_card s.val H1, s.property] at hsum
  omega

/-- Specialisation: active coordinates of a support `s` of size `p`
with one distinguished active element `a` erased (e.g. the anchor)
have length exactly `p - 1`. -/
@[simp]
theorem coords_active_erase_length (s : FarRectangles.Support h p) (a : s.val) :
    (coords fun i => i ∈ s.val.erase a.val).length = p - 1 := by
  have H : ∀ x : Fin h, x ∈ s.val.erase a.val ↔ x ∈ s.val.erase a.val := fun _ => Iff.rfl
  letI : Fintype {i : Fin h // i ∈ s.val.erase a.val} :=
    Fintype.subtype (s.val.erase a.val) H
  rw [coords_length_eq_card, Fintype.subtype_card (s.val.erase a.val) H,
    Finset.card_erase_of_mem a.property, s.property]

/-- Headline form: the anchor-erased active list for a support `s`,
with `hp : 0 < p`, has length exactly `p - 1`. -/
@[simp]
theorem coords_anchor_erase_length {hp : 0 < p} (s : FarRectangles.Support h p) :
    (coords fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val).length = p - 1 :=
  coords_active_erase_length s (FarRectangles.anchor hp s)

#print axioms coords_perm_univ
#print axioms coords_length_eq_card
#print axioms coords_active_length
#print axioms coords_inactive_length
#print axioms coords_active_erase_length
#print axioms coords_anchor_erase_length

end

end AdaptiveTape.StrokeMinor.CoordOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
