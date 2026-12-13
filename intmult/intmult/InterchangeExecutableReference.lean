/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeAdaptiveFamily

/-! A deterministic reference selector over an explicitly emitted finite row
list.  The list is part of the computational atlas data; unlike sorting an
arbitrary `Finset`, taking its head does not invoke choice. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace Interchange

/-- Explicit lexicographic-style enumeration of all functions between finite
initial segments.  It is built by a recursive Cartesian product, avoiding
`Fintype.equivFin` and any choice-based Finset listing. -/
def finiteFunctionEnumeration {α : Type} : (n : ℕ) → List α → List (Fin n → α)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, values =>
      values.flatMap fun head =>
        (finiteFunctionEnumeration n values).map fun tail => Fin.cases head tail

theorem finiteFunctionEnumeration_complete {α : Type} (n : ℕ) (values : List α)
    (hvalues : ∀ x, x ∈ values) (f : Fin n → α) :
    f ∈ finiteFunctionEnumeration n values := by
  induction n with
  | zero =>
      have hf : f = (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      simp [finiteFunctionEnumeration, hf]
  | succ n ih =>
      have hf : f = Fin.cases (f 0) (fun i => f i.succ) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      rw [hf]
      apply List.mem_flatMap.mpr
      refine ⟨f 0, hvalues _, ?_⟩
      apply List.mem_map.mpr
      exact ⟨(fun i => f i.succ), ih _, rfl⟩

theorem finiteFunctionEnumeration_length {α : Type} (n : ℕ) (values : List α) :
    (finiteFunctionEnumeration n values).length = values.length^n := by
  induction n with
  | zero => simp [finiteFunctionEnumeration]
  | succ n ih =>
      simp [finiteFunctionEnumeration, List.length_flatMap, ih, Nat.pow_succ,
        Nat.mul_comm]

/-- Effective enumeration of the Hamming words used by the atlas. -/
def hammingWordEnumeration (p q : ℕ) : List (Word p q) :=
  finiteFunctionEnumeration (2 * p - 1) (List.finRange q)

theorem hammingWordEnumeration_complete (p q : ℕ) (w : Word p q) :
    w ∈ hammingWordEnumeration p q := by
  exact finiteFunctionEnumeration_complete (2 * p - 1) (List.finRange q)
    (List.mem_finRange) w

theorem hammingWordEnumeration_length (p q : ℕ) :
    (hammingWordEnumeration p q).length = q^(2 * p - 1) := by
  simpa [hammingWordEnumeration] using
    (finiteFunctionEnumeration_length (2 * p - 1) (List.finRange q))

/-- Enumerate all labels by a Cartesian product of the explicit word list. -/
def hammingLabelEnumeration (p q : ℕ) : List (Label p q) :=
  finiteFunctionEnumeration (2 * p - 1) (hammingWordEnumeration p q)

theorem hammingLabelEnumeration_complete (p q : ℕ) (v : Label p q) :
    v ∈ hammingLabelEnumeration p q := by
  exact finiteFunctionEnumeration_complete (2 * p - 1)
    (hammingWordEnumeration p q) (hammingWordEnumeration_complete p q) v

theorem hammingLabelEnumeration_length (p q : ℕ) :
    (hammingLabelEnumeration p q).length =
      (q^(2 * p - 1))^(2 * p - 1) := by
  rw [hammingLabelEnumeration, finiteFunctionEnumeration_length,
    hammingWordEnumeration_length]

/-- Inject one source label into its certified rectangle point. -/
def sourcePoint? {L : Type} [DecidableEq L] (r : Rectangle L) (u : L) :
    Option (RectanglePoint r) :=
  if hu : u ∈ r.sources then some ⟨(false, u), by simpa [hu]⟩ else none

/-- Inject one destination label into its certified rectangle point. -/
def destinationPoint? {L : Type} [DecidableEq L] (r : Rectangle L) (u : L) :
    Option (RectanglePoint r) :=
  if hu : u ∈ r.destinations then some ⟨(true, u), by simpa [hu]⟩ else none

/-- Enumerate the points of one rectangle from an explicitly emitted label
list.  Membership tests against the two rectangle sides are decidable, so this
builder is executable and never converts a `Finset` to a list by choice. -/
def rectanglePointsFromLabels {L : Type} [DecidableEq L]
    (r : Rectangle L) (labels : List L) : List (RectanglePoint r) :=
  (labels.filterMap (sourcePoint? r)) ++ (labels.filterMap (destinationPoint? r))

theorem mem_rectanglePointsFromLabels {L : Type} [DecidableEq L]
    (r : Rectangle L) (labels : List L) (hcomplete : ∀ u, u ∈ labels)
    (x : RectanglePoint r) : x ∈ rectanglePointsFromLabels r labels := by
  rcases x with ⟨⟨side, u⟩, hu⟩
  cases side
  · have hs : u ∈ r.sources := by simpa using hu
    simp [rectanglePointsFromLabels, sourcePoint?, destinationPoint?, hcomplete u, hs]
  · have hd : u ∈ r.destinations := by simpa using hu
    simp [rectanglePointsFromLabels, sourcePoint?, destinationPoint?, hcomplete u, hd]

private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hfx : f x <;> simp [List.filterMap_cons, hfx] <;> omega

theorem rectanglePointsFromLabels_length_le {L : Type} [DecidableEq L]
    (r : Rectangle L) (labels : List L) :
    (rectanglePointsFromLabels r labels).length ≤ 2 * labels.length := by
  have hs := length_filterMap_le
    (sourcePoint? r) labels
  have hd := length_filterMap_le
    (destinationPoint? r) labels
  simp only [rectanglePointsFromLabels, List.length_append]
  omega

theorem rectanglePointsFromLabels_ne_nil {L : Type} [DecidableEq L]
    (r : Rectangle L) (labels : List L) (hcomplete : ∀ u, u ∈ labels)
    (hpoints : Nonempty (RectanglePoint r)) :
    rectanglePointsFromLabels r labels ≠ [] := by
  intro hempty
  obtain ⟨x⟩ := hpoints
  have hx := mem_rectanglePointsFromLabels r labels hcomplete x
  simpa [hempty] using hx

/-- Rectangle-point candidates for an explicitly emitted Hamming rectangle. -/
def hammingRectanglePointEnumeration {p q : ℕ}
    (r : Rectangle (Label p q)) : List (RectanglePoint r) :=
  rectanglePointsFromLabels r (hammingLabelEnumeration p q)

theorem hammingRectanglePointEnumeration_ne_nil {p q : ℕ}
    (r : Rectangle (Label p q))
    (hpoints : Nonempty (RectanglePoint r)) :
    hammingRectanglePointEnumeration r ≠ [] := by
  apply rectanglePointsFromLabels_ne_nil
  · intro u
    exact hammingLabelEnumeration_complete p q u
  · exact hpoints

/-- First row in the emitted atlas enumeration. -/
def firstListedReference? {I : Type} (rows : List I) : Option I := rows.head?

theorem firstListedReference?_some {I : Type} (rows : List I) (hrows : rows ≠ []) :
    ∃ i, firstListedReference? rows = some i := by
  cases rows with
  | nil => contradiction
  | cons i rest => exact ⟨i, rfl⟩

/-- The actual hamming-rectangle reference selector.  Its computation is a
head operation on the explicit word-generated row list. -/
def hammingRectangleReference? {p q : ℕ}
    (r : Rectangle (Label p q)) : Option (RectanglePoint r) :=
  firstListedReference? (hammingRectanglePointEnumeration r)

theorem hammingRectangleReference?_some {p q : ℕ}
    (r : Rectangle (Label p q)) (hpoints : Nonempty (RectanglePoint r)) :
    ∃ ref, hammingRectangleReference? r = some ref := by
  apply firstListedReference?_some
  exact hammingRectanglePointEnumeration_ne_nil r hpoints

theorem firstListedReference?_mem {I : Type} (rows : List I) (i : I)
    (hi : firstListedReference? rows = some i) : i ∈ rows := by
  cases rows with
  | nil => simp [firstListedReference?] at hi
  | cons x xs =>
      have hxi : x = i := by simpa [firstListedReference?] using hi
      subst i
      simp

/-- Feed the deterministic reference into the exact pinned Gram and
rectangle-address route.  All matrix data below this selector agree with the
existing `rectangle_address_diagram` specification. -/
theorem listedReference_rectangle_address_diagram
    {h : ℕ} {U I : Type} [Fintype U] [DecidableEq U]
    (far : U → U → Prop) [DecidableRel far] (p : ℕ) (hp : 0 < p)
    (hir : ∀ u, ¬ far u u) (labels : I → Fin h → U) (side : I → Bool)
    (rows : List I)
    (counts : ∀ i j, (Finset.univ.filter fun k => far (labels i k) (labels j k)).card =
      if side i = side j then 0 else p) (ref : I)
    (_href : firstListedReference? rows = some ref) :
    ∃ c e : ℕ, c + e = h * Fintype.card U ∧
      ∃ (common : (Fin (c + (2 + e)) → ℚ) ≃ₗ[ℚ]
          Fin (h * Fintype.card U + 2) → ℚ)
        (prepare : I → (Fin (h * Fintype.card U) → ℚ) ≃ₗ[ℚ] Fin (c + e) → ℚ)
        (G : I → Matrix (Fin 2) (Fin c) ℚ)
        (D : I → Matrix (Fin e) (Fin 2) ℚ),
        ∀ i, preparedQuery (prepare i) ≪≫ₗ
          (endpointAddress (G i) (D i) ≪≫ₗ common) =
            labelAddress far p hp hir (labels i) (side i) := by
  exact rectangle_address_diagram far p hp hir labels side ref
    (gram_rectangle_layout far hp labels side ref counts)

end Interchange
end NearSquareRoot
end Computability
end OAI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
