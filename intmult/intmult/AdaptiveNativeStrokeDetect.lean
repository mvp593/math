/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor

open Matrix OAI.Computability.NearSquareRoot.Interchange

variable {L K : Type} [Field K] {n : ℕ} (A : Matrix L L K)
  (c : MinorROM.Code L K n) [DecidableEq K]

/-- The residual vanishes exactly when the current factorization reproduces `A`. -/
theorem residual_eq_zero_iff_factor :
    residual A c = 0 ↔
      A.submatrix id c.col * c.middle * A.submatrix c.row id = A := by
  unfold residual
  rw [sub_eq_zero, eq_comm]

/-- With a covering order, the search finds nothing iff the residual is zero. -/
theorem locate_none (order : List L) (h : ∀ x, x ∈ order) :
    locate A c order = none ↔ residual A c = 0 := by
  constructor
  · intro hloc
    ext x y
    have hmem : (x, y) ∈ order.product order := by
      simp only [List.product, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨x, h x, y, h y, rfl, rfl⟩
    have hx := (List.find?_eq_none.mp hloc) (x, y) hmem
    simp only [ne_eq] at hx
    simpa using hx
  · intro hz
    rw [locate, List.find?_eq_none]
    intro ij hij
    have hxy : residual A c ij.1 ij.2 = 0 := by
      have := congrFun (congrFun hz ij.1) ij.2
      simpa using this
    simp [hxy]

/-- Any located pair is a genuine nonzero residual entry. -/
theorem locate_some (order : List L) {x y : L}
    (h : locate A c order = some (x, y)) :
    residual A c x y ≠ 0 := by
  have hloc : (order.product order).find?
      (fun ij => decide (residual A c ij.1 ij.2 ≠ 0)) = some (x, y) := h
  obtain ⟨hp, -⟩ := List.find?_eq_some_iff_append.mp hloc
  simpa using hp

/-- Under soundness and injectivity of the selected rows/columns, canonical
validity is exactly the absence of a located residual entry, provided the
order covers every label. -/
theorem valid_iff_locate_none [DecidableEq L] [Fintype L] (order : List L)
    (horder : ∀ x, x ∈ order) (hsound : Sound A c)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col) :
    MinorROM.valid A c = true ↔ locate A c order = none := by
  rw [MinorROM.valid_iff, locate_none A c order horder,
    residual_eq_zero_iff_factor]
  constructor
  · rintro ⟨-, -, -, hfactor⟩
    exact hfactor
  · intro hfactor
    exact ⟨hrow, hcol, hsound, hfactor⟩

/-- The same conditional equivalence stated directly for the residual. -/
theorem locate_none_iff_residual_eq_zero (order : List L) (horder : ∀ x, x ∈ order)
    (hsound : Sound A c) (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) :
    locate A c order = none ↔ residual A c = 0 :=
  locate_none A c order horder

#print axioms locate_none
#print axioms locate_some
#print axioms valid_iff_locate_none
#print axioms locate_none_iff_residual_eq_zero

end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
