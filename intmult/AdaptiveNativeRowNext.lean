/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# `Poly nextRow` for the native next-row step

Per chapters 03 (§§1–4: exact monic-division predictor step) and 04
(§§1–2: actual stage trace) of `intmult-handoff/completion-proof`, this
file proves polynomiality of the ABI `nextRow` step
(`AdaptiveNativePolyABI`) by branching on the `active` guard:

* `lcT` is `Poly`: it is `atT` (from `AdaptiveNativePolyAt`) applied to
  `(r, leadT r)`, with `leadT` from `AdaptiveNativePolyLead`.
* `diffT` (uncurried) is `Poly`: it is `subTally` (from
  `AdaptiveNativePriceStep`) applied to `(leadT r, leadT g)`.
* `active` is `Poly`: conjunction of `0 < q.1.length`, equality of the
  two row lengths, and `(leadT q.2.1).length ≤ (leadT q.2.2).length`,
  realised with the length comparisons `Iter.small` / `Iter.linked`
  and negation.
* The then-branch is `zipStep` (from `AdaptiveNativePolySub`) applied
  to `((q.1, lcT q.2.2), q.2.2, shiftT (diffT q.2.1 q.2.2, q.2.1))`,
  with `shiftT` from `AdaptiveNativePolyShift`; the else-branch is
  `q.2.2`.  Branching is `Poly.choose`.

No length or semantic statement about `nextRow` is made here.  No
downstream or WalshVisit imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly
open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- **`lcT` is `Poly`**: `lcT r = atT (r, leadT r)`. -/
theorem lcT_poly : Poly lcT := by
  have hpair : Poly (fun r : Row => ((r, leadT r) : Row × Tally)) :=
    (by fun_prop : Poly (fun r : Row => r)).pair leadT_poly
  exact hpair.compose atT_poly

/-- **`diffT` (uncurried) is `Poly`**: `diffT g r = subTally (leadT r, leadT g)`. -/
theorem diffT_poly : Poly (fun q : Row × Row => diffT q.1 q.2) := by
  have h2 : Poly (fun q : Row × Row => leadT q.2) :=
    (by fun_prop : Poly (fun q : Row × Row => q.2)).compose leadT_poly
  have h1 : Poly (fun q : Row × Row => leadT q.1) :=
    (by fun_prop : Poly (fun q : Row × Row => q.1)).compose leadT_poly
  have hleads : Poly (fun q : Row × Row => ((leadT q.2, leadT q.1) : Tally × Tally)) :=
    h2.pair h1
  exact hleads.compose subTally_poly

/-- Length-positivity test on the first tally, via `Iter.small` against `[]`. -/
theorem posLen_poly :
    Poly (fun q : Tally × Row × Row => decide (0 < q.1.length)) := by
  have hpair : Poly (fun q : Tally × Row × Row => (([] : List Unit), q.1)) := by fun_prop
  have h := hpair.compose Code.Iter.small_easy.poly
  simpa [Code.Iter.small] using h

/-- Row-length equality test, via `Iter.linked`. -/
theorem rowsEqLen_poly :
    Poly (fun q : Tally × Row × Row => decide (q.2.1.length = q.2.2.length)) := by
  have hpair : Poly (fun q : Tally × Row × Row => ((q.2.1, q.2.2) : Row × Row)) := by fun_prop
  exact hpair.compose Code.Iter.linked.poly

/-- Lead-length comparison test: `decide (a ≤ b) = !decide (b < a)`, the
latter by `Iter.small` on the swapped leads, then negation. -/
theorem leadsLe_poly :
    Poly (fun q : Tally × Row × Row =>
      decide ((leadT q.2.1).length ≤ (leadT q.2.2).length)) := by
  have hle : ∀ a b : ℕ, decide (a ≤ b) = !decide (b < a) := by
    intro a b
    by_cases h : a ≤ b
    · have hlt : ¬ b < a := by omega
      simp [h, hlt]
    · have hlt : b < a := by omega
      simp [h, hlt]
  have hpair : Poly (fun q : Tally × Row × Row =>
      ((leadT q.2.2, leadT q.2.1) : Tally × Tally)) := by
    have h2 : Poly (fun q : Tally × Row × Row => leadT q.2.2) :=
      (by fun_prop : Poly (fun q : Tally × Row × Row => q.2.2)).compose leadT_poly
    have h1 : Poly (fun q : Tally × Row × Row => leadT q.2.1) :=
      (by fun_prop : Poly (fun q : Tally × Row × Row => q.2.1)).compose leadT_poly
    exact h2.pair h1
  have hsmall : Poly (fun q : Tally × Row × Row =>
      !decide ((leadT q.2.2).length < (leadT q.2.1).length)) := by
    have h := (hpair.compose Code.Iter.small_easy.poly).compose
      ((Code.Iter.negate).poly)
    simpa [Code.Iter.small] using h
  have heq : (fun q : Tally × Row × Row =>
        decide ((leadT q.2.1).length ≤ (leadT q.2.2).length)) =
      (fun q : Tally × Row × Row =>
        !decide ((leadT q.2.2).length < (leadT q.2.1).length)) := by
    funext q
    exact hle _ _
  rw [heq]
  exact hsmall

/-- **`active` is `Poly`**: conjunction of the three tests above, combined
by pairing and a finite boolean function. -/
theorem active_poly : Poly active := by
  have hfin : Poly (fun t : Bool × Bool × Bool => t.1 && t.2.1 && t.2.2) := by
    have h : Easy (fun t : Bool × Bool × Bool => t.1 && t.2.1 && t.2.2) :=
      Easy.finite _
    exact h.poly
  have htriple : Poly (fun q : Tally × Row × Row =>
      ((decide (0 < q.1.length),
        decide (q.2.1.length = q.2.2.length),
        decide ((leadT q.2.1).length ≤ (leadT q.2.2).length)) :
        Bool × Bool × Bool)) :=
    posLen_poly.pair (rowsEqLen_poly.pair leadsLe_poly)
  have hand : Poly (fun q : Tally × Row × Row =>
      decide (0 < q.1.length) && decide (q.2.1.length = q.2.2.length) &&
        decide ((leadT q.2.1).length ≤ (leadT q.2.2).length)) :=
    htriple.compose hfin
  have heq : active = (fun q : Tally × Row × Row =>
      decide (0 < q.1.length) && decide (q.2.1.length = q.2.2.length) &&
        decide ((leadT q.2.1).length ≤ (leadT q.2.2).length)) := by
    funext q
    simp [active, Bool.and_assoc]
  rw [heq]
  exact hand

/-- The active branch of `nextRow` is `Poly`: `zipStep` of
`((q.1, lcT q.2.2), q.2.2, shiftT (diffT q.2.1 q.2.2, q.2.1))`. -/
theorem nextRow_active_branch_poly :
    Poly (fun q : Tally × Row × Row =>
      zipStep ((q.1, lcT q.2.2), q.2.2, shiftT (diffT q.2.1 q.2.2, q.2.1))) := by
  have hhead : Poly (fun q : Tally × Row × Row => ((q.1, lcT q.2.2) : Tally × Tally)) :=
    (by fun_prop : Poly (fun q : Tally × Row × Row => q.1)).pair
      ((by fun_prop : Poly (fun q : Tally × Row × Row => q.2.2)).compose lcT_poly)
  have hshiftarg : Poly (fun q : Tally × Row × Row =>
      ((diffT q.2.1 q.2.2, q.2.1) : Tally × Row)) :=
    ((by fun_prop : Poly (fun q : Tally × Row × Row => ((q.2.1, q.2.2) : Row × Row))).compose
      diffT_poly).pair
      (by fun_prop : Poly (fun q : Tally × Row × Row => q.2.1))
  have hshift : Poly (fun q : Tally × Row × Row =>
      shiftT (diffT q.2.1 q.2.2, q.2.1)) :=
    hshiftarg.compose shiftT_poly
  have hprep : Poly (fun q : Tally × Row × Row =>
      (((q.1, lcT q.2.2) : Tally × Tally), q.2.2,
        shiftT (diffT q.2.1 q.2.2, q.2.1))) :=
    hhead.pair ((by fun_prop : Poly (fun q : Tally × Row × Row => q.2.2)).pair hshift)
  exact hprep.compose zipStep_poly

/-- **`nextRow` is `Poly`**: branch on `active` between the active
`zipStep`/`shiftT` computation and the identity row `q.2.2`, via
`Poly.choose`.  No length or semantic claim is made. -/
theorem nextRow_poly : Poly nextRow := by
  have heq : nextRow = (fun q : Tally × Row × Row =>
      bif active q then
        zipStep ((q.1, lcT q.2.2), q.2.2, shiftT (diffT q.2.1 q.2.2, q.2.1))
      else q.2.2) := by
    funext q
    cases h : active q <;> simp [nextRow, h]
  rw [heq]
  exact Code.Poly.choose active_poly nextRow_active_branch_poly (by fun_prop)

#print axioms lcT_poly
#print axioms diffT_poly
#print axioms active_poly
#print axioms nextRow_poly

end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
