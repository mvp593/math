/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDotWire

/-!
# Matrix-vector product on tally rows (StrokeMinor.ApplyWire)

Compact (`Poly`) control, for arbitrary `n m p`, of

`applyTally (tally p, enc A, enc v) = List.ofFn fun i => tally (∑ j, A i j * v j).val`

where `A : Fin n → Fin m → ZMod p`, `v : Fin m → ZMod p`, encoded by
nested `List.ofFn` of `tally` of `.val`s.  Row `i` is
`NativePoly.polyTally (tally p, row i, enc v)`, correct by
`AdaptiveTape.StrokeMinor.DotWire.polyTally_zmod_dot` (chapters 03 §3,
04: reductions mod `p` after every scalar op).  Polynomial compact
control is via `Poly.push` (shared `(p, v)` pushed over the row list)
composed with `polyTally_poly`.  No downstream imports.
-/

namespace AdaptiveTape.StrokeMinor.ApplyWire

open OAI.Computability.IntegerMultiplication.Code

/-- Apply a tally matrix (list of rows) to a tally vector, row by row
via `polyTally`. -/
def applyTally (q : Tally × List (List Tally) × List Tally) : List Tally :=
  q.2.1.map fun row => AdaptiveTape.NativePoly.polyTally (q.1, row, q.2.2)

/-- Compact polynomial control for `applyTally`, for all sizes. -/
theorem applyTally_poly : Poly applyTally := by
  have hf : Poly (fun q : (Tally × List Tally) × List Tally =>
      AdaptiveTape.NativePoly.polyTally (q.1.1, q.2, q.1.2)) := by
    have hprep : Poly (fun q : (Tally × List Tally) × List Tally =>
        ((q.1.1, q.2, q.1.2) : Tally × List Tally × List Tally)) := by
      have h : Easy (fun q : (Tally × List Tally) × List Tally =>
          ((q.1.1, q.2, q.1.2) : Tally × List Tally × List Tally)) := by fun_prop
      exact h.poly
    exact hprep.compose AdaptiveTape.NativePoly.polyTally_poly
  have hpush : Poly (polyPush (fun q : (Tally × List Tally) × List Tally =>
      AdaptiveTape.NativePoly.polyTally (q.1.1, q.2, q.1.2))) :=
    Poly.push (([] : Tally), ([] : List Tally)) ([] : List Tally) hf
  have hprep2 : Poly (fun q : Tally × List (List Tally) × List Tally =>
      (((q.1, q.2.2), q.2.1) : (Tally × List Tally) × List (List Tally))) := by
    have h : Easy (fun q : Tally × List (List Tally) × List Tally =>
        (((q.1, q.2.2), q.2.1) : (Tally × List Tally) × List (List Tally))) := by
      fun_prop
    exact h.poly
  have hcomp := hprep2.compose hpush
  have heq : (fun q : Tally × List (List Tally) × List Tally =>
        polyPush (fun q : (Tally × List Tally) × List Tally =>
          AdaptiveTape.NativePoly.polyTally (q.1.1, q.2, q.1.2))
          ((q.1, q.2.2), q.2.1)) = applyTally := by
    funext q
    simp [polyPush, applyTally]
  rw [heq] at hcomp
  exact hcomp

/-- Exact semantics: `applyTally` on the nested `List.ofFn` tally
encoding of a `ZMod p` matrix `A : Fin n → Fin m → ZMod p` and vector
`v : Fin m → ZMod p` is the `List.ofFn` of tallies of the row-dot
values `∑ j, A i j * v j`.  All `n m p` vary; `[Fact p.Prime]`. -/
theorem applyTally_zmod_matvec {n m p : ℕ} [Fact p.Prime]
    (A : Fin n → Fin m → ZMod p) (v : Fin m → ZMod p) :
    applyTally (tally p,
        List.ofFn fun i => List.ofFn fun j => tally (A i j).val,
        List.ofFn fun j => tally (v j).val) =
      List.ofFn fun i => tally (∑ j, A i j * v j).val := by
  unfold applyTally
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact AdaptiveTape.StrokeMinor.DotWire.polyTally_zmod_dot (A i) v

/-- Matrix form: same statement for `A : Matrix (Fin n) (Fin m) (ZMod p)`,
with output entries `(A *ᵥ v) i`. -/
theorem applyTally_zmod_matvec_matrix {n m p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin m) (ZMod p)) (v : Fin m → ZMod p) :
    applyTally (tally p,
        List.ofFn fun i => List.ofFn fun j => tally (A i j).val,
        List.ofFn fun j => tally (v j).val) =
      List.ofFn fun i => tally ((Matrix.mulVec A v) i).val := by
  have h := applyTally_zmod_matvec (fun i j => A i j) v
  rw [h]
  congr 1

#print axioms applyTally_poly
#print axioms applyTally_zmod_matvec
#print axioms applyTally_zmod_matvec_matrix

end AdaptiveTape.StrokeMinor.ApplyWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
