/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler
import AdaptiveNativePencilScalar
import AdaptiveNativePencilProd

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldZmod

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- The compiler's emission for a coefficient token is a single scalar
control, hence acts pointwise by multiplication by the field value of
the coefficient word `a.coeff q z`. -/
theorem tokAct_emit_coeff_apply (a : Compiler l) (t q : ℕ) (z : ℤ)
    (y : Fin l.n → ZMod M) (j : Fin l.n) :
    tokAct (M := M) a.emit t (.coeff q z) y j
      = wordValZ M (a.coeff q z) * y j := by
  show runOperators (M := M) t (a.emit (.coeff q z)) y j = _
  simp only [Compiler.emit, Compiler.one]
  exact operator_scalarControl_apply_gen _ t y j

theorem evalOps_emit_coeff (a : Compiler l) (t q : ℕ) (z : ℤ)
    (y : Fin l.n → ZMod M) :
    evalOps (tokAct (M := M) a.emit t) y [.coeff q z]
      = wordValZ M (a.coeff q z) • y := by
  funext j
  show tokAct (M := M) a.emit t (.coeff q z) y j = _
  rw [tokAct_emit_coeff_apply]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Sum of scalar multiples: `∑ v ∈ s, v • y = (∑ v ∈ s, v) • y`. -/
theorem list_sum_smul (s : List (ZMod M)) (y : Fin l.n → ZMod M) :
    (s.map fun v => v • y).sum = s.sum • y := by
  induction s with
  | nil => simp
  | cons v s ih => simp [ih, add_smul]

/-- **Leaf evaluation of the compiled pencil.** At stage `0`, the leaf
paths for query `q` are exactly the singleton coefficient tokens for
the entries of `cs` selected by `q` (`Formula.paths_leaf_zero`), and
each such token acts by its coefficient word.  Hence the compiled
evaluation is the selected field-word sum, acting as a scalar
multiple of the input `y`. -/
theorem evalPaths_leaf_zero (a : Compiler l) (t q : ℕ)
    (cs : List (ℕ × ℤ)) (y : Fin l.n → ZMod M) :
    evalPaths (tokAct (M := M) a.emit t) y
        (Formula.paths (.leaf cs) 0 q)
      = (((cs.filter fun c => c.1 = q).map
            fun c => wordValZ M (a.coeff c.1 c.2)).sum) • y := by
  rw [Formula.paths_leaf_zero]
  have hmap : ((cs.filter fun c => c.1 = q).map
        fun c => [Tok.coeff c.1 c.2]).map
        (fun p => evalOps (tokAct (M := M) a.emit t) y p)
      = (cs.filter fun c => c.1 = q).map
          fun c => wordValZ M (a.coeff c.1 c.2) • y := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact evalOps_emit_coeff a t c.1 c.2 y
  unfold evalPaths
  rw [hmap]
  have h := list_sum_smul ((cs.filter fun c => c.1 = q).map
    fun c => wordValZ M (a.coeff c.1 c.2)) y
  rw [List.map_map] at h
  exact h

/-- **Integer form of leaf evaluation.** If every coefficient word
value is the reduction in `ZMod M` of its integer coefficient, the
field scalar above is exactly the reduction of the (integer) sum of
the coefficients selected by `q`. -/
theorem evalPaths_leaf_zero_int (a : Compiler l) (t q : ℕ)
    (cs : List (ℕ × ℤ)) (y : Fin l.n → ZMod M)
    (hcoeff : ∀ (r : ℕ) (z : ℤ), wordValZ M (a.coeff r z) = (z : ZMod M)) :
    evalPaths (tokAct (M := M) a.emit t) y
        (Formula.paths (.leaf cs) 0 q)
      = ((((cs.filter fun c => c.1 = q).map Prod.snd).sum : ℤ) : ZMod M) • y := by
  rw [evalPaths_leaf_zero]
  congr 1
  have hmap : (cs.filter fun c => c.1 = q).map
        (fun c => wordValZ M (a.coeff c.1 c.2))
      = (cs.filter fun c => c.1 = q).map (fun c => (c.2 : ZMod M)) := by
    apply List.map_congr_left
    intro c _
    exact hcoeff c.1 c.2
  rw [hmap]
  induction (cs.filter fun c => c.1 = q) with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]

#print axioms tokAct_emit_coeff_apply
#print axioms evalPaths_leaf_zero
#print axioms evalPaths_leaf_zero_int

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
