/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-!
# Native good-row order (`03-native-predictor-repair.md` §1)

Coefficient tuples are enumerated in ascending mixed-radix order.
Given a digit type `F` with a chosen identification `F ≃ Fin (2 ^ d)`,
a row of `v` digits is numbered by the little-endian `finFunctionFinEquiv`
applied to the identified digits, landing in `Fin (2 ^ (d * v))`.
This is the explicit mixed-radix equivalence, not an arbitrary
cardinality equivalence `Fintype.equivFinOfCardEq`.
-/

namespace AdaptiveTape.NativeGood

variable {d v : ℕ} {F : Type} [Fintype F] (e : F ≃ Fin (2 ^ d))

/-- Row-order equivalence `(Fin v → F) ≃ Fin (2 ^ (d * v))` by
`finFunctionFinEquiv` mixed radix on the digits identified via `e`:
first `x ↦ fun i => e (x i)`, then `finFunctionFinEquiv`, then the
cast `(2 ^ d) ^ v = 2 ^ (d * v)` given by `pow_mul`. -/
def rowOrderEquiv : (Fin v → F) ≃ Fin (2 ^ (d * v)) :=
  ((Equiv.piCongrRight fun _ : Fin v => e).trans finFunctionFinEquiv).trans
    (finCongr (by rw [← pow_mul]))

/-- The row number is the explicit mixed-radix digit sum
`∑ i, (e (f i)).val * (2 ^ d) ^ i`. -/
theorem rowOrderEquiv_val (f : Fin v → F) :
    (rowOrderEquiv e f).val =
      ∑ i : Fin v, (e (f i)).val * (2 ^ d) ^ (i : ℕ) := by
  unfold rowOrderEquiv
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_mk]
  exact finFunctionFinEquiv_apply (fun i : Fin v => e (f i))

/-- The all-zero-digit row (`e.symm 0` in every coordinate) has row number `0`. -/
theorem rowOrderEquiv_zero_digit :
    rowOrderEquiv e (fun _ : Fin v => e.symm 0) = 0 := by
  apply Fin.ext
  rw [rowOrderEquiv_val]
  simp

/-- A row supported at a single position `i` with digit `x` (all other
digits the zero digit) has row number `(e x).val * (2 ^ d) ^ i.val`. -/
theorem rowOrderEquiv_single_val (i : Fin v) (x : F) :
    (rowOrderEquiv e (Function.update (fun _ : Fin v => e.symm 0) i x)).val =
      (e x).val * (2 ^ d) ^ (i : ℕ) := by
  rw [rowOrderEquiv_val]
  rw [Fintype.sum_eq_single i]
  · simp [Function.update_self]
  · intro j hj
    rw [Function.update_of_ne hj]
    simp

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.rowOrderEquiv_val
#print axioms AdaptiveTape.NativeGood.rowOrderEquiv_single_val
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
