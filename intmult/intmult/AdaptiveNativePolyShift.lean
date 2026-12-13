/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# Uniform `Poly` shifting of a coefficient-tally list (`shiftT`)

Chapters 03/04 of `intmult-handoff/completion-proof` (monic division by
successive leading-term subtraction, shifting the divisor coefficients by
`d = f.natDegree - g.natDegree`; cf. `shiftedCoeffVal` in
`AdaptiveNativeMatrixSub`).  The shifted coefficient list at index `i` is
`0` for `i < d` and `(g.coeff (i - d)).val` for `i ≥ d`.

`shiftT (q : Tally × List Tally)` prepends `q.1.length` zero tallies
(`tally 0`) to `q.2` and then takes the first `q.2.length` entries, so the
output has the same length as `q.2` and is entrywise the shift.

Deliverables (namespace `AdaptiveTape.NativePoly`):

* `shiftT_poly : Poly shiftT`, via `fill` (`easy_fill`), append, and the
  variable-length take `cutLists` (`easy_cut`), with `ruler`.
* `shiftT_length : (shiftT q).length = q.2.length`.
* `shiftT_readback`: for `f g : (ZMod p)[X]` and `i < n`, entry `i` of
  `shiftT (tally (f.natDegree - g.natDegree),
    List.ofFn (fun j : Fin n => tally (g.coeff j.val).val))`
  is `tally (shiftedCoeffVal f g i)`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open Polynomial
open AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-- Shift a coefficient-tally list: prepend `q.1.length` zero tallies to
`q.2`, then take the first `q.2.length` entries. -/
def shiftT (q : Tally × List Tally) : List Tally :=
  ((fill (tally 0) q.1) ++ q.2).take q.2.length

/-- **`shiftT` is `Poly`**: `fill` the zero tally by the first tally,
append the second component, and take a variable-length prefix via
`cutLists` applied to the `ruler` of the second component (whose length
is `q.2.length`). -/
@[fun_prop]
theorem shiftT_poly : Poly shiftT := by
  have hfill : Easy (fun q : Tally × List Tally => fill (tally 0) q.1) :=
    easy_fill (tally 0) Easy.fst
  have happ : Easy (fun q : Tally × List Tally => fill (tally 0) q.1 ++ q.2) :=
    easy_append hfill Easy.snd
  have hpair : Easy (fun q : Tally × List Tally =>
      (ruler q.2, fill (tally 0) q.1 ++ q.2)) :=
    (Easy.ruler Easy.snd).pair happ
  have htake : Poly (fun q : Tally × List Tally =>
      (cutLists (ruler q.2, fill (tally 0) q.1 ++ q.2)).1) :=
    (easy_cut hpair).fstCompose.poly
  have heq : shiftT = fun q : Tally × List Tally =>
      (cutLists (ruler q.2, fill (tally 0) q.1 ++ q.2)).1 := by
    funext q
    simp [shiftT, cutLists]
  rw [heq]
  exact htake

/-- Length readback: shifting preserves the length of the input list. -/
theorem shiftT_length (q : Tally × List Tally) :
    (shiftT q).length = q.2.length := by
  unfold shiftT
  rw [List.length_take, fill_eq, List.length_append, List.length_replicate]
  exact Nat.min_eq_left (Nat.le_add_left _ _)

/-- Length specialization on the polynomial input:
`shiftT (tally d, ofFn (fun j : Fin n => tally (g.coeff j).val))` has
length `n`. -/
theorem shiftT_length_ofFn {n : ℕ} (f g : (ZMod p)[X]) :
    (shiftT (tally (f.natDegree - g.natDegree),
      List.ofFn (fun j : Fin n => tally (g.coeff j.val).val))).length = n := by
  rw [shiftT_length]
  simp

/-- **Exact readback**: for polynomials `f g : (ZMod p)[X]` (prime `p`),
`n` and any index `i < n`, entry `i` of `shiftT` applied to
`(tally (f.natDegree - g.natDegree),
  List.ofFn (fun j : Fin n => tally (g.coeff j.val).val))`
is `tally (shiftedCoeffVal f g i)` — the zero tally below the shift
`d = f.natDegree - g.natDegree`, and `tally (g.coeff (i - d)).val`
at or above it. -/
theorem shiftT_readback {n : ℕ} (f g : (ZMod p)[X]) (i : ℕ) (hi : i < n) :
    (shiftT (tally (f.natDegree - g.natDegree),
      List.ofFn (fun j : Fin n => tally (g.coeff j.val).val)))[i]'(by
        rw [shiftT_length]; simpa using hi) =
      tally (shiftedCoeffVal f g i) := by
  set d := f.natDegree - g.natDegree with hd
  have hlen : ∀ (j : ℕ) (hj : j < n),
      (shiftT (tally d,
        List.ofFn (fun j : Fin n => tally (g.coeff j.val).val)))[j]'(by
          rw [shiftT_length]; simpa using hj) =
        tally (shiftedCoeffVal f g j) := by
    intro j hj
    unfold shiftT
    simp only [fill_eq, tally_length, List.length_ofFn, List.length_replicate,
      List.getElem_take, List.getElem_append]
    by_cases hjd : d ≤ j
    · have h1 : ¬ j < d := by omega
      have h2 : j - d < n := by omega
      rw [dite_eq_right h1]
      simp only [List.getElem_ofFn]
      unfold shiftedCoeffVal
      rw [ite_eq_left hjd]
    · have h1 : j < d := by omega
      rw [dite_eq_left h1]
      simp only [List.getElem_replicate]
      unfold shiftedCoeffVal
      rw [ite_eq_right hjd]
  exact hlen i hi

#print axioms shiftT_poly
#print axioms shiftT_length
#print axioms shiftT_length_ofFn
#print axioms shiftT_readback

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
