/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartSchedule
import AdaptiveNativeSourceChartRectBridge

/-!
# Native linear tally multiplication — sharp guarantee

`linearMulTally (a,b) = (fill b a).flatten`: it copies the **fixed** block
`b` once per element of `a` (via `generate`, whose charge is
`(length a + 1) * size b`), then `Easy.flatten`.  No step appends to the
growing output, so no step rescans it.

## Exact intermediate guarantee (not the sharp end-to-end target)

This file proves only the single bounded leaf feeding `genCtl`'s width
products:

* **Value:** `linearMulTally (tally x, tally y) = tally (x*y)` and, for
  arbitrary tallies, `(linearMulTally p).length = p.1.length * p.2.length`;
  it agrees with the upstream `tallyMul` values used by `genCtl_live`
  (up to the documented argument-order convention).
* **One `BoundedTask`:** from `send p` to `send (linearMulTally p)` at
  time `linearMulTime p ≤ 16 * (size input + size output + 1)` and
  space `≤ 20 * (size input + size output + 1)`.

This is deliberately **not** a claim that `genCtl_bounded` becomes
linear overall, nor any end-to-end sharp bound: the other leaves
(`tallyPow`, `roomTally`, pairing) keep their own clocks, and composing
this leaf into `genCtl` (replacing `apply_poly_bounded tallyMul
tallyMul_poly`) is separate wiring.  The guarantee that transfers is
precisely: a width product formerly priced polynomially in its inputs
is now priced linearly in its input plus its (materialised) output.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeLinearMul

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- Unary multiplication by repeated fill of the fixed block `b = p.2`,
once per element of `a = p.1`, then flatten. -/
def linearMulTally (p : Tally × Tally) : Tally := (fill p.2 p.1).flatten

def copies (p : Tally × Tally) : List Tally := List.replicate p.1.length p.2

/-- Linear-volume time clock from `generate` + `Easy.flatten`:
`(length a + 1) * size b + size (replicate (length a) b)`. -/
def linearMulTime (p : Tally × Tally) : ℕ :=
  (p.1.length + 1) * size p.2 + size (copies p)

theorem size_replicate_tally (n : ℕ) (t : Tally) :
    size (List.replicate n t) = n * (size t + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul n]; omega

theorem size_copies (p : Tally × Tally) :
    size (copies p) = p.1.length * (size p.2 + 1) + 1 := by
  unfold copies
  exact size_replicate_tally _ _

theorem linearMulTally_eq_copies_flatten (p : Tally × Tally) :
    linearMulTally p = (copies p).flatten := by
  unfold linearMulTally copies
  rw [fill_eq]

theorem linearMulTally_length (p : Tally × Tally) :
    (linearMulTally p).length = p.1.length * p.2.length := by
  rw [linearMulTally_eq_copies_flatten]
  unfold copies
  rw [List.length_flatten]
  simp [List.sum_replicate]

theorem replicate_flatten_tally (x y : ℕ) :
    (List.replicate x (tally y)).flatten = tally (x * y) := by
  induction x with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih]
    have happ : tally y ++ tally (n * y) = tally (y + n * y) := by
      apply List.ext_getElem
      · simp [tally_length]
      · intro i hi1 hi2
        simp only [List.getElem_append]
    rw [happ]
    congr 1; ring

theorem linearMulTally_tally (x y : ℕ) :
    linearMulTally (tally x, tally y) = tally (x * y) := by
  rw [linearMulTally_eq_copies_flatten]
  unfold copies
  rw [tally_length, replicate_flatten_tally]

/-- Agrees with the upstream `genCtl` width leaf
`AdaptiveTape.InterchangeFrameExec.WideRectBridge.tallyMul`, whose
argument convention is the swap of this one:
`tallyMul (a, b) = tally (b.length * a.length)`. -/
theorem linearMulTally_eq_tallyMul (p : Tally × Tally) :
    linearMulTally (p.2, p.1) =
      AdaptiveTape.InterchangeFrameExec.WideRectBridge.tallyMul p := by
  show (fill p.1 p.2).flatten = (fill p.1 p.2).flatten
  rfl

theorem linearMulTime_le (p : Tally × Tally) :
    linearMulTime p ≤ 16 * (size p + size (linearMulTally p) + 1) := by
  have ha : size p.1 = 2 * p.1.length + 1 := size_tally _
  have hb : size p.2 = 2 * p.2.length + 1 := size_tally _
  have hprod : size p = size p.1 + size p.2 + 1 := size_prod p
  have hout : size (linearMulTally p) = 2 * (p.1.length * p.2.length) + 1 := by
    rw [size_tally, linearMulTally_length]
  unfold linearMulTime
  rw [size_copies, hprod, ha, hb, hout]
  set A := p.1.length with hA
  set B := p.2.length with hB
  have e1 : (A + 1) * (2 * B + 1) = 2 * (A * B) + A + 2 * B + 1 := by ring
  have e2 : A * (2 * B + 1 + 1) = 2 * (A * B) + 2 * A := by ring
  omega

theorem linearMulTally_computes : Computes linearMulTime linearMulTally := by
  have hrun := (generate (X := Tally)).compose (Easy.flatten.on copies)
  have h1 : Computes linearMulTime (fun p => (copies p).flatten) :=
    hrun.conform (fun p => rfl) (fun p => rfl) (fun p => rfl)
  exact h1.conform (fun p => rfl) (fun p => rfl)
    (fun p => by rw [linearMulTally_eq_copies_flatten])

/-- **The single bounded task**: `send (a,b) ↦ send (tally (len a * len b))`
at time/space linear in input size + output size. -/
theorem linearMulTally_bounded :
    BoundedTask linearMulTime (fun p => (send p).count + linearMulTime p)
      send (fun p => send (linearMulTally p)) :=
  BoundedTask.of_time linearMulTally_computes

/-- Sharp-rate form: both clocks `≤ 20 * (size input + size output + 1)`,
and on `tally x, tally y` the output is exactly `tally (x*y)`. -/
theorem linearMulTally_linear_bounded :
    (∃ time space : Tally × Tally → ℕ,
      BoundedTask time space send (fun p => send (linearMulTally p)) ∧
      (∀ p, time p ≤ 20 * (size p + size (linearMulTally p) + 1)) ∧
      (∀ p, space p ≤ 20 * (size p + size (linearMulTally p) + 1))) ∧
    (∀ x y : ℕ, linearMulTally (tally x, tally y) = tally (x * y)) := by
  refine ⟨⟨linearMulTime, fun p => (send p).count + linearMulTime p,
    linearMulTally_bounded, fun p => ?_, fun p => ?_⟩, fun x y =>
    linearMulTally_tally x y⟩
  · have h := linearMulTime_le p; omega
  · have h := linearMulTime_le p
    have hsz : (send p).count = size p := rfl
    show (send p).count + linearMulTime p ≤ _
    omega

#print axioms linearMulTally_tally
#print axioms linearMulTally_length
#print axioms linearMulTime_le
#print axioms linearMulTally_computes
#print axioms linearMulTally_bounded
#print axioms linearMulTally_linear_bounded

end AdaptiveTape.NativeLinearMul
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
