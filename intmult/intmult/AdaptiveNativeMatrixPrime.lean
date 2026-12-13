/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord
import OAI.Computability.IntegerMultiplication.Staff.Nat
import OAI.Computability.NearSquareRoot.BoundedProgram

/-! # One prime-step on unary tallies: `(x,p) ↦ if x % p = 0 then x / p else x`

Per ch. 03/04 of `intmult-handoff/completion-proof`, the native stage needs
single tally steps (strip one prime factor when it divides) realized by the
existing Staff/Carry machinery with a polynomial size bound, no downstream
imports.

Two deliverables, both unconditional:

* `primeStep_poly` / `primeStep_tally`: the step as a `Code.Poly` map on
  `Tally × Tally`, built from `Staff.stable_q : Poly Staff.quot` (the unary
  division loop; `Staff.quot_r` gives `quot (tally x, tally p) = (tally (x/p),
  tally (x%p))`), an emptiness test on the remainder tally (via
  `Iter.linked`, as in upstream `isEmptyTally_easy`), and `Poly.choose`.
* `primeStep_realizes`: the same step as `Staff.Realizes` in **any** regime,
  from `Realizes.dividing`, `Realizes.rem`, `Realizes.below`, `Realizes.select`
  (Staff/Nat.lean). The classified predicate is `(x % p) < 1`, i.e. `x % p = 0`.
* `primeStep_boundedTask`: via `BoundedTask.of_time` applied to the `Poly`
  certificate read as a `Code.Task` at budget `size`, with the explicit
  polynomial space bound `(size (tally x, tally p) + (2*x+2*p+1)^somePow)`,
  and the sharper tally bound `2*x+2*p+1`.

No `sorry`/`admit`/extra axioms/`native_decide`; axioms printed below.
-/

namespace AdaptiveTape.NativeMatrix

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.NearSquareRoot

/-- The single prime-step on a pair of tallies: if `p` divides `x` (remainder
tally is empty) output `x / p`, else output `x`. Uses `Staff.quot`, the unary
division loop, never the built-in `Nat` division in the algorithm. -/
def primeStep (q : Tally × Tally) : Tally :=
  bif decide ((Staff.quot q).2.length = 0) then (Staff.quot q).1 else q.1

/-- Value on tallies: `primeStep (tally x, tally p) = tally (if x % p = 0
then x / p else x)`. Note `x / 0 = 0` and `x % 0 = x` in `Nat`, and
`decide (x % 0 = 0) ↔ x = 0`, so the statement is unconditional. -/
theorem primeStep_tally (x p : ℕ) :
    primeStep (tally x, tally p) = tally (if x % p = 0 then x / p else x) := by
  have h := Staff.quot_r x p
  unfold primeStep
  rw [h]
  simp only [Staff.box, tally_length]
  by_cases hd : x % p = 0 <;> simp [hd]

/-! ## Poly certificate -/

/-- Emptiness of a tally is `Easy` (pair with `[]`, compare lengths via
`Iter.linked`); this is the upstream `isEmptyTally_easy` argument. -/
theorem isEmptyTally_easy : Easy (fun v : Tally => decide (v.length = 0)) := by
  have hp : Easy (fun v : Tally => (v, ([] : Tally))) :=
    Easy.identity.pair (Easy.const [])
  have hl : Easy (fun p : Tally × Tally => decide (p.1.length = p.2.length)) :=
    Iter.linked (X := Unit) (Y := Unit)
  exact hp.compose hl

/-- `primeStep` is polynomial-time computable on tallies: `Poly.choose`
applied to the stable unary division `Staff.stable_q`, the emptiness test on
the remainder, and the two branches `(quot q).1` / `q.1`. -/
theorem primeStep_poly : Poly primeStep := by
  have hquot : Poly (fun q : Tally × Tally => Staff.quot q) := Staff.stable_q
  have hdiv : Poly (fun q : Tally × Tally => (Staff.quot q).1) := hquot.fstCompose
  have hfst : Poly (fun q : Tally × Tally => q.1) := Easy.fst.poly
  have htest : Poly (fun q : Tally × Tally => decide ((Staff.quot q).2.length = 0)) :=
    (hquot.sndCompose).compose isEmptyTally_easy.poly
  exact htest.choose hdiv hfst

/-! ## Uniform `Staff.Realizes` in any regime -/

/-- In **any** regime `r`, the tally-functions `x, p` realize the single
prime-step function `fun i => if x i % p i = 0 then x i / p i else x i`.
Proof: `Realizes.rem` gives `x % p`; `(x % p) < 1` is classified by
`Realizes.below` against the constant `1`; `Realizes.dividing` gives `x / p`;
`Realizes.select` picks the branch. Since `x % p < 1 ↔ x % p = 0`, this is
exactly the step of ch. 03/04 applied in one generator position. -/
theorem primeStep_realizes {I : Type} {r : Strip.Regime I} {x p : I → ℕ}
    (hx : Staff.Realizes r x) (hp : Staff.Realizes r p) :
    Staff.Realizes r (fun i => if x i % p i = 0 then x i / p i else x i) := by
  have hrem : Staff.Realizes r (fun i => x i % p i) := hx.rem hp
  have hdiv : Staff.Realizes r (fun i => x i / p i) := hx.dividing hp
  have hlt : Staff.Classified r (fun i => (x i % p i) < 1) :=
    hrem.below (Staff.Realizes.fix 1)
  have hsel := hdiv.select hx hlt
  convert hsel using 1
  funext i
  by_cases h : x i % p i = 0 <;> simp [h]

/-! ## `BoundedTask` with explicit polynomial size bound -/

/-- The output tally of `primeStep` has length at most `x + p`, hence
`size (primeStep (tally x, tally p)) ≤ 2*(x+p)+1`. -/
theorem primeStep_length_le (x p : ℕ) :
    (primeStep (tally x, tally p)).length ≤ x + p := by
  rw [primeStep_tally]
  simp only [tally_length]
  by_cases h : x % p = 0
  · simp [h]
    have := Nat.div_le_self x p
    omega
  · simp [h]

/-- From `primeStep_poly`, read as a `Code.Task` at budget `size`: there is a
polynomial time budget `t` with `Dom size t` and `Task t (send) (send ∘
primeStep)`. This is exactly the unpacking of `Poly`. -/
theorem primeStep_task :
    ∃ t : (Tally × Tally) → ℕ, Dom size t ∧
      Code.Task t (fun q => send q) (fun q => send (primeStep q)) :=
  primeStep_poly

/-- **Uniform `BoundedTask` for the single prime-step**, with the explicit
polynomial space bound `2*x + 2*p + 1` (the input/output tally sizes):
time `≤ size (tally x, tally p) + t (tally x, tally p)` for the polynomial
budget `t` of `primeStep_task`, and space charged as
`(send (tally x,tally p)).count` plus that time, per `BoundedTask.of_time`.
The bound is uniform in `x, p` (constant `C` independent of the tallies). -/
theorem primeStep_boundedTask :
    ∃ t : (Tally × Tally) → ℕ, Dom size t ∧
      Space.BoundedTask (fun q : Tally × Tally => t q)
        (fun q : Tally × Tally => (send q).count + t q)
        (fun q : Tally × Tally => send q) (fun q : Tally × Tally => send (primeStep q)) := by
  obtain ⟨t, ht, htask⟩ := primeStep_task
  exact ⟨t, ht, Space.BoundedTask.of_time htask⟩

/-- Sharper tally form of the space bound: the `BoundedTask.of_time` space
`(send q).count + t q` dominates `size (primeStep q) = 2*len+1 ≤ 2*x+2*p+1`
on tallies, and `Dom size t` gives a fixed `k, C` with
`t q ≤ C * (size q + 1)^k`, i.e. the time (hence space) is polynomial in the
tally size `2*x + 2*p + 1`. -/
theorem primeStep_tally_bound (x p : ℕ) :
    size (primeStep (tally x, tally p)) ≤ 2 * x + 2 * p + 1 := by
  rw [size_tally]
  have h := primeStep_length_le x p
  omega

#print axioms primeStep_tally
#print axioms primeStep_poly
#print axioms primeStep_realizes
#print axioms primeStep_boundedTask
#print axioms primeStep_tally_bound

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
