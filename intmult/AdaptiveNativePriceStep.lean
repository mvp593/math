/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatrixSub
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-!
# Uniform `Poly` / `Staff.Realizes` for one monic division step (`stepCoeffNat`)

Per chapters 03 (§3: "reductions mod p after every scalar operation") and 04
of `intmult-handoff/completion-proof`, and the explicit coefficient formula
of `AdaptiveNativeMatrixSub` (`AdaptiveTape.NativeMatrix.stepCoeffNat`),
this file realizes the scalar step uniformly on tally tuples:

`stepCoeffNat f g i = subModNat p (f.coeff i).val
    (mulModNat p f.leadingCoeff.val (shiftedCoeffVal f g i))`
where `subModNat p a b = (a + p - b % p) % p` and
`mulModNat p a b = (a * b) % p` — only `+`, `*`, `%` and truncated `-`
on naturals.

Deliverables (namespace `AdaptiveTape.NativePrice`):

* Tally leaves `mulTally` (`fill`+`flatten`), `modTally` (`Staff.quot`),
  `subTally` (truncated subtraction via `cutLists` drop), `addTally`
  (append), each `Poly` and evaluated exactly on tallies.
* `stepTally` on the tally tuple `(tally p, tally a, tally lc, tally sg)`
  composing those leaves in exactly the `subModNat`/`mulModNat` order;
  `stepTally_poly : Poly stepTally` and
  `stepTally_tally : stepTally (tally p, tally a, tally lc, tally sg) =
    tally (subModNat p a (mulModNat p lc sg))`.
* `stepCoeffNat_realizes`: the same formula as `Staff.Realizes` in any
  regime, via `Realizes.plus/.times/.rem/.minused`, and its family
  specialization `stepCoeffNat_realizes_families`.
* Exact readback `stepTally_readback`: for actual polynomials `f g` and
  index `i`, `stepTally` on the tally tuple of least residues equals
  `tally (stepCoeffNat f g i)`, its length is `stepCoeffNat f g i < p`,
  and casting back gives the monic-step coefficient (from
  `AdaptiveNativeMatrixSub`).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePrice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open Polynomial
open AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-! ## Tally leaves -/

/-- Two tallies of equal length are equal (all entries are `()`). -/
theorem tally_eq_of_length {l₁ l₂ : Tally} (h : l₁.length = l₂.length) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [ih h]

/-- Unary multiplication of tallies: `fill` the second tally with copies
of the first and flatten (the upstream `tallyMul` pattern). -/
def mulTally (q : Tally × Tally) : Tally := (fill q.2 q.1).flatten

@[fun_prop]
theorem mulTally_poly : Poly mulTally := by
  have h : Poly (fun q : Tally × Tally => fill q.2 q.1) :=
    Easy.exchange.poly.compose
      (Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly)
  exact h.compose Easy.flatten.poly

theorem mulTally_tally (x y : ℕ) : mulTally (tally x, tally y) = tally (x * y) := by
  apply tally_eq_of_length
  simp [mulTally, fill_eq]

/-- Unary modulo of tallies, from the Staff division loop `Staff.quot`
(`Staff.quot_r`: `quot (tally a, tally b) = (tally (a/b), tally (a%b))`). -/
def modTally (q : Tally × Tally) : Tally := (Staff.quot q).2

@[fun_prop]
theorem modTally_poly : Poly modTally := Staff.stable_q.sndCompose

theorem modTally_tally (a b : ℕ) : modTally (tally a, tally b) = tally (a % b) := by
  have h := Staff.quot_r a b
  simpa [modTally, Staff.box] using congrArg Prod.snd h

/-- Truncated subtraction of tallies: drop the second tally's length from
the first (`cutLists` suffix). -/
def subTally (q : Tally × Tally) : Tally := q.1.drop q.2.length

@[fun_prop]
theorem subTally_poly : Poly subTally := by
  have h : Easy (fun q : Tally × Tally => (q.2, q.1)) := by fun_prop
  unfold subTally
  exact (easy_cut h).sndCompose.poly

theorem subTally_tally (a b : ℕ) :
    subTally (tally a, tally b) = tally (a - b) := by
  apply tally_eq_of_length
  simp [subTally]

theorem subTally_length (a b : ℕ) :
    (subTally (tally a, tally b)).length = a - b := by
  rw [subTally_tally, tally_length]

/-- Addition of tallies is append (`Strip.Dims.mergeTally`). -/
def addTally (q : Tally × Tally) : Tally := q.1 ++ q.2

@[fun_prop]
theorem addTally_poly : Poly addTally := by
  unfold addTally
  fun_prop

theorem addTally_tally (a b : ℕ) :
    addTally (tally a, tally b) = tally (a + b) :=
  Strip.Dims.mergeTally a b

/-! ## The step on tally tuples -/

/-- The scalar monic-division step on a tally tuple
`(tally p, tally a, tally lc, tally sg)`, composing the tally leaves in
exactly the order of
`stepCoeffNat f g i = subModNat p a (mulModNat p lc sg)`
with `subModNat p a b = (a + p - b % p) % p` and
`mulModNat p a b = (a * b) % p`: first `(lc * sg) % p`, then `% p` again,
then truncated subtraction `(a + p) - ((lc * sg) % p) % p`, then `% p`. -/
def stepTally (q : Tally × Tally × Tally × Tally) : Tally :=
  modTally (subTally (addTally (q.2.1, q.1),
      modTally (modTally (mulTally (q.2.2.1, q.2.2.2), q.1), q.1)), q.1)

/-- **`stepTally` is `Poly`** on tally tuples: it is a composition of the
`Poly` leaves `mulTally`, `modTally` (Staff `%`), `addTally` and
`subTally` (truncated `-`) with tuple projections. -/
@[fun_prop]
theorem stepTally_poly : Poly stepTally := by
  unfold stepTally
  fun_prop

/-- Exact value of `stepTally` on tally inputs, for all naturals
(including `p = 0`, where `Nat` `%`/`/` conventions match on both sides):
`stepTally (tally p, tally a, tally lc, tally sg) =
  tally (subModNat p a (mulModNat p lc sg))`. -/
theorem stepTally_tally (pp a lc sg : ℕ) :
    stepTally (tally pp, tally a, tally lc, tally sg) =
      tally (subModNat pp a (mulModNat pp lc sg)) := by
  unfold stepTally subModNat mulModNat
  simp only [mulTally_tally, modTally_tally, subTally_tally, addTally_tally]

/-- Length readback: the output length is exactly the natural formula. -/
theorem stepTally_length (pp a lc sg : ℕ) :
    (stepTally (tally pp, tally a, tally lc, tally sg)).length =
      subModNat pp a (mulModNat pp lc sg) := by
  rw [stepTally_tally, tally_length]

/-! ## Uniform `Staff.Realizes` version -/

/-- **Uniform `Staff.Realizes` of the scalar step in any regime**: from
realizations of `pp, a, lc, sg` (as functions of the index), the formula
`subModNat (pp i) (a i) (mulModNat (pp i) (lc i) (sg i))` is realized,
using only `Realizes.plus` (`+`), `Realizes.times` (`*`), `Realizes.rem`
(`%`) and `Realizes.minused` (truncated `-`), in the exact order
`(a + p - ((lc * sg) % p) % p) % p`. -/
theorem stepCoeffNat_realizes {I : Type} {r : Strip.Regime I}
    {pp a lc sg : I → ℕ}
    (hpp : Staff.Realizes r pp) (ha : Staff.Realizes r a)
    (hlc : Staff.Realizes r lc) (hsg : Staff.Realizes r sg) :
    Staff.Realizes r
      (fun i => subModNat (pp i) (a i) (mulModNat (pp i) (lc i) (sg i))) := by
  have hprod : Staff.Realizes r (fun i => (lc i * sg i) % pp i) :=
    (hlc.times hsg).rem hpp
  have hprod2 : Staff.Realizes r (fun i => ((lc i * sg i) % pp i) % pp i) :=
    hprod.rem hpp
  have hsub : Staff.Realizes r (fun i => (a i + pp i) - ((lc i * sg i) % pp i) % pp i) :=
    (ha.plus hpp).minused hprod2
  have hres := hsub.rem hpp
  simpa only [subModNat, mulModNat] using hres

/-- **Uniform `Staff.Realizes` of the actual `stepCoeffNat`** for families
of polynomials: given polynomial families `F G` and an index family `idx`
whose coefficient least residues `(F i).coeff (idx i)).val`,
`leadingCoeff` values and shifted values `shiftedCoeffVal (F i) (G i) (idx i)`
are realized (with constant prime `p`), the realized function is exactly
`fun i => stepCoeffNat (F i) (G i) (idx i)`. -/
theorem stepCoeffNat_realizes_families {I : Type} {r : Strip.Regime I}
    {F G : I → (ZMod p)[X]} {idx : I → ℕ}
    (ha : Staff.Realizes r (fun i => ((F i).coeff (idx i)).val))
    (hlc : Staff.Realizes r (fun i => (F i).leadingCoeff.val))
    (hsg : Staff.Realizes r (fun i => shiftedCoeffVal (F i) (G i) (idx i))) :
    Staff.Realizes r (fun i => stepCoeffNat (F i) (G i) (idx i)) := by
  have h := stepCoeffNat_realizes (pp := fun _ : I => p) (Staff.Realizes.fix p)
    ha hlc hsg
  simpa only [stepCoeffNat] using h

/-! ## Exact readback for actual polynomial inputs -/

/-- **Exact readback**: for polynomials `f g : (ZMod p)[X]` (prime `p`)
and any index `i`, `stepTally` on the tally tuple of the least residues
`(tally p, tally (f.coeff i).val, tally f.leadingCoeff.val,
tally (shiftedCoeffVal f g i))` is `tally (stepCoeffNat f g i)`; its
length is `stepCoeffNat f g i`, which is `< p` (and the inputs are least
residues `< p`); and casting `stepCoeffNat f g i` back to `ZMod p` gives
the `i`-th coefficient of the monic division step
`f - C f.leadingCoeff * X^(f.natDegree - g.natDegree) * g`
(the formula of `AdaptiveNativeMatrixSub`). -/
theorem stepTally_readback (f g : (ZMod p)[X]) (i : ℕ) :
    stepTally (tally p, tally (f.coeff i).val, tally f.leadingCoeff.val,
        tally (shiftedCoeffVal f g i)) =
      tally (stepCoeffNat f g i) ∧
    (stepTally (tally p, tally (f.coeff i).val, tally f.leadingCoeff.val,
        tally (shiftedCoeffVal f g i))).length =
      stepCoeffNat f g i ∧
    stepCoeffNat f g i < p ∧
    (f.coeff i).val < p ∧ shiftedCoeffVal f g i < p ∧
    ((stepCoeffNat f g i : ℕ) : ZMod p) =
      (f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).coeff i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  refine ⟨?_, ?_, stepCoeffNat_lt f g i, ZMod.val_lt _, shiftedCoeffVal_lt f g i,
    cast_stepCoeffNat_eq_coeff_monicStep f g i⟩
  · rw [stepTally_tally]
    rfl
  · rw [stepTally_tally, tally_length]
    rfl

#print axioms mulTally_tally
#print axioms modTally_tally
#print axioms subTally_tally
#print axioms stepTally_poly
#print axioms stepTally_tally
#print axioms stepCoeffNat_realizes
#print axioms stepCoeffNat_realizes_families
#print axioms stepTally_readback

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
