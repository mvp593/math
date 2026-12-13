/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTab
import AdaptiveNativeRowMono

/-!
# The row `X^h - 1` by one monic subtraction step

Per chapters 03 (§2: every `1 - q^i`/`X^h - 1` factor is realised by
explicit coefficient subtraction with reductions mod `p` after every
scalar operation, and §3 in general) and 04 (trace by construction: a
fixed composition of `Poly` leaves) of
`intmult-handoff/completion-proof`, this file builds, from inputs
`(tally n, tally p, tally h)`, the row encoding `X^h - 1` at length
`n` over `ZMod p`:

* the constant row `1` is `monoT (n, 0)` (`AdaptiveNativeRowMono`),
  i.e. `enc n (X^0) = enc n 1`;
* `powSubT` is one `zipStep` (the coefficientwise monic step
  `a ↦ a - lc * b` of `AdaptiveNativePolySub`) with `lc = tally 1`,
  first row `monoT (n, h) = enc n (X^h)` and second row the constant
  `1` row.  Coefficientwise this is
  `subModNat p ((X^h).coeff i).val ((1).coeff i).val`, whose cast to
  `ZMod p` is `(X^h - 1).coeff i` (`cast_subModNat`).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.NativeMatrix
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-! ## The constant `1` row -/

/-- The constant row `1` of length `tally n`, from `(tally n, tally _)`:
the `j = 0` monomial row. -/
def oneT (q : Tally × Tally) : Row :=
  monoT (q.1, tally 0)

theorem oneT_poly : Poly oneT := by
  have hprep : Poly (fun q : Tally × Tally => (q.1, tally 0)) := by
    have he : Easy (fun q : Tally × Tally => (q.1, tally 0)) := by fun_prop
    exact he.poly
  exact hprep.compose monoT_poly

/-- `oneT` on tally inputs is the encoding of the constant polynomial
`1` (for prime `p`). -/
theorem oneT_enc (n p' : ℕ) :
    oneT (tally n, tally p') = enc n (1 : (ZMod p)[X]) := by
  unfold oneT
  rw [monoT_enc (p := p)]
  simp

theorem oneT_length_tally (n p' : ℕ) :
    (oneT (tally n, tally p')).length = n := by
  unfold oneT
  rw [monoT_length]

/-! ## `powSubT`: the row `X^h - 1` -/

/-- From `(tally n, tally p, tally h)`: one `zipStep` with leading
coefficient `tally 1` applied to the monomial row `X^h` and the
constant `1` row, i.e. coefficientwise `(X^h).coeff i - 1.coeff i`
mod `p`. -/
def powSubT (q : Tally × Tally × Tally) : Row :=
  zipStep ((q.2.1, tally 1), monoT (q.1, q.2.2), oneT (q.1, q.2.1))

/-- **`powSubT` is `Poly`**: tuple preparations are `Easy`, `monoT`,
`oneT` and `zipStep` are `Poly`. -/
theorem powSubT_poly : Poly powSubT := by
  have hmono : Poly (fun q : Tally × Tally × Tally => monoT (q.1, q.2.2)) := by
    have he : Easy (fun q : Tally × Tally × Tally =>
        ((q.1, q.2.2) : Tally × Tally)) := by fun_prop
    exact he.poly.compose monoT_poly
  have hone : Poly (fun q : Tally × Tally × Tally => oneT (q.1, q.2.1)) := by
    have he : Easy (fun q : Tally × Tally × Tally =>
        ((q.1, q.2.1) : Tally × Tally)) := by fun_prop
    exact he.poly.compose oneT_poly
  have hctx : Poly (fun q : Tally × Tally × Tally =>
      ((q.2.1, tally 1) : Tally × Tally)) := by
    have he : Easy (fun q : Tally × Tally × Tally =>
        ((q.2.1, tally 1) : Tally × Tally)) := by fun_prop
    exact he.poly
  have hprep : Poly (fun q : Tally × Tally × Tally =>
      (((q.2.1, tally 1) : Tally × Tally),
        monoT (q.1, q.2.2), oneT (q.1, q.2.1))) :=
    hctx.pair (hmono.pair hone)
  exact hprep.compose zipStep_poly

/-- Length on tally inputs: the output row has length `n`. -/
theorem powSubT_tally_length (n p' h : ℕ) :
    (powSubT (tally n, tally p', tally h)).length = n := by
  unfold powSubT
  rw [zipStep_length, monoT_length, oneT_length_tally]
  simp

/-- Entry (`getElem?` form) of the monomial row at a valid index. -/
theorem monoT_getElem?_tally (n j i : ℕ) (hi : i < n) :
    (monoT (tally n, tally j))[i]? =
      some (tally ((X ^ j : (ZMod p)[X]).coeff i).val) := by
  rw [monoT_enc (p := p)]
  simp [enc, hi]

/-- Entry (`getElem?` form) of the constant `1` row at a valid index. -/
theorem oneT_getElem?_tally (n p' i : ℕ) (hi : i < n) :
    (oneT (tally n, tally p'))[i]? =
      some (tally ((1 : (ZMod p)[X]).coeff i).val) := by
  rw [oneT_enc (p := p)]
  simp [enc, hi]

/-- Entry of the monomial row at a valid index, as a tally. -/
theorem monoT_getElem_tally (n j i : ℕ) (hi : i < n)
    (h' : i < (monoT (tally n, tally j)).length) :
    (monoT (tally n, tally j))[i]'h' =
      tally ((X ^ j : (ZMod p)[X]).coeff i).val := by
  have hq := monoT_getElem?_tally (p := p) n j i hi
  rw [List.getElem?_eq_getElem h'] at hq
  exact Option.some.inj hq

/-- Entry of the constant `1` row at a valid index, as a tally. -/
theorem oneT_getElem_tally (n p' i : ℕ) (hi : i < n)
    (h' : i < (oneT (tally n, tally p')).length) :
    (oneT (tally n, tally p'))[i]'h' =
      tally ((1 : (ZMod p)[X]).coeff i).val := by
  have hq := oneT_getElem?_tally (p := p) n p' i hi
  rw [List.getElem?_eq_getElem h'] at hq
  exact Option.some.inj hq

/-- **Exact encoding**: for prime `p` and positive `h`, on tally inputs
`powSubT` is the length-`n` encoding of `X^h - 1` over `ZMod p`. -/
theorem powSubT_enc (n h : ℕ) (_hh : 0 < h) :
    powSubT (tally n, tally p, tally h) =
      enc n ((X ^ h - 1 : (ZMod p)[X])) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  apply List.ext_getElem
  · rw [powSubT_tally_length]
    simp [enc]
  · intro i hi1 hi2
    have hin : i < n := by
      rwa [powSubT_tally_length] at hi1
    -- the `i`-th entry of `powSubT`: one monic step with `lc = 1`
    have hstep : (powSubT (tally n, tally p, tally h))[i]'hi1 =
        stepTally (tally p,
          (monoT (tally n, tally h))[i]'(by rw [monoT_length]; exact hin),
          tally 1,
          (oneT (tally n, tally p))[i]'(by rw [oneT_length_tally]; exact hin)) := by
      unfold powSubT
      exact zipStep_getElem _ i hi1
    rw [hstep, monoT_getElem_tally (p := p) n h i hin _, oneT_getElem_tally (p := p) n p i hin _,
      stepTally_tally]
    -- the target entry
    have henc : (enc n ((X ^ h - 1 : (ZMod p)[X])))[i]'hi2 =
        tally (((X ^ h - 1 : (ZMod p)[X]).coeff i).val) := by
      simp [enc]
    rw [henc]
    congr 1
    -- natural equality of least residues, via casts to `ZMod p`
    have hcast : ((subModNat p ((X ^ h : (ZMod p)[X]).coeff i).val
          (mulModNat p 1 ((1 : (ZMod p)[X]).coeff i).val) : ℕ) : ZMod p) =
        ((X ^ h - 1 : (ZMod p)[X]).coeff i) := by
      rw [cast_subModNat (ZMod.val_le _), cast_mulModNat,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, coeff_sub]
      simp
    have hlt : subModNat p ((X ^ h : (ZMod p)[X]).coeff i).val
        (mulModNat p 1 ((1 : (ZMod p)[X]).coeff i).val) < p :=
      subModNat_lt hp _ _
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    exact hval

#print axioms oneT_poly
#print axioms oneT_enc
#print axioms powSubT_poly
#print axioms powSubT_tally_length
#print axioms powSubT_enc

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
