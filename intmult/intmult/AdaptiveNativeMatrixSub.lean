/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord

/-!
# One explicit monic polynomial-division step at the coefficient level

This file is the `add` (subtraction-step) component for the native matrix
programme described in chapters 03 and 04 of
`intmult-handoff/completion-proof` (monic division by successive leading-term
subtraction, with all scalar work by reductions modulo `p` after every
operation; cf. chapter 03 §3: "reductions mod p after every scalar operation").

For polynomials `f g : (ZMod p)[X]` with `p` prime and `g` monic, one step of
monic division is

  `f - C f.leadingCoeff * X^(f.natDegree - g.natDegree) * g`.

We give its `i`-th coefficient purely in terms of least residues
(`ZMod.val`) and the natural operations `Nat` `.+`, `.*`, `.%`
(mplus the bounded subtraction `(a + p - b % p) % p` below), together with the
bounds `0 ≤ · < p` for every residue involved, and prove that casting that
natural number back to `ZMod p` gives the actual polynomial coefficient.
We also prove the leading-coefficient cancellation at `i = f.natDegree`
(which uses monicity of `g`) and the resulting strict degree drop when
`0 < f.natDegree`.
-/

namespace AdaptiveTape.NativeMatrix

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Modular subtraction on least residues: `(a + p - b % p) % p`.

Adding `p` first makes the truncated natural subtraction agree with genuine
subtraction modulo `p` for every `a ≤ p`, and the outer `% p` keeps the
result a least residue.  Only `Nat` addition, subtraction and `%` are used. -/
def subModNat (p a b : ℕ) : ℕ := (a + p - b % p) % p

/-- Modular multiplication on least residues: `(a * b) % p`. -/
def mulModNat (p a b : ℕ) : ℕ := (a * b) % p

/-- The cast of `subModNat p a b` to `ZMod p` is genuine subtraction
`(a : ZMod p) - (b : ZMod p)`, provided `a` is already bounded by `p`
(e.g. a least residue). -/
theorem cast_subModNat {a b : ℕ} (ha : a ≤ p) :
    ((subModNat p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold subModNat
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hb : b % p ≤ p := (Nat.mod_lt b hp0).le
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega),
    ZMod.natCast_mod, Nat.cast_add]
  simp

/-- Casting `mulModNat` is ordinary multiplication in `ZMod p`. -/
theorem cast_mulModNat (a b : ℕ) :
    ((mulModNat p a b : ℕ) : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  unfold mulModNat
  rw [ZMod.natCast_mod, Nat.cast_mul]

/-- `subModNat p a b` is a least residue: it is `< p` (for `0 < p`). -/
theorem subModNat_lt (hp : 0 < p) (a b : ℕ) : subModNat p a b < p :=
  Nat.mod_lt _ hp

/-- `mulModNat p a b` is a least residue: it is `< p` (for `0 < p`). -/
theorem mulModNat_lt (hp : 0 < p) (a b : ℕ) : mulModNat p a b < p :=
  Nat.mod_lt _ hp

/-- The shifted coefficient of `g` occurring in one division step at index
`i`, as a least residue: `0` below the shift `d = f.natDegree - g.natDegree`,
else the least residue of `g.coeff (i - d)`. -/
def shiftedCoeffVal (f g : (ZMod p)[X]) (i : ℕ) : ℕ :=
  if f.natDegree - g.natDegree ≤ i then
    (g.coeff (i - (f.natDegree - g.natDegree))).val
  else 0

/-- Explicit coefficient-level natural-number formula for one monic
division step.  At index `i` it is the modular subtraction of

* the least residue of `f.coeff i`, minus
* the modular product of the least residue of `f.leadingCoeff` with the
  least residue of the shifted coefficient of `g` at `i`,

computed with `Nat` addition/subtraction/multiplication/modulus only. -/
def stepCoeffNat (f g : (ZMod p)[X]) (i : ℕ) : ℕ :=
  subModNat p (f.coeff i).val
    (mulModNat p f.leadingCoeff.val (shiftedCoeffVal f g i))

/-- Every least residue occurring above is bounded by `p`: `ZMod.val < p`
for `p ≠ 0`, the shifted value is either such a value or `0`, the modular
product and modular subtraction are `%`-reduced. -/
theorem stepCoeffNat_lt (f g : (ZMod p)[X]) (i : ℕ) : stepCoeffNat f g i < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold stepCoeffNat
  exact subModNat_lt hp _ _

theorem shiftedCoeffVal_lt (f g : (ZMod p)[X]) (i : ℕ) :
    shiftedCoeffVal f g i < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  unfold shiftedCoeffVal
  split_ifs
  · exact ZMod.val_lt _
  · exact hp

/-- Coefficient of the scaled shifted divisor in the step, as a polynomial
identity: for every `i`,

`(C f.leadingCoeff * X^(f.natDegree - g.natDegree) * g).coeff i
  = f.leadingCoeff * (if d ≤ i then g.coeff (i - d) else 0)`. -/
theorem coeff_scaledShifted_monicStep (f g : (ZMod p)[X]) (i : ℕ) :
    (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).coeff i =
      f.leadingCoeff *
        (if f.natDegree - g.natDegree ≤ i then
          g.coeff (i - (f.natDegree - g.natDegree)) else 0) := by
  have h : C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g =
      C f.leadingCoeff * (X ^ (f.natDegree - g.natDegree) * g) := by ring
  rw [h, coeff_C_mul, coeff_X_pow_mul']

/-- Cast of the shifted coefficient value. -/
theorem cast_shiftedCoeffVal (f g : (ZMod p)[X]) (i : ℕ) :
    ((shiftedCoeffVal f g i : ℕ) : ZMod p) =
      (if f.natDegree - g.natDegree ≤ i then
        g.coeff (i - (f.natDegree - g.natDegree)) else 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  unfold shiftedCoeffVal
  split_ifs with hd
  · rw [ZMod.natCast_zmod_val]
  · simp

/-- **Main coefficient formula.**  Casting the explicit natural-number
`stepCoeffNat f g i` to `ZMod p` gives the `i`-th coefficient of one
monic division step `f - C f.leadingCoeff * X^(f.natDegree - g.natDegree) * g`.
No assumption on `g` is needed for the formula itself; monicity is used for
the cancellation below. -/
theorem cast_stepCoeffNat_eq_coeff_monicStep (f g : (ZMod p)[X]) (i : ℕ) :
    ((stepCoeffNat f g i : ℕ) : ZMod p) =
      (f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).coeff i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  have hscaled : ∀ a : ZMod p, a = (a.val : ZMod p) := fun a =>
    (ZMod.natCast_zmod_val a).symm
  rw [coeff_sub, coeff_scaledShifted_monicStep]
  unfold stepCoeffNat
  rw [cast_subModNat (ZMod.val_le _), cast_mulModNat, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, cast_shiftedCoeffVal]

/-- The same formula at the level of least residues:
`stepCoeffNat f g i = ((step polynomial).coeff i).val`. -/
theorem stepCoeffNat_eq_val_coeff_monicStep (f g : (ZMod p)[X]) (i : ℕ) :
    stepCoeffNat f g i =
      ZMod.val ((f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).coeff i) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcast := cast_stepCoeffNat_eq_coeff_monicStep (p := p) f g i
  have hlt : stepCoeffNat f g i < p := stepCoeffNat_lt f g i
  have := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this
  exact this

/-- Leading-coefficient cancellation: if `g` is monic and
`g.natDegree ≤ f.natDegree`, the coefficient of one step at the top index
`i = f.natDegree` is the least residue `0`.  This is where monicity of `g`
(`g.leadingCoeff = 1`) and `f.coeff f.natDegree = f.leadingCoeff` are used. -/
theorem stepCoeffNat_at_natDegree_eq_zero {f g : (ZMod p)[X]}
    (hg : g.Monic) (hdeg : g.natDegree ≤ f.natDegree) :
    stepCoeffNat f g f.natDegree = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  have htop : ((stepCoeffNat f g f.natDegree : ℕ) : ZMod p) = 0 := by
    have hfcoeff : f.coeff f.natDegree = f.leadingCoeff := coeff_natDegree
    have hgcoeff : g.coeff g.natDegree = g.leadingCoeff := coeff_natDegree
    have hd : f.natDegree - g.natDegree ≤ f.natDegree := Nat.sub_le _ _
    have hidx : f.natDegree - (f.natDegree - g.natDegree) = g.natDegree :=
      Nat.sub_sub_self hdeg
    rw [cast_stepCoeffNat_eq_coeff_monicStep, coeff_sub,
      coeff_scaledShifted_monicStep, if_pos hd, hidx, hfcoeff, hgcoeff,
      hg.leadingCoeff, mul_one, sub_self]
  have hlt : stepCoeffNat f g f.natDegree < p := stepCoeffNat_lt f g _
  have hval := congrArg ZMod.val htop
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
  exact hval

/-- Degree drop of one monic division step: if `g` is monic,
`g.natDegree ≤ f.natDegree` and `0 < f.natDegree`, then the step polynomial
has `natDegree < f.natDegree`.  (Coefficients above `f.natDegree` vanish for
both `f` and the shifted `g`; the top coefficient cancels by monicity.) -/
theorem natDegree_monicStep_lt {f g : (ZMod p)[X]}
    (hg : g.Monic) (hdeg : g.natDegree ≤ f.natDegree) (hf : 0 < f.natDegree) :
    (f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).natDegree <
      f.natDegree := by
  have hle : (f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).natDegree ≤
      f.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sub, coeff_scaledShifted_monicStep]
    by_cases hNtop : N = f.natDegree
    · subst hNtop
      have hd : f.natDegree - g.natDegree ≤ f.natDegree := Nat.sub_le _ _
      rw [if_pos hd, Nat.sub_sub_self hdeg, coeff_natDegree, coeff_natDegree,
        hg.leadingCoeff, mul_one, sub_self]
    · have hNgt : f.natDegree < N := by omega
      have hf0 : f.coeff N = 0 := coeff_eq_zero_of_natDegree_lt hNgt
      have hd : f.natDegree - g.natDegree ≤ N := le_trans (Nat.sub_le _ _) hNgt.le
      have hgg : g.natDegree < N - (f.natDegree - g.natDegree) := by omega
      have hg0 : g.coeff (N - (f.natDegree - g.natDegree)) = 0 :=
        coeff_eq_zero_of_natDegree_lt hgg
      rw [if_pos hd, hf0, hg0, mul_zero, sub_zero]
  omega

/-- The explicit natural coefficient formula, packaged with its bound and
its cast identity, for every index `i`. -/
theorem stepCoeffNat_spec (f g : (ZMod p)[X]) (i : ℕ) :
    stepCoeffNat f g i < p ∧
      ((stepCoeffNat f g i : ℕ) : ZMod p) =
        (f - C f.leadingCoeff * X ^ (f.natDegree - g.natDegree) * g).coeff i :=
  ⟨stepCoeffNat_lt f g i, cast_stepCoeffNat_eq_coeff_monicStep f g i⟩

#print axioms cast_stepCoeffNat_eq_coeff_monicStep
#print axioms stepCoeffNat_at_natDegree_eq_zero
#print axioms natDegree_monicStep_lt

end AdaptiveTape.NativeMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
