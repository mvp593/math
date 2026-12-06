/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLocalCoefficientAccuracy
import IntegerFactoring.CandidateReduction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

namespace IntegerFactoring

open Polynomial

private theorem candidateShiftCoefficients_getElem? (degree leading shift j : Nat) (hj : j < degree + 1) :
    (candidateShiftCoefficients degree leading shift)[j]? =
      some (if j = degree then Int.ofNat leading else if j = 0 then -Int.ofNat leading * Int.ofNat shift
        else if j = 1 then -Int.ofNat leading else 0) := by
  have h := List.getElem?_eq_getElem (l := List.range (degree + 1)) (i := j) (by simpa using hj)
  simp [candidateShiftCoefficients, h, List.getElem_range]

private theorem candidateShiftCoefficients_shape (degree leading shift : Nat) :
    (candidateShiftCoefficients degree leading shift).length = degree + 1 ∧
      (candidateShiftCoefficients degree leading shift)[degree]? = some (Int.ofNat leading) := by
  refine ⟨by simp [candidateShiftCoefficients], ?_⟩
  simp [candidateShiftCoefficients_getElem? _ _ _ _ (Nat.lt_succ_self _)]

private theorem candidateShiftCoefficients_polynomial {degree : Nat} (hd : 2 ≤ degree) (ell leading shift : Nat) :
    (polynomialOfCoefficients (candidateShiftCoefficients degree leading shift)).map (Int.castRingHom (ZMod ell)) =
      C (leading : ZMod ell) * (X ^ degree - X - C (shift : ZMod ell)) := by
  ext j
  simp only [coeff_map, polynomialOfCoefficients_coeff, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
  change ((candidateShiftCoefficients degree leading shift)[j]?.getD 0 : ZMod ell) = _
  by_cases hj : j < degree + 1
  · rw [candidateShiftCoefficients_getElem? _ _ _ _ hj]
    by_cases htop : j = degree
    · subst j
      simp [show degree ≠ 0 by omega, show 1 ≠ degree by omega, Int.ofNat_eq_natCast]
    · by_cases hzero : j = 0
      · subst j
        simp [htop, Int.ofNat_eq_natCast, mul_neg, neg_mul]
      · by_cases hone : j = 1
        · subst j
          simp [htop, Int.ofNat_eq_natCast]
        · simp [htop, hzero, hone, Ne.symm hone]
  · rw [List.getElem?_eq_none (by simpa [candidateShiftCoefficients] using Nat.le_of_not_gt hj)]
    have htop : j ≠ degree := by omega
    have hzero : j ≠ 0 := by omega
    have hone : j ≠ 1 := by omega
    simp [htop, hzero, hone, Ne.symm hone]

/-- The right polynomial produced by the executable candidate constructor
has no root in the target field. -/
theorem constructCandidatePolynomials_right_noTargetRoot
    {n base degree gridScale primorial target leading : Nat} {slots : List Bool}
    {p : Perturbation} {out : List Int × List Int}
    (hd : 3 ≤ degree) (hp : 0 < primorial / 2) (ht : target.Prime) (hP : 2 * (primorial / 2) = primorial)
    (hcop : (2 : Nat).gcd (primorial / 2) = 1) (hcoq : primorial.gcd target = 1)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length)
    (hlead : (leading : ZMod target) ≠ 0)
    (hout : constructCandidatePolynomials n base degree gridScale primorial target leading slots p = some out)
    (x : ZMod target) :
    ((polynomialOfCoefficients out.2).map (Int.castRingHom (ZMod target))).eval x ≠ 0 := by
  let : Fact target.Prime := ⟨ht⟩
  obtain ⟨shift, hshift, _, hav⟩ := candidateMissingShift_exists_avoids ht (by omega : 0 < degree)
  obtain ⟨mask, hmask, _, _⟩ := candidateBinaryMask_exists_irreducible (by omega : 0 < degree)
  let left := (linearProduct 1 ((candidateLocalRoots degree target base).map Int.ofNat)).map (Int.ofNat leading * ·)
  let right := candidateShiftCoefficients degree leading shift
  have hlocal : candidateLocalPolynomials degree target base leading = some (left, right) := by
    simp [candidateLocalPolynomials, hshift, left, right]
  have he : candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p = out := by
    simpa [constructCandidatePolynomials, hmask, hlocal, Bind.bind, Option.bind, Pure.pure] using hout
  obtain ⟨hlen, hl⟩ := candidateShiftCoefficients_shape degree leading shift
  have hred := candidatePolynomialsFromResidues_targetReduction (n := n) (base := base)
    (gridScale := gridScale) (mask := mask) hd hp ht.pos hP hcop hcoq hs₁ hs₂ left right p true hlen hl
  dsimp only at hred
  rw [he] at hred
  change (polynomialOfCoefficients out.2).map (Int.castRingHom (ZMod target)) =
    (polynomialOfCoefficients right).map (Int.castRingHom (ZMod target)) at hred
  rw [hred, candidateShiftCoefficients_polynomial (by omega : 2 ≤ degree)]
  simpa using mul_ne_zero hlead (sub_ne_zero.mpr (hav x))

private theorem polynomialValue_scale (x a : Int) (cs : List Int) :
    polynomialValue x (cs.map (a * ·)) = a * polynomialValue x cs := by
  induction cs with
  | nil => simp [polynomialValue]
  | cons c cs ih =>
    change a * c + x * polynomialValue x (cs.map (a * ·)) = a * (c + x * polynomialValue x cs)
    rw [ih, Int.mul_add]
    ac_rfl

private theorem splitCoefficients_polynomial (target leading : Nat) (roots : List Nat) :
    ((polynomialOfCoefficients
      ((linearProduct 1 (roots.map Int.ofNat)).map (Int.ofNat leading * ·))).map
        (Int.castRingHom (ZMod target))) =
      C (leading : ZMod target) * ((roots.map fun (r : Nat) => X - C (r : ZMod target)).prod) := by
  have hp :
      polynomialOfCoefficients ((linearProduct 1 (roots.map Int.ofNat)).map (Int.ofNat leading * ·)) =
        C (Int.ofNat leading) * ((roots.map Int.ofNat).map fun r => X - C r).prod := by
    apply Polynomial.funext
    intro x
    have hfold (rs : List Int) (a : Int) :
        rs.foldl (fun acc r => (1 * x - r) * acc) a = a * (rs.map (x - ·)).prod := by
      induction rs generalizing a with
      | nil => simp
      | cons r rs ih =>
        rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, one_mul]
        ac_rfl
    rw [polynomialOfCoefficients_eval, polynomialValue_scale, linearProduct_value, hfold,
      eval_mul, eval_C, eval_list_prod]
    simp only [one_mul, List.map_map]
    apply congrArg (fun cs : List Int => Int.ofNat leading * cs.prod)
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  rw [hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod]
  simp only [List.map_map, Int.coe_castRingHom, Int.ofNat_eq_natCast, Int.cast_natCast]
  apply congrArg (fun cs : List (Polynomial (ZMod target)) => C (leading : ZMod target) * cs.prod)
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Int.coe_castRingHom, Int.ofNat_eq_natCast, Int.cast_natCast]

private theorem linearRoots_eval_zero_iff {K : Type*} [Field K] (rs : List K) (x : K) :
    ((rs.map fun r => X - C r).prod).eval x = 0 ↔ x ∈ rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
      mul_eq_zero, sub_eq_zero, ih, List.mem_cons]

private theorem linearRoots_derivative_ne_zero {K : Type*} [Field K] {rs : List K}
    (h : rs.Nodup) {x : K} (hx : x ∈ rs) :
    ((rs.map fun r => X - C r).prod).derivative.eval x ≠ 0 := by
  induction rs with
  | nil => simp at hx
  | cons r rs ih =>
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.prod_cons, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, one_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [sub_self, zero_mul, add_zero]
      exact fun hz => hr ((linearRoots_eval_zero_iff rs x).mp hz)
    · rw [(linearRoots_eval_zero_iff rs x).mpr hx, zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (fun he => hr (he ▸ hx))) (ih hnd hx)

/-- The left polynomial splits at the selected distinct residues, which
exclude the common base modulo the target prime. -/
theorem constructCandidatePolynomials_left_targetRoots
    {n base degree gridScale primorial target leading : Nat} {slots : List Bool}
    {p : Perturbation} {out : List Int × List Int}
    (hd : 3 ≤ degree) (hdt : degree < target) (hp : 0 < primorial / 2) (ht : target.Prime)
    (hP : 2 * (primorial / 2) = primorial) (hcop : (2 : Nat).gcd (primorial / 2) = 1)
    (hcoq : primorial.gcd target = 1) (hs₁ : primorial / 2 < 2 ^ slots.length)
    (hs₂ : target < 2 ^ slots.length) (hlead : (leading : ZMod target) ≠ 0)
    (hout : constructCandidatePolynomials n base degree gridScale primorial target leading slots p = some out) :
    let roots := candidateLocalRoots degree target base
    let f := (polynomialOfCoefficients out.1).map (Int.castRingHom (ZMod target))
    (∀ x : ZMod target, f.eval x = 0 ↔ ∃ r ∈ roots, x = (r : ZMod target)) ∧
      f.eval (base : ZMod target) ≠ 0 ∧
      ∀ r ∈ roots, f.derivative.eval (r : ZMod target) ≠ 0 := by
  let : Fact target.Prime := ⟨ht⟩
  let roots := candidateLocalRoots degree target base
  let left := (linearProduct 1 (roots.map Int.ofNat)).map (Int.ofNat leading * ·)
  obtain ⟨shift, hshift, _, _⟩ := candidateMissingShift_exists_avoids ht (by omega : 0 < degree)
  obtain ⟨mask, hmask, _, _⟩ := candidateBinaryMask_exists_irreducible (by omega : 0 < degree)
  let right := candidateShiftCoefficients degree leading shift
  have hlocal : candidateLocalPolynomials degree target base leading = some (left, right) := by
    simp [candidateLocalPolynomials, hshift, left, right, roots]
  have he : candidatePolynomialsFromResidues n base degree gridScale primorial target leading mask slots left right p = out := by
    simpa [constructCandidatePolynomials, hmask, hlocal, Bind.bind, Option.bind, Pure.pure] using hout
  obtain ⟨hcount, hnodup, hrange⟩ := candidateLocalRoots_spec hdt base
  obtain ⟨hlen, hlast⟩ := linearProduct_monic_shape (roots.map Int.ofNat)
  change roots.length = degree at hcount
  rw [List.length_map, hcount] at hlen hlast
  have hlen' : left.length = degree + 1 := by simpa only [left, List.length_map] using hlen
  have hl : left[degree]? = some (Int.ofNat leading) := by simp [left, hlast]
  have hred := candidatePolynomialsFromResidues_targetReduction (n := n) (base := base)
    (gridScale := gridScale) (mask := mask) hd hp ht.pos hP hcop hcoq hs₁ hs₂ left right p false hlen' hl
  dsimp only at hred ⊢
  rw [he] at hred
  change (polynomialOfCoefficients out.1).map (Int.castRingHom (ZMod target)) =
    (polynomialOfCoefficients left).map (Int.castRingHom (ZMod target)) at hred
  rw [hred, splitCoefficients_polynomial]
  let residues := roots.map fun r : Nat => (r : ZMod target)
  let g : Polynomial (ZMod target) := (residues.map fun r => X - C r).prod
  have hg : g = (roots.map fun (r : Nat) => X - C (r : ZMod target)).prod := by
    simp only [g, residues, List.map_map, Function.comp_def]
  rw [← hg]
  change (∀ x : ZMod target, (C (leading : ZMod target) * g).eval x = 0 ↔
    ∃ r ∈ roots, x = (r : ZMod target)) ∧
    (C (leading : ZMod target) * g).eval (base : ZMod target) ≠ 0 ∧
    ∀ r ∈ roots, (C (leading : ZMod target) * g).derivative.eval (r : ZMod target) ≠ 0
  have heval (x : ZMod target) : (C (leading : ZMod target) * g).eval x = 0 ↔ x ∈ residues := by
    rw [eval_mul, eval_C, mul_eq_zero, show g.eval x = 0 ↔ x ∈ residues from linearRoots_eval_zero_iff residues x]
    simp [hlead]
  refine ⟨fun x => ?_, ?_, fun r hr => ?_⟩
  · rw [heval, List.mem_map]
    exact exists_congr (fun r => and_congr_right fun _ => eq_comm)
  · intro hz
    obtain ⟨r, hr, he⟩ := List.mem_map.mp ((heval _).mp hz)
    obtain ⟨hrsmall, hrne⟩ := hrange r hr
    have hval := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hrsmall, ZMod.val_natCast] at hval
    exact hrne hval
  · have hnd : residues.Nodup := by
      apply List.Nodup.map_on _ hnodup
      intro i hi j hj he
      simpa only [ZMod.val_natCast_of_lt (hrange i hi).1, ZMod.val_natCast_of_lt (hrange j hj).1]
        using congrArg ZMod.val he
    have hmem : (r : ZMod target) ∈ residues := List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero hlead (linearRoots_derivative_ne_zero hnd hmem)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
