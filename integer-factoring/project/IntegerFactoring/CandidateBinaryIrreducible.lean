/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLocalCoefficients
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

namespace IntegerFactoring

open Polynomial

noncomputable def binaryPolynomial (degree mask : Nat) : Polynomial (ZMod 2) :=
  X ^ degree + ofFn degree (fun i => (binaryCoefficient mask i : ZMod 2))

theorem binaryPolynomial_monic (d a : Nat) : (binaryPolynomial d a).Monic :=
  monic_X_pow_add (ofFn_degree_lt _)

theorem binaryPolynomial_natDegree (d a : Nat) : (binaryPolynomial d a).natDegree = d := by
  unfold binaryPolynomial
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using ofFn_degree_lt _), natDegree_X_pow]

theorem binaryPolynomial_coeff_lt {d i : Nat} (a : Nat) (hi : i < d) :
    (binaryPolynomial d a).coeff i = (binaryCoefficient a i : ZMod 2) := by
  simp [binaryPolynomial, coeff_X_pow, hi.ne, ofFn_coeff_eq_val_of_lt _ hi]

private theorem binaryPolynomial_coeff {d a : Nat} (ha : a < 2 ^ d) (i : Nat) :
    (binaryPolynomial d a).coeff i = (binaryCoefficient (2 ^ d + a) i : ZMod 2) := by
  rcases lt_trichotomy i d with hi | rfl | hi
  · rw [binaryPolynomial_coeff_lt _ hi]
    simp [binaryCoefficient, Nat.testBit_two_pow_add_gt hi]
  · rw [show (binaryPolynomial i a).coeff i = 1 by
      simpa only [binaryPolynomial_natDegree] using (binaryPolynomial_monic i a).coeff_natDegree]
    simp [binaryCoefficient, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt ha]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [binaryPolynomial_natDegree])]
    have hbound : 2 ^ d + a < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
    have hbit := Nat.testBit_eq_false_of_lt
      (hbound.trans_le (Nat.pow_le_pow_right (by decide) hi))
    simp [binaryCoefficient, hbit]

private theorem binaryCoefficient_representation (d : Nat) (v : Nat → ZMod 2) :
    ∃ a < 2 ^ d, ∀ i < d, (binaryCoefficient a i : ZMod 2) = v i := by
  induction d with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ d ih =>
    obtain ⟨a, ha, hcoeff⟩ := ih
    have hd := ZMod.val_lt (v d)
    have hval : (v d).val = 0 ∨ (v d).val = 1 := by omega
    have hv := ZMod.natCast_zmod_val (v d)
    rcases hval with hzero | hone
    · refine ⟨a, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hcoeff i hlt
      · simpa [binaryCoefficient, Nat.testBit_eq_false_of_lt ha, hzero] using hv
    · refine ⟨2 ^ d + a, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · simpa [binaryCoefficient, Nat.testBit_two_pow_add_gt hlt] using hcoeff i hlt
      · simpa [binaryCoefficient, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt ha, hone] using hv

private theorem monic_eq_of_lowerCoefficients {p q : Polynomial (ZMod 2)} {d : Nat}
    (hp : p.Monic) (hq : q.Monic) (hpd : p.natDegree = d) (hqd : q.natDegree = d)
    (hcoeff : ∀ i < d, p.coeff i = q.coeff i) : p = q := by
  ext i
  rcases lt_trichotomy i d with hi | rfl | hi
  · exact hcoeff i hi
  · exact (hpd ▸ hp.coeff_natDegree).trans (hqd ▸ hq.coeff_natDegree).symm
  · rw [coeff_eq_zero_of_natDegree_lt (hpd.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hqd.trans_lt hi)]

private theorem monic_binaryPolynomial {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    ∃ a < 2 ^ p.natDegree, binaryPolynomial p.natDegree a = p := by
  obtain ⟨a, ha, hcoeff⟩ := binaryCoefficient_representation p.natDegree p.coeff
  refine ⟨a, ha, monic_eq_of_lowerCoefficients (binaryPolynomial_monic ..) hp
    (binaryPolynomial_natDegree ..) rfl fun i hi => ?_⟩
  exact (binaryPolynomial_coeff_lt a hi).trans (hcoeff i hi)

private theorem foldr_range_add (f : Nat → Nat) (n : Nat) :
    (List.range n).foldr (fun j s => f j + s) 0 = ∑ j ∈ Finset.range n, f j := by
  have hfold (xs : List Nat) (z : Nat) :
      xs.foldr (fun j s => f j + s) z = xs.foldr (fun j s => f j + s) 0 + z := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ih, Nat.add_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
    rw [hfold, ih]

/-- Sharing the factor-pair list preserves the nested test at every mask,
so its first successful mask is unchanged. -/
theorem hasCandidateBinaryFactor_eq_nested (degree mask : Nat) :
    hasCandidateBinaryFactor degree mask =
      (List.range' 1 (degree - 1)).any (fun k =>
        (List.range (2 ^ k)).any (fun a =>
          (List.range (2 ^ (degree - k))).any (fun b =>
            (List.range degree).all (fun i =>
              ((∑ j ∈ Finset.range (i + 1),
                ((2 ^ k + a).testBit j).toNat * ((2 ^ (degree - k) + b).testBit (i - j)).toNat) % 2) ==
                  (mask.testBit i).toNat)))) := by
  have hcart (xs ys : List Nat) (p : Nat × Nat → Bool) :
      (cartesian xs ys).any p = xs.any (fun x => ys.any (fun y => p (x, y))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((ys.map fun y => (x, y)) ++ cartesian xs ys).any p = _
      simp only [List.any_append, List.any_map, Function.comp_def, ih, List.any_cons]
  simp only [hasCandidateBinaryFactor, binaryFactorCandidates, List.any_flatMap, hcart,
    List.any_map, Function.comp_def, binaryFactorMatches, binaryProductCoefficient,
    foldr_range_add, binaryCoefficient]

private theorem binaryProductCoefficient_iff {k l a b mask i : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ l) (hi : i < k + l) :
    binaryProductCoefficient (2 ^ k + a) (2 ^ l + b) i = binaryCoefficient mask i ↔
      (binaryPolynomial k a * binaryPolynomial l b).coeff i =
        (binaryPolynomial (k + l) mask).coeff i := by
  rw [binaryProductCoefficient, foldr_range_add, binaryPolynomial_coeff_lt _ hi, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [binaryPolynomial_coeff ha, binaryPolynomial_coeff hb, ← Nat.cast_mul, ← Nat.cast_sum]
  rw [ZMod.natCast_eq_natCast_iff]
  have hbit : binaryCoefficient mask i < 2 := by
    unfold binaryCoefficient
    cases mask.testBit i <;> decide
  simp [Nat.ModEq, Nat.mod_eq_of_lt hbit]

theorem hasCandidateBinaryFactor_iff {degree mask : Nat} :
    hasCandidateBinaryFactor degree mask = true ↔
      ∃ k, 0 < k ∧ k < degree ∧ ∃ a < 2 ^ k, ∃ b < 2 ^ (degree - k),
        binaryPolynomial k a * binaryPolynomial (degree - k) b = binaryPolynomial degree mask := by
  simp only [hasCandidateBinaryFactor, List.any_eq_true]
  constructor
  · rintro ⟨⟨k, a, b⟩, hm, htest⟩
    obtain ⟨hk, hd, ha, hb⟩ := binaryFactorCandidates_mem.mp hm
    have hsum : k + (degree - k) = degree := by omega
    have hmon := (binaryPolynomial_monic k a).mul (binaryPolynomial_monic (degree - k) b)
    have hdegree : (binaryPolynomial k a * binaryPolynomial (degree - k) b).natDegree = degree := by
      rw [natDegree_mul (binaryPolynomial_monic ..).ne_zero (binaryPolynomial_monic ..).ne_zero,
        binaryPolynomial_natDegree, binaryPolynomial_natDegree, hsum]
    refine ⟨k, hk, hd, a, ha, b, hb, monic_eq_of_lowerCoefficients hmon
      (binaryPolynomial_monic ..) hdegree (binaryPolynomial_natDegree ..) (fun i hi => ?_)⟩
    have ht := List.all_eq_true.mp htest i (List.mem_range.mpr hi)
    simpa only [hsum] using
      (binaryProductCoefficient_iff (mask := mask) ha hb (by rwa [hsum])).mp (beq_iff_eq.mp ht)
  · rintro ⟨k, hk, hd, a, ha, b, hb, hprod⟩
    refine ⟨(k, a, b), binaryFactorCandidates_mem.mpr ⟨hk, hd, ha, hb⟩, List.all_eq_true.mpr ?_⟩
    intro i hi
    have hsum : k + (degree - k) = degree := by omega
    apply beq_iff_eq.mpr
    apply (binaryProductCoefficient_iff (mask := mask) ha hb (show i < k + (degree - k) by
      simpa only [hsum] using List.mem_range.mp hi)).mpr
    rw [hsum, hprod]

theorem candidateBinaryFactor_free_iff {degree mask : Nat} (hd : 0 < degree) :
    hasCandidateBinaryFactor degree mask = false ↔ Irreducible (binaryPolynomial degree mask) := by
  rw [(binaryPolynomial_monic ..).irreducible_iff_natDegree]
  have hne : binaryPolynomial degree mask ≠ 1 := by
    intro h
    have hz := congrArg natDegree h
    simp only [binaryPolynomial_natDegree, natDegree_one] at hz
    omega
  constructor
  · intro hfree
    refine ⟨hne, fun p q hp hq hpq => ?_⟩
    by_contra! hpos
    have hsum := congrArg natDegree hpq
    rw [natDegree_mul hp.ne_zero hq.ne_zero, binaryPolynomial_natDegree] at hsum
    have hqdeg : degree - p.natDegree = q.natDegree := by omega
    obtain ⟨a, ha, hpa⟩ := monic_binaryPolynomial hp
    obtain ⟨b, hb, hqb⟩ := monic_binaryPolynomial hq
    have hfound := hasCandidateBinaryFactor_iff.mpr
      ⟨p.natDegree, by omega, by omega, a, ha, b, hqdeg ▸ hb, by rw [hqdeg, hpa, hqb, hpq]⟩
    rw [hfree] at hfound
    contradiction
  · rintro ⟨_, hdeg⟩
    by_contra! h
    obtain ⟨k, hk, hkd, a, _, b, _, hprod⟩ :=
      hasCandidateBinaryFactor_iff.mp (Bool.eq_true_of_not_eq_false h)
    have hz := hdeg _ _ (binaryPolynomial_monic ..) (binaryPolynomial_monic ..) hprod
    simp only [binaryPolynomial_natDegree] at hz
    omega

/-- The executable list search finds a monic irreducible binary polynomial
for every positive degree. A generator of the finite extension supplies the
existence witness for completeness of the search. -/
theorem candidateBinaryMask_exists_irreducible {degree : Nat} (hd : 0 < degree) :
    ∃ a, candidateBinaryMask degree = some a ∧ a < 2 ^ degree ∧
      Irreducible (binaryPolynomial degree a) := by
  let basis := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 degree)
  have hint := Algebra.IsIntegral.isIntegral (R := ZMod 2) basis.gen
  have hdegree : (minpoly (ZMod 2) basis.gen).natDegree = degree :=
    basis.natDegree_minpoly.trans (basis.finrank.symm.trans (GaloisField.finrank 2 hd.ne'))
  obtain ⟨w, hw, hre⟩ := monic_binaryPolynomial (minpoly.monic hint)
  rw [hdegree] at hw hre
  have hfree := (candidateBinaryFactor_free_iff hd).mpr (hre ▸ minpoly.irreducible hint)
  obtain ⟨a, ha⟩ := candidateBinaryMask_exists hw hfree
  obtain ⟨hb, hc⟩ := candidateBinaryMask_spec ha
  exact ⟨a, ha, hb, (candidateBinaryFactor_free_iff hd).mp hc⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
