/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshShiftField

/-! Fixed-width binary polynomial long division for the Walsh shift field. -/

namespace AdaptiveTape

open Polynomial OAI.Computability.NearSquareRoot

def binaryCoeff {n : ℕ} (a : Vector (ZMod 2) n) (i : ℕ) : ZMod 2 :=
  if h : i < n then a[i] else 0

def binaryVectorPolynomial {n : ℕ} (a : Vector (ZMod 2) n) : (ZMod 2)[X] :=
  Polynomial.ofFn n fun i => a[i.val]

private theorem binaryVectorPolynomial_coeff {n : ℕ} (a : Vector (ZMod 2) n) (i : ℕ) :
    (binaryVectorPolynomial a).coeff i = binaryCoeff a i := by
  by_cases h : i < n
  · simp [binaryVectorPolynomial, binaryCoeff, h]
  · simp [binaryVectorPolynomial, binaryCoeff, h, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt h)]

def binaryCancel {e n : ℕ} (a : Vector (ZMod 2) n) (q : Vector (ZMod 2) (e + 1))
    (s : ℕ) : Vector (ZMod 2) n :=
  Vector.ofFn fun i =>
    if s ≤ i.val then a[i.val] - binaryCoeff a (e + s) * binaryCoeff q (i.val - s)
    else a[i.val]

private theorem binaryCancel_polynomial {e n : ℕ} (a : Vector (ZMod 2) n)
    (q : Vector (ZMod 2) (e + 1)) (s : ℕ) (hs : e + s < n) :
    binaryVectorPolynomial (binaryCancel a q s) = binaryVectorPolynomial a -
      (C (binaryCoeff a (e + s)) * binaryVectorPolynomial q) * X ^ s := by
  ext i
  simp only [coeff_sub, coeff_mul_X_pow', coeff_C_mul, binaryVectorPolynomial_coeff]
  by_cases hi : i < n
  · by_cases hsi : s ≤ i
    · simp [binaryCancel, binaryCoeff, hi, hsi]
    · simp [binaryCancel, binaryCoeff, hi, hsi]
  · have hsi : s ≤ i := by omega
    have hqi : ¬i - s < e + 1 := by omega
    simp [binaryCoeff, hi, hsi, hqi]

/-- Scan the coefficients from high to low. Each pass keeps a vector of
exactly the input width. The modulus has its leading one included. -/
def binaryMonicRemainder {e n : ℕ} (q : Vector (ZMod 2) (e + 1)) :
    ℕ → Vector (ZMod 2) n → Vector (ZMod 2) n
  | 0, a => a
  | j + 1, a =>
    if e ≤ j then binaryMonicRemainder q j (binaryCancel a q (j - e)) else a

private theorem binaryMonicRemainder_spec {e n : ℕ} (q : Vector (ZMod 2) (e + 1))
    (hq : binaryCoeff q e = 1) (steps : ℕ) (a : Vector (ZMod 2) n) (hn : steps ≤ n)
    (ha : ∀ i, steps ≤ i → binaryCoeff a i = 0) :
    let r := binaryVectorPolynomial (binaryMonicRemainder q steps a)
    ∃ t, r + binaryVectorPolynomial q * t = binaryVectorPolynomial a ∧ r.degree < (e : WithBot ℕ) := by
  induction steps generalizing a with
  | zero =>
    refine ⟨0, by simp [binaryMonicRemainder], ?_⟩
    exact (degree_lt_iff_coeff_zero _ e).2 (fun i _ => by
      simpa only [binaryMonicRemainder, binaryVectorPolynomial_coeff] using ha i (Nat.zero_le i))
  | succ j ih =>
    by_cases h : e ≤ j
    · let next := binaryCancel a q (j - e)
      have hindex : e + (j - e) = j := by omega
      have hnext := binaryCancel_polynomial a q (j - e) (by omega)
      rw [hindex] at hnext
      have hzero (i : ℕ) (hi : j ≤ i) : binaryCoeff next i = 0 := by
        rw [← binaryVectorPolynomial_coeff, show binaryVectorPolynomial next = _ from hnext,
          coeff_sub, coeff_mul_X_pow', coeff_C_mul, binaryVectorPolynomial_coeff,
          binaryVectorPolynomial_coeff, ite_eq_left (by omega)]
        rcases hi.eq_or_lt with rfl | hi
        · rw [show j - (j - e) = e by omega, hq, mul_one, sub_self]
        · rw [ha i (by omega), show binaryCoeff q (i - (j - e)) = 0 by
            simp [binaryCoeff, show ¬i - (j - e) < e + 1 by omega], mul_zero, sub_zero]
      obtain ⟨t, ht, htdeg⟩ := ih next (by omega) hzero
      simp only [binaryMonicRemainder, ite_eq_left h]
      refine ⟨t + C (binaryCoeff a j) * X ^ (j - e), ?_, htdeg⟩
      rw [mul_add, ← add_assoc, ht, show binaryVectorPolynomial next = _ from hnext]
      rw [← mul_assoc, mul_comm (binaryVectorPolynomial q), sub_add_cancel]
    · simp only [binaryMonicRemainder, ite_eq_right h]
      refine ⟨0, by simp, (degree_lt_iff_coeff_zero _ e).2 fun i hi => ?_⟩
      rw [binaryVectorPolynomial_coeff, ha i (by omega)]

theorem binaryMonicRemainder_polynomial {e n : ℕ} (q : Vector (ZMod 2) (e + 1))
    (hq : q[e] = 1) (a : Vector (ZMod 2) n) :
    binaryVectorPolynomial (binaryMonicRemainder q n a) =
      binaryVectorPolynomial a %ₘ binaryVectorPolynomial q := by
  have hcoeff : binaryCoeff q e = 1 := by simpa [binaryCoeff] using hq
  have hm : (binaryVectorPolynomial q).Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one e
    · exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos _) _)
    · rwa [binaryVectorPolynomial_coeff]
  have he : (binaryVectorPolynomial q).natDegree = e := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos _) _)
    · rw [binaryVectorPolynomial_coeff, hcoeff]
      exact one_ne_zero
  obtain ⟨t, ht, hd⟩ := binaryMonicRemainder_spec q hcoeff n a le_rfl
    (fun i hi => by simp [binaryCoeff, Nat.not_lt_of_ge hi])
  have hdeg : (binaryVectorPolynomial q).degree = (e : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, he]
  exact (div_modByMonic_unique t _ hm ⟨ht, lt_of_lt_of_eq hd hdeg.symm⟩).2.symm

/-- Expand the binary word to its coefficient vector and append the leading one. -/
def binaryModulusCoefficients (d : ℕ) (word : Fin (2 ^ d)) : Vector (ZMod 2) (d + 1) :=
  Vector.ofFn (Fin.snoc (α := fun _ => ZMod 2) ((KernelComputableAddress.packSig d).symm word) 1)

theorem binaryModulusCoefficients_polynomial (d : ℕ) (word : Fin (2 ^ d)) :
    binaryVectorPolynomial (binaryModulusCoefficients d word) =
      binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm word) := by
  unfold binaryVectorPolynomial binaryModulusCoefficients binaryMonicPolynomial
  congr 1
  funext i
  simp

theorem binaryModulusCoefficients_leading (d : ℕ) (word : Fin (2 ^ d)) :
    (binaryModulusCoefficients d word)[d] = 1 := by
  simp only [binaryModulusCoefficients, Vector.getElem_ofFn]
  change Fin.snoc (α := fun _ => ZMod 2) ((KernelComputableAddress.packSig d).symm word)
    1 (Fin.last d) = 1
  simp

def binaryVectorZero {n : ℕ} (a : Vector (ZMod 2) n) : Bool :=
  (List.finRange n).all fun i => a[i.val] == 0

theorem binaryVectorZero_iff {n : ℕ} (a : Vector (ZMod 2) n) :
    binaryVectorZero a = true ↔ binaryVectorPolynomial a = 0 := by
  simp only [binaryVectorZero, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro h
    ext i
    rw [binaryVectorPolynomial_coeff, coeff_zero]
    by_cases hi : i < n
    · simpa [binaryCoeff, hi] using h ⟨i, hi⟩
    · simp [binaryCoeff, hi]
  · intro h i
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h
    simpa only [binaryVectorPolynomial_coeff, binaryCoeff, dite_eq_left i.isLt, coeff_zero] using hc

/-- Test candidate words by bounded long division against each possible
monic divisor through degree `d / 2`. -/
def binaryModulusTest (d : ℕ) (word : Fin (2 ^ d)) : Bool :=
  let a := binaryModulusCoefficients d word
  (List.range (d / 2)).all fun j =>
    (List.finRange (2 ^ (j + 1))).all fun divisor =>
      !binaryVectorZero (binaryMonicRemainder (binaryModulusCoefficients (j + 1) divisor) (d + 1) a)

theorem binaryModulusTest_iff (d : ℕ) (hd : 0 < d) (word : Fin (2 ^ d)) :
    binaryModulusTest d word = true ↔
      Irreducible (binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm word)) := by
  have htest (e : ℕ) (divisor : Fin (2 ^ e)) :
      (!binaryVectorZero (binaryMonicRemainder (binaryModulusCoefficients e divisor) (d + 1)
        (binaryModulusCoefficients d word))) = true ↔
      binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm word) %ₘ
        binaryMonicPolynomial e ((KernelComputableAddress.packSig e).symm divisor) ≠ 0 := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    rw [binaryVectorZero_iff,
      binaryMonicRemainder_polynomial _ (binaryModulusCoefficients_leading _ _),
      binaryModulusCoefficients_polynomial, binaryModulusCoefficients_polynomial]
  simp only [binaryModulusTest, List.all_eq_true, List.mem_range, List.mem_finRange, true_implies,
    htest, binaryMonicPolynomial_irreducible_iff d hd]
  constructor
  · intro h e he hbound divisor
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    simpa using h j (by omega) (KernelComputableAddress.packSig _ divisor)
  · intro h j hj divisor
    exact h (j + 1) (by omega) (by omega) ((KernelComputableAddress.packSig _).symm divisor)

/-- Return the first accepted binary word in ascending radix-two order. -/
def findBinaryShiftModulus (d : ℕ) : Option (Fin (2 ^ d)) :=
  (List.finRange (2 ^ d)).find? (binaryModulusTest d)

theorem findBinaryShiftModulus_spec (d : ℕ) (hd : 0 < d) :
    ∃ word, findBinaryShiftModulus d = some word ∧
      Irreducible (binaryMonicPolynomial d ((KernelComputableAddress.packSig d).symm word)) := by
  obtain ⟨p, hp, hirr, hdegree⟩ := exists_binaryShiftModulus d (Nat.ne_of_gt hd)
  have hvalid : ∃ word : Fin (2 ^ d), binaryModulusTest d word = true := by
    subst d
    refine ⟨KernelComputableAddress.packSig _ (fun i => p.coeff i.val),
      (binaryModulusTest_iff _ hd _).2 ?_⟩
    rwa [Equiv.symm_apply_apply, binaryMonicPolynomial_covers hp]
  obtain ⟨word, htest⟩ := hvalid
  have hfound : (findBinaryShiftModulus d).isSome := List.find?_isSome.mpr
    ⟨word, List.mem_finRange _, htest⟩
  cases hres : findBinaryShiftModulus d with
  | none => simp [hres] at hfound
  | some result =>
    exact ⟨result, rfl, (binaryModulusTest_iff d hd result).1 (List.find?_some hres)⟩

def walshShiftModulusWord (k : ℕ) : Fin (2 ^ walshShiftDegree k) :=
  (findBinaryShiftModulus (walshShiftDegree k)).getD ⟨0, by positivity⟩

def walshShiftModulus (k : ℕ) : (ZMod 2)[X] :=
  binaryMonicPolynomial (walshShiftDegree k)
    ((KernelComputableAddress.packSig (walshShiftDegree k)).symm (walshShiftModulusWord k))

theorem walshShiftModulus_spec (k : ℕ) :
    (walshShiftModulus k).Monic ∧ Irreducible (walshShiftModulus k) ∧
      (walshShiftModulus k).natDegree = walshShiftDegree k := by
  have hpos : 0 < walshShiftDegree k := by
    change 0 < Nat.clog 2 (walshQueryCount k)
    rw [walshQueryCount_clog]
    omega
  obtain ⟨word, hw, hi⟩ := findBinaryShiftModulus_spec _ hpos
  exact ⟨binaryMonicPolynomial_monic _ _, by simpa [walshShiftModulus, walshShiftModulusWord, hw] using hi,
    binaryMonicPolynomial_natDegree _ _⟩

end AdaptiveTape

#print axioms AdaptiveTape.binaryMonicRemainder_polynomial
#print axioms AdaptiveTape.findBinaryShiftModulus_spec
#print axioms AdaptiveTape.walshShiftModulus_spec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
