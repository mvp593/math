/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateTemplateCorrespondence
import IntegerFactoring.FactoringParameters
import IntegerFactoring.CandidateLocalCoefficientAccuracy
import Cogentic.Construction

namespace IntegerFactoring

open Polynomial
open scoped BigOperators
open Cogentic

private theorem upstreamRootDigits_eq (n d bits lo : Nat) :
    rootDigits n d bits lo = floorRootDigits n d bits lo := by
  induction bits generalizing lo with
  | zero => rfl
  | succ bits ih =>
    simp only [rootDigits, floorRootDigits, ih]
    split <;> rfl

theorem upstreamDegree_eq (bits : Nat) : Fixed.d bits = factoringDegree bits :=
  (factoringDegree_eq_nthRoot bits).symm

theorem upstreamTargetBits_eq (bits : Nat) : Fixed.beta bits = factoringTargetBits bits := by
  simp only [Fixed.beta, Fixed.h, Fixed.z, upstreamDegree_eq, factoringTargetBits, factoringHeight, factoringLog]

theorem upstreamTarget_mem_iff (bits target : Nat) :
    target ∈ Cogentic.dyadicTargets (Fixed.beta bits) ↔ target ∈ factoringTargetPrimes bits := by
  simp only [Cogentic.mem_dyadicTargets, mem_factoringTargetPrimes, upstreamTargetBits_eq, factoringTargetBound]

theorem upstreamBox_mem_iff {bits : Nat} {p : Perturbation} :
    p ∈ factoringCoefficientBox bits ↔
    (1 ≤ p.1.1 ∧ p.1.1 ≤ 2 * bits ^ 2 * Fixed.U bits * Fixed.A bits) ∧
    (1 ≤ p.1.2 ∧ p.1.2 ≤ 2 * bits ^ 2 * Fixed.U bits) ∧
    (1 ≤ p.2.1 ∧ p.2.1 ≤ 2 * bits ^ 2 * Fixed.U bits * Fixed.A bits) ∧
    (1 ≤ p.2.2 ∧ p.2.2 ≤ 2 * bits ^ 2 * Fixed.U bits) := by
  have hU : Fixed.U bits = factoringBoxScale bits := by
    simp only [Fixed.U, Fixed.v, Fixed.h, Fixed.z, upstreamDegree_eq, factoringBoxScale, factoringScale,
      factoringHeight, factoringLog]
  have hA : Fixed.A bits = factoringWidth bits := by
    simp only [Fixed.A, Fixed.h, Fixed.z, upstreamDegree_eq, factoringWidth, factoringHeight, factoringLog]
  simp only [factoringCoefficientBox, factoringNarrowBound, coefficientBox_mem, List.mem_range'_1, hU, hA,
    factoringBracketBudget, Nat.mul_assoc]
  omega

theorem upstreamBox_bounds {bits : Nat} {p : Perturbation}
    (h : p ∈ factoringCoefficientBox bits) :
    p.1.1 ≤ 2 * bits ^ 2 * Fixed.U bits * Fixed.A bits ∧
    p.1.2 ≤ 2 * bits ^ 2 * Fixed.U bits ∧
    p.2.1 ≤ 2 * bits ^ 2 * Fixed.U bits * Fixed.A bits ∧
    p.2.2 ≤ 2 * bits ^ 2 * Fixed.U bits := by
  obtain ⟨ha, hb, hc, hd⟩ := upstreamBox_mem_iff.mp h
  exact ⟨ha.2, hb.2, hc.2, hd.2⟩

theorem upstreamRootBase_eq (n : Nat) :
    Fixed.rootBase n = factoringRootBase n := by
  simp only [Fixed.rootBase, factoringRootBase, upstreamDegree_eq, upstreamRootDigits_eq]

theorem upstreamLeadingCoefficient_eq (n : Nat) :
    Construction.leadingCoefficient n = factoringLeadingCoefficient n := by
  simp only [Construction.leadingCoefficient, factoringLeadingCoefficient, factoringLeadingExponent,
    factoringAmplitude, factoringBracketBudget, upstreamDegree_eq, Fixed.A, Fixed.B, Fixed.K₁, Fixed.U, Fixed.beta,
    Fixed.v, Fixed.h, Fixed.z, upstreamRootBase_eq, factoringWidth,
    factoringGuard, factoringBoxScale, factoringTargetBound, factoringTargetBits, factoringScale,
    factoringHeight, factoringLog, factoringPrimorial_eq_primorial]

theorem upstreamEval_eq {R : Type*} [CommRing R] (cs : List R) (x : R) :
    Construction.eval x cs = (polynomialOfCoefficients cs).eval x := by
  induction cs with
  | nil => simp [Construction.eval, polynomialOfCoefficients]
  | cons c cs ih => simp [Construction.eval, polynomialOfCoefficients, ih]

private theorem upstreamFromRoots_polynomial (roots : List ℚ) :
    polynomialOfCoefficients (Construction.fromRoots roots) =
      (roots.map (fun r => X - C r)).prod := by
  apply Polynomial.funext
  intro x
  have h (rs seed : List ℚ) :
      Construction.eval x (rs.foldl (fun p r => Construction.linear r 0 p) seed) =
        Construction.eval x seed * (rs.map fun r => x - r).prod := by
    induction rs generalizing seed with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, ih, Construction.eval_linear, zero_add, List.map_cons, List.prod_cons]
      ac_rfl
  rw [← upstreamEval_eq, Construction.fromRoots, h, Polynomial.eval_list_prod]
  simp only [Construction.eval, mul_zero, add_zero, one_mul, List.map_map, Function.comp_def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem upstreamFromRoots_eq (roots : List Int) :
    Construction.fromRoots roots = linearProduct 1 roots := by
  have h (r prev : Int) (cs : List Int) :
      Construction.linear r prev cs = multiplyLinear 1 r prev cs := by
    induction cs generalizing prev with
    | nil => simp [Construction.linear, multiplyLinear]
    | cons c cs ih => simp [Construction.linear, multiplyLinear, ih]
  simp only [Construction.fromRoots, linearProduct, h]

private theorem upstreamBinaryMask_eq {degree mask : Nat}
    (hmask : candidateBinaryMask degree = some mask) : Construction.binaryMask degree = mask := by
  have h (j : Nat) : Construction.hasBinaryFactor degree j = hasCandidateBinaryFactor degree j := by
    simpa only [hasCandidateBinaryFactor_eq_nested, Construction.hasBinaryFactor, Construction.bitCoeff]
  unfold Construction.binaryMask
  simp only [h]
  change (candidateBinaryMask degree).getD 0 = mask
  rw [hmask]
  rfl

private theorem upstreamMissingShift_eq {degree target shift : Nat} (ht : 0 < target)
    (hshift : candidateMissingShift degree target = some shift) :
    Construction.missingShift degree target = shift := by
  rw [candidateMissingShift_eq_int_image degree target ht] at hshift
  simpa [Construction.missingShift, ModularPower.powMod_def, Int.ofNat_eq_coe] using
    congrArg (fun v : Option Nat => v.getD 0) hshift

private theorem upstreamLocalCoeffs_eq {degree target base leading shift : Nat} (ht : 0 < target)
    (hshift : candidateMissingShift degree target = some shift) (second : Bool) :
    Construction.localCoeffs degree target base leading second =
      (if second then candidateShiftCoefficients degree leading shift
       else (linearProduct 1 ((candidateLocalRoots degree target base).map Int.ofNat)).map
         (Int.ofNat leading * ·)) := by
  cases second
  · simp [Construction.localCoeffs, Construction.wanted, candidateLocalRoots, upstreamFromRoots_eq]
  · simp [Construction.localCoeffs, candidateShiftCoefficients, upstreamMissingShift_eq ht hshift]

private theorem upstreamTemplateCoeff {degree width : Nat} (leading j : Nat) (second : Bool) :
    (C (leading : ℚ) * ((List.range degree).map fun k =>
      X - C ((width : ℚ) * candidateCenter degree second k)).prod).coeff j =
      (leading : ℚ) *
        (Construction.fromRoots ((Construction.targets degree second).map ((width : ℚ) * ·))).getD j 0 := by
  have he : (Construction.targets degree second).map ((width : ℚ) * ·) =
      (List.range degree).map (fun k => (width : ℚ) * candidateCenter degree second k) := by
    simp only [Construction.targets, candidateCenter, List.map_map, Function.comp_def, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [coeff_C_mul, he, List.getD_eq_getElem?_getD]
  congr 1
  rw [← polynomialOfCoefficients_coeff, upstreamFromRoots_polynomial]
  simp only [List.map_map, Function.comp_def]

private theorem upstreamPreliminary_eq
    {degree width base primorial target leading mask shift : Nat} {slots : List Bool}
    (hw : 0 < width) (hp : 0 < primorial / 2) (ht : 0 < target)
    (hc₂ : (2 : Nat).Coprime (primorial / 2)) (hcT : primorial.Coprime target)
    (hsP : primorial / 2 < 2 ^ slots.length) (hsT : target < 2 ^ slots.length)
    (hmask : candidateBinaryMask degree = some mask) (hshift : candidateMissingShift degree target = some shift)
    (second : Bool) :
    preliminaryCandidateCoefficients degree width primorial target leading mask second slots
      (if second then candidateShiftCoefficients degree leading shift
        else (linearProduct 1 ((candidateLocalRoots degree target base).map Int.ofNat)).map
          (Int.ofNat leading * ·)) =
      Construction.preliminary degree width base primorial target leading second := by
  let localCoeffs := if second then candidateShiftCoefficients degree leading shift
    else (linearProduct 1 ((candidateLocalRoots degree target base).map Int.ofNat)).map
      (Int.ofNat leading * ·)
  have hlocal : Construction.localCoeffs degree target base leading second = localCoeffs :=
    upstreamLocalCoeffs_eq ht hshift second
  change preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs = _
  apply List.ext_getElem (by simp [Construction.preliminary, preliminaryCandidateCoefficients_length])
  intro j h₁ h₂
  have hj : j < degree := by simpa only [preliminaryCandidateCoefficients_length] using h₁
  have h := preliminaryCandidateCoefficients_eq_canonical (leading := leading) (mask := mask)
    hj hw hp ht hc₂ hcT hsP hsT second localCoeffs
  dsimp only at h
  rw [List.getElem?_eq_getElem h₁, Option.getD_some, upstreamTemplateCoeff] at h
  simp only [Construction.preliminary, List.getElem_map, List.getElem_range]
  try dsimp only
  rw [upstreamBinaryMask_eq hmask, hlocal]
  have crt_eq {n m : Nat} (hc : n.Coprime m) (a b : Nat) :
      Construction.crt n m a b = (Nat.chineseRemainder hc a b).val := by
    simp only [Construction.crt, dite_eq_left hc]
  rw [crt_eq hc₂, crt_eq hcT]
  have lookup : localCoeffs.getD j 0 = localCoeffs[j]?.getD 0 := List.getD_eq_getElem?_getD ..
  simp only [Construction.bitCoeff, Construction.modulusResidue, Construction.nearest, lookup,
    List.getD_eq_getElem?_getD]
  rw [lookup]
  simpa only [Int.ofNat_eq_natCast,
    List.getD_eq_getElem?_getD] using h

private theorem upstreamCorrection_eq {n base step leading : Nat}
    (hco : step.Coprime n) (slots : List Bool) (hs : n < 2 ^ slots.length) (low : List Int) :
    Construction.corrected n base step leading low =
      correctedCandidatePolynomial n base step leading slots low := by
  have hlow (t : Nat) (cs : List Int) :
      Construction.correctLower base step t cs = correctLowCoefficients base step t cs := by
    induction cs generalizing t with
    | nil => rfl
    | cons a cs ih => simp [Construction.correctLower, correctLowCoefficients, ih, Int.ofNat_eq_natCast]
  simp only [Construction.corrected, Construction.correction, Construction.modulusResidue, hlow,
    correctedCandidatePolynomial, upstreamEval_eq, polynomialOfCoefficients_eval,
    candidateCorrection_eq_gcdA hco slots hs]
  rfl

theorem upstreamPerturb_eq (step base u v : Nat) (cs : List Int) :
    Construction.perturb step base u v cs = perturbCandidatePolynomial step base u v cs := by
  rcases cs with (_ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩) <;> rfl

set_option maxHeartbeats 1000000 in
/-- The local constructor returns both of the fields used by the pinned rank theorem. -/
theorem factoringCandidateFields_eq_upstream {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} (hn : 0 < n)
    (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    let P := Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2
    fields = (P.first, P.second) := by
  obtain ⟨hcrt, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn hlarge htarget hout
  have hb : 0 < factoringLog n := by simp [factoringLog]
  have ht := (mem_factoringTargetPrimes.mp htarget).1
  have hd : 0 < factoringDegree (factoringLog n) := by omega
  have hd₂ : 2 ≤ factoringDegree (factoringLog n) := by omega
  let bits := factoringLog n
  let degree := factoringDegree bits
  let width := factoringWidth bits
  let base := factoringRootBase n
  let leading := factoringLeadingCoefficient n
  let primorial := factoringPrimorial degree
  let slots := factoringCandidateSlots n target
  have hCRT : (primorial * target).Coprime n := hcrt
  have hw : 0 < width := Nat.two_pow_pos _
  have hp : 0 < primorial / 2 := factoringPrimorial_half_pos hd₂
  have hc₂ := Nat.coprime_two_left.mpr (factoringPrimorial_half_odd hd₂)
  have hcT := (factoringTarget_coprime_primorial hb htarget).symm
  obtain ⟨hsN, hsP, hsT⟩ := factoringCandidateSlots_bounds n target
  obtain ⟨mask, hmask, _, _⟩ := candidateBinaryMask_exists_irreducible hd
  obtain ⟨shift, hshift, _, _⟩ := candidateMissingShift_exists_avoids ht hd
  have hp' : primorial = _root_.primorial (Fixed.d (n.log2 + 1)) := by
    simp only [primorial, degree, bits, factoringPrimorial_eq_primorial, upstreamDegree_eq, factoringLog]
  have hd' : degree = Fixed.d (n.log2 + 1) := (upstreamDegree_eq _).symm
  have hw' : width = Fixed.A (n.log2 + 1) := by
    simp only [width, factoringWidth, bits, factoringHeight, Fixed.A, Fixed.h, Fixed.z,
      upstreamDegree_eq, factoringLog]
  unfold factoringCandidateFields constructCandidatePolynomials at hfields
  have h0 : candidatePolynomialsFromResidues n base degree width primorial target leading mask slots
      ((linearProduct 1 ((candidateLocalRoots degree target base).map Int.ofNat)).map (Int.ofNat leading * ·))
      (candidateShiftCoefficients degree leading shift) p = fields := by
    simpa [hmask, hshift, candidateLocalPolynomials, base, leading, degree, width, primorial, slots,
      bits, Bind.bind, Option.bind, Pure.pure] using hfields
  rw [← h0]
  have hpre (side : Bool) := upstreamPreliminary_eq (base := base) (leading := leading)
    hw hp ht.pos hc₂ hcT hsP hsT hmask hshift side
  have hpre0 := hpre false
  have hpre1 := hpre true
  simp only [Bool.false_eq_true, if_false] at hpre0
  simp only [if_true] at hpre1
  unfold candidatePolynomialsFromResidues correctedCandidatePair Construction.construct
  dsimp only
  rw [hpre0, hpre1]
  rw [← upstreamCorrection_eq hCRT slots hsN, ← upstreamCorrection_eq hCRT slots hsN]
  simp only [if_true, Bool.false_eq_true, if_false,
    ← upstreamPerturb_eq, hd', hw', hp',
    base, leading, ← upstreamRootBase_eq, ← upstreamLeadingCoefficient_eq]
  simp only [upstreamDegree_eq, factoringLog]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
