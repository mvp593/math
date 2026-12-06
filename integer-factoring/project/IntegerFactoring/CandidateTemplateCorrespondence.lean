/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateGeometry
import IntegerFactoring.CandidateReduction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Polynomial.Roots

namespace IntegerFactoring

open Polynomial

private theorem polynomialOfCoefficients_eval_rat (cs : List ℚ) (x : ℚ) :
    (polynomialOfCoefficients cs).eval x = rationalHorner x cs := by
  induction cs with
  | nil => simp [polynomialOfCoefficients, rationalHorner]
  | cons a cs ih =>
    change (C a + X * polynomialOfCoefficients cs).eval x = a + x * rationalHorner x cs
    rw [eval_add, eval_C, eval_mul, eval_X, ih]

/-- The integer template numerators, divided by their common denominator
and scaled by the leading coefficient, give the exact rational root product. -/
theorem candidateTemplate_polynomial {degree width : Nat}
    (hd : 0 < degree) (hw : 0 < width) (leading : Nat) (second : Bool) :
    polynomialOfCoefficients (candidateTemplateLow degree width leading second ++ [(leading : ℚ)]) =
      C (leading : ℚ) * ((List.range degree).map (fun j =>
        X - C ((width : ℚ) * candidateCenter degree second j))).prod := by
  letI : Infinite ℚ := Infinite.of_injective (fun n : Nat => (n : ℚ)) Nat.cast_injective
  apply Polynomial.funext
  intro x
  have hw' : (width : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hx : (width : ℚ) * (x / (width : ℚ)) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hw']
  have hf (j : Nat) : x - (width : ℚ) * candidateCenter degree second j =
      (width : ℚ) * (x / (width : ℚ) - candidateCenter degree second j) := by
    rw [mul_sub, hx]
  have hprod (js : List Nat) :
      (js.map (fun j => x - (width : ℚ) * candidateCenter degree second j)).prod =
        (width : ℚ) ^ js.length * (js.map (fun j => x / (width : ℚ) -
          candidateCenter degree second j)).prod := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, hf j, ih]
      ac_rfl
  have h := candidateTemplate_rationalHorner hd width leading second (x / (width : ℚ))
  rw [hx] at h
  rw [polynomialOfCoefficients_eval_rat, h, eval_mul, eval_C, eval_list_prod]
  simp only [List.map_map, Function.comp_def, eval_sub, eval_X, eval_C, hprod, List.length_range, mul_assoc]

/-- Canonical coefficient formula for the actual preliminary field construction.
Both CRT representatives and the tie-breaking floor agree exactly with the
rational constructor. -/
theorem preliminaryCandidateCoefficients_eq_canonical
    {degree width primorial target leading mask j : Nat} {slots : List Bool}
    (hj : j < degree) (hw : 0 < width) (hp : 0 < primorial / 2) (ht : 0 < target)
    (hc₂ : (2 : Nat).Coprime (primorial / 2)) (hct : primorial.Coprime target)
    (hs₁ : primorial / 2 < 2 ^ slots.length) (hs₂ : target < 2 ^ slots.length)
    (second : Bool) (localCoeffs : List Int) :
    let low := (Nat.chineseRemainder hc₂ (mask.testBit j).toNat (if j = 0 then 1 else 0)).val
    let residue := (Nat.chineseRemainder hct low ((localCoeffs[j]?.getD 0 % Int.ofNat target).toNat)).val
    let f := C (leading : ℚ) * ((List.range degree).map (fun k =>
      X - C ((width : ℚ) * candidateCenter degree second k))).prod
    let step := primorial * target
    (preliminaryCandidateCoefficients degree width primorial target leading mask second slots localCoeffs)[j]?.getD 0 =
      (residue : Int) + (step : Int) * ⌊(f.coeff j - residue) / (step : ℚ) + 1 / 2⌋ := by
  have hprimorial : 0 < primorial := by omega
  have hd : 0 < degree := by omega
  have hden : 0 < (4 * degree) ^ degree := Nat.pow_pos (by omega)
  have hstep := Nat.mul_pos hprimorial ht
  have hj' : j < (candidateTemplateLow degree width leading second).length := by
    simpa [candidateTemplateLow] using hj
  have hf := congrArg (fun f : Polynomial ℚ => f.coeff j) (candidateTemplate_polynomial hd hw leading second)
  rw [polynomialOfCoefficients_coeff, List.getElem?_append_left hj'] at hf
  simp only [candidateTemplateLow,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some] at hf
  dsimp only
  simp only [preliminaryCandidateCoefficients, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  unfold preliminaryCandidateCoefficient
  dsimp only
  rw [combineCandidateResidues_eq_chineseRemainder (by decide) hp hc₂ _ _ slots hs₁,
    combineCandidateResidues_eq_chineseRemainder hprimorial ht hct _ _ slots hs₂,
    nearestResidue_eq_floor hstep hden, hf]

/-- The search over natural residues chooses exactly the same first shift
as the search using integer remainders. -/
theorem candidateMissingShift_eq_int_image (degree target : Nat) (ht : 0 < target) :
    candidateMissingShift degree target =
      (List.range target).find? (fun c =>
        !((List.range target).map (fun a =>
          (Int.ofNat (a ^ degree % target) - Int.ofNat a) % Int.ofNat target)).contains (Int.ofNat c)) := by
  let v (a : Nat) := (Int.ofNat (a ^ degree % target) - Int.ofNat a) % Int.ofNat target
  have hv (a : Nat) : Int.ofNat (v a).toNat = v a :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr ht.ne'))
  have hcontains (c : Nat) : (candidateShiftImage degree target).contains c =
      ((List.range target).map v).contains (Int.ofNat c) := by
    rw [Bool.eq_iff_iff]
    change (((List.range target).map (fun a => (v a).toNat)).contains c : Prop) ↔ _
    simp only [List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, (hv a).symm.trans (congrArg Int.ofNat he)⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, Int.ofNat.inj ((hv a).trans he)⟩
  unfold candidateMissingShift
  apply congrArg (fun pred : Nat → Bool => (List.range target).find? pred)
  funext c
  exact congrArg (fun b : Bool => !b) (hcontains c)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
