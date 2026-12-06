/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ConstructionBridge
import MarkingBridge

namespace IntegerFactoring

open Cogentic

private def upstreamCorrectedField (n target : Nat) (side : Bool) : List Int :=
  let b := n.log2 + 1
  let d := Fixed.d b
  let A := Fixed.A b
  let m := Fixed.rootBase n
  let c := Construction.leadingCoefficient n
  let P := primorial d
  Construction.corrected n m (P * target) c (Construction.preliminary d A m P target c side)

private def upstreamSieve (n target : Nat) : Nat :=
  let m := Fixed.rootBase n
  (Construction.eval (m : Int) (upstreamCorrectedField n target false) / Int.ofNat n).natAbs *
    (Construction.eval (m : Int) (upstreamCorrectedField n target true) / Int.ofNat n).natAbs

private theorem upstreamSieve_eq (n target : Nat) (p : Perturbation) :
    let P := Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2
    candidateSieveModulus n (P.first, P.second) = upstreamSieve n target := by
  simp only [candidateSieveModulus, Construction.construct, upstreamSieve, upstreamCorrectedField,
    upstreamEval_eq, polynomialOfCoefficients_eval, upstreamRootBase_eq, upstreamPerturb_eq,
    ← Int.ofNat_eq_natCast, perturbCandidatePolynomial_root]

private theorem upstreamWidth_eq (bits : Nat) : Fixed.A bits = factoringWidth bits := by
  simp only [Fixed.A, Fixed.h, Fixed.z, upstreamDegree_eq, factoringWidth, factoringHeight, factoringLog]

private theorem upstreamBound_eq (bits : Nat) : Fixed.B bits = factoringTargetBound bits := by
  simp only [Fixed.B, Fixed.beta, Fixed.h, Fixed.z, upstreamDegree_eq, factoringTargetBound,
    factoringTargetBits, factoringHeight, factoringLog]

private theorem upstreamInverseGrid_eq (bits : Nat) :
    Fixed.invWidth bits = candidateInverseGridWidth bits := by
  simp only [Fixed.invWidth, Fixed.h, Fixed.z, upstreamDegree_eq, candidateInverseGridWidth,
    factoringHeight, factoringLog]

private theorem upstreamOnGrid_iff {d A W a : Nat} (hd : 0 < d) (hw : 0 < A) (hi : 0 < W) :
    Construction.onGrid d A W a = true ↔ inCandidateGrid d A W a = true := by
  have ht (side : Bool) (r : ℚ) :
      r ∈ Construction.targets d side ↔ ∃ i < d, candidateCenter d side i = r := by
    simp only [Construction.targets, candidateCenter, List.mem_map, List.mem_range,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [inCandidateGrid_iff hd hw hi]
  simp only [Construction.onGrid, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_append, ht, one_div (W : ℚ), div_eq_mul_inv (2 : ℚ) (W : ℚ)]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, h⟩
    · exact ⟨i, hi, false, h⟩
    · exact ⟨i, hi, true, h⟩
  · rintro ⟨i, hi, side, h⟩
    cases side with
    | false => exact ⟨_, Or.inl ⟨i, hi, rfl⟩, h⟩
    | true => exact ⟨_, Or.inr ⟨i, hi, rfl⟩, h⟩

private theorem rangeTwo_iff {p B : Nat} : p ∈ List.range' 2 (B - 1) ↔ 2 ≤ p ∧ p ≤ B := by
  rw [List.mem_range'_1]
  omega

private theorem rangeOne_iff {a A : Nat} : a ∈ List.range' 1 A ↔ 1 ≤ a ∧ a ≤ A := by
  rw [List.mem_range'_1]
  omega

theorem upstreamFactorBase_mem_iff (n target : Nat) (p : Perturbation) (q : Nat) :
    let P := Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2
    q ∈ (TryPair.fixedInput n target P).base ↔
      q ∈ candidateFactorBase n (candidateSieveModulus n (P.first, P.second)) := by
  dsimp only
  rw [upstreamSieve_eq, Marking.mem_base, mem_candidateFactorBase]
  simp only [TryPair.fixedInput, Construction.construct, List.mem_filter, decide_eq_true_eq,
    upstreamSieve, upstreamCorrectedField, upstreamBound_eq, upstreamLeadingCoefficient_eq,
    rangeTwo_iff, show n.log2 + 1 = factoringLog n from rfl]
  constructor
  · rintro ⟨⟨⟨_, hq⟩, hp, hs, hk⟩, _, _, hc⟩
    exact ⟨⟨hq, hp⟩, hs, hk, hc⟩
  · rintro ⟨⟨hq, hp⟩, hs, hk, hc⟩
    exact ⟨⟨⟨hp.two_le, hq⟩, hp, hs, hk⟩, hp, hq, hc⟩

theorem upstreamEligibleMarks_mem_iff (n target : Nat) (p : Perturbation) (a : Nat) :
    let P := Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2
    a ∈ (TryPair.fixedInput n target P).eligibleMarks ↔
      a ∈ candidateMarkPoints n (candidateSieveModulus n (P.first, P.second)) := by
  dsimp only
  rw [upstreamSieve_eq, mem_candidateMarkPoints]
  have hd := factoringDegree_pos (bits := factoringLog n) (by simp [factoringLog])
  have hw : 0 < factoringWidth (factoringLog n) := Nat.two_pow_pos _
  have hi : 0 < candidateInverseGridWidth (factoringLog n) := Nat.two_pow_pos _
  simp only [Marking.Input.eligibleMarks, Finset.mem_sort, Finset.mem_filter, List.mem_toFinset,
    TryPair.fixedInput, Construction.construct, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    rangeOne_iff, upstreamSieve, upstreamCorrectedField, upstreamWidth_eq, upstreamDegree_eq,
    upstreamRootBase_eq, upstreamInverseGrid_eq, show n.log2 + 1 = factoringLog n from rfl,
    upstreamOnGrid_iff hd hw hi]
  tauto

set_option maxHeartbeats 2000000 in
theorem upstreamCandidatePositions_eq {n target : Nat} {p : Perturbation} {fields : List Int × List Int}
    {rel : Marking.Relations} (hn : 0 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields))
    (hstage : Marking.stageOne (TryPair.fixedInput n target
      (Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2)) = some rel) :
    let sieve := candidateSieveModulus n fields
    (candidateRelationColumns n sieve fields (candidateFactorBase n sieve)).map Prod.fst =
      rel.marks.map Int.ofNat := by
  rw [factoringCandidateFields_eq_upstream hn hlarge htarget hout]
  exact upstreamRetainedPositions_eq (candidateFactorBase_nodup ..)
    (fun q hq => (mem_candidateFactorBase.mp hq).1.2)
    (upstreamFactorBase_mem_iff n target p) (upstreamEligibleMarks_mem_iff n target p) rfl hstage

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
