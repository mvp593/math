/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import UpstreamUnitMinor
import IntegerFactoring.CandidateSplit
import Cogentic.RankCoverage

namespace IntegerFactoring

open Cogentic

/-- A candidate surviving the local presieve also survives the presieve
in the hypotheses of the upstream rank theorem. -/
theorem upstreamPresieve_eq_none {n : Nat} (h : factoringPresieve n = none) :
    Cogentic.presieve n (n.log2 + 1) (Fixed.beta (n.log2 + 1)) (Fixed.A (n.log2 + 1))
      (Fixed.rootBase n) = none := by
  let bits := factoringLog n
  have hcap : Cogentic.indexCap bits (Fixed.beta bits) = (factoringIndexCap bits).length := by
    rw [factoringIndexCap_length]
    simp only [Cogentic.indexCap, upstreamTargetBits_eq, factoringTargetBound]
  have hwidth : Fixed.A bits = factoringWidth bits := by
    simp only [Fixed.A, Fixed.h, Fixed.z, upstreamDegree_eq, factoringWidth, factoringHeight, factoringLog]
  obtain ⟨hsmall, hdistance⟩ := boundedPresieve_eq_none_iff.mp h
  have hguard (z : Nat) (hmiss : properGcd n z = none) :
      ¬ (1 < n.gcd z ∧ n.gcd z < n) := by
    intro hz
    have hz' : 2 ≤ n.gcd z ∧ n.gcd z < n := hz
    simp [properGcd, hz'] at hmiss
  unfold Cogentic.presieve
  apply (Option.orElse_eq_none ..).mpr
  constructor
  · rw [List.findSome?_eq_none_iff]
    intro (a : Nat) ha
    change a ∈ List.range' 2 (Cogentic.indexCap bits (Fixed.beta bits) - 1) at ha
    rw [hcap, List.mem_range'_1] at ha
    have hz := hguard a (hsmall a (by omega) (show a ≤ (factoringIndexCap bits).length by omega))
    change (if ha : 1 < n.gcd a ∧ n.gcd a < n then
      some (⟨n.gcd a, ha.1, ha.2, Nat.gcd_dvd_left n a⟩ : {d // TwoThirdsSearch.ProperDivisor n d}) else none) = none
    rw [dif_neg hz]
  · rw [List.findSome?_eq_none_iff]
    intro (x : Int) hx
    change x ∈ (List.range' 1 (Fixed.A bits)).flatMap (fun a : Nat => [(a : Int)]) at hx
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hx
    have he' : x = (a : Int) := List.mem_singleton.mp he
    subst x
    rw [hwidth, List.mem_range'_1] at ha
    let z := ((a : Int) - (Fixed.rootBase n : Int)).natAbs
    have hzval : baseDistance a (factoringRootBase n) = z := by
      dsimp only [z]
      rw [baseDistance_eq_natAbs, upstreamRootBase_eq]
    have hz := hguard z (by rw [← hzval]; exact hdistance a (by omega) (show a ≤ factoringWidth bits by omega))
    change (if ha : 1 < n.gcd z ∧ n.gcd z < n then
      some (⟨n.gcd z, ha.1, ha.2, Nat.gcd_dvd_left n z⟩ : {d // TwoThirdsSearch.ProperDivisor n d}) else none) = none
    rw [dif_neg hz]

/-- A witnessed rank point in the upstream box is one of the points
searched by the local evaluator, including its proper-GCD branch. -/
theorem factoringVerifiedCandidate_of_boxRank {n target : Nat}
    (hn : 1 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n)) (hrank : Concrete.BoxHasRank n target) :
    ∃ p ∈ factoringCoefficientBox (factoringLog n),
      verifyCandidate n target (evaluateFactoringCandidate n (recoverFactoringOrder n) target p) ≠ none := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rel, hstage, x, hx, hcore⟩ := hrank
  let p : Perturbation := ((a, b), (c, d))
  have hbox : p ∈ factoringCoefficientBox (factoringLog n) :=
    upstreamBox_mem_iff.mpr ⟨ha, hb, hc, hd⟩
  refine ⟨p, hbox, ?_⟩
  cases hg : properGcd n (factoringCRTModulus n target) with
  | some f =>
    have hout : factoringCandidateFieldsOrDivisor n target p = some (.inl f) := by
      simp [factoringCandidateFieldsOrDivisor, hg]
    obtain ⟨hlo, hhi, hdvd⟩ := factoringCandidateFieldsOrDivisor_sound hout
    simp [evaluateFactoringCandidate, hout, verifyCandidate, candidatePasses,
      hlo, hhi, Nat.mod_eq_zero_of_dvd hdvd]
  | none =>
    obtain ⟨fields, hfields⟩ := factoringCandidateFields_exists p htarget
    have hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields) := by
      simp [factoringCandidateFieldsOrDivisor, hg, hfields]
    obtain ⟨e, he, hverify⟩ := recoverFactoringOrder_of_upstreamCore hn hlarge htarget hbox hout
      x hx hstage hcore
    simp [evaluateFactoringCandidate, hout, he, verifyCandidate, candidatePasses, hverify]

theorem denseFactoringHits_of_upstreamBoxRank {n : Nat}
    (hn : 1 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (hcount : let β := factoringTargetBits (factoringLog n)
      2 ^ β ≤ 3 * β * (Nat.primesLE (2 ^ β) \ Nat.primesLE (2 ^ (β - 1))).card)
    (hranks : ∀ a ∈ Cogentic.dyadicTargets (Fixed.beta (factoringLog n)), Concrete.BoxHasRank n a) :
    DenseFactoringHits n (recoverFactoringOrder n) :=
  denseFactoringHits_of_window_count hcount fun a ha =>
    factoringVerifiedCandidate_of_boxRank hn hlarge ha
      (hranks a ((upstreamTarget_mem_iff (factoringLog n) a).mpr ha))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
