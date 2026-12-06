/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactExtraction

namespace Quartic.Detector

/-- Finite set presenting the manuscript's detector radical `M₂°(t)`.
Candidates are taken from the reduced numerators of the ten affine contacts. -/
noncomputable def detectorContactPrimeSet (t : ℚ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 5 × Bool)).biUnion fun k =>
    (t - tenContactRoot k.1 k.2).num.natAbs.primeFactors).filter fun p =>
      76176 < p ∧ p ≠ 2029147 ∧ ∃ (k : Fin 5) (a : Bool),
        0 < padicValRat p (t - tenContactRoot k a) ∧
        Odd (padicValRat p (t - tenContactRoot k a))

noncomputable def detectorContactRadical (t : ℚ) : ℕ :=
  ∏ p ∈ detectorContactPrimeSet t, p

/-- The finite enumeration enforces exactly the contact-prime criterion. -/
theorem mem_detectorContactPrimeSet {t : ℚ} {p : ℕ} :
    p ∈ detectorContactPrimeSet t ↔ p.Prime ∧ 76176 < p ∧ p ≠ 2029147 ∧
      ∃ (k : Fin 5) (a : Bool), 0 < padicValRat p (t - tenContactRoot k a) ∧
        Odd (padicValRat p (t - tenContactRoot k a)) := by
  classical
  simp only [detectorContactPrimeSet, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hk⟩, hcut, hnot, hcontact⟩
    exact ⟨Nat.prime_of_mem_primeFactors hk, hcut, hnot, hcontact⟩
  · rintro ⟨hp, hcut, hnot, ⟨k, a, hpos, hodd⟩⟩
    let r := t - tenContactRoot k a
    have hnum : r.num ≠ 0 := by
      intro hz
      have hr : r = 0 := Rat.num_eq_zero.mp hz
      change 0 < padicValRat p r at hpos
      simp [hr] at hpos
    have hd : p ∣ r.num.natAbs := by
      change 0 < padicValRat p r at hpos
      unfold padicValRat padicValInt at hpos
      exact dvd_of_one_le_multiplicity (by omega)
    exact ⟨⟨(k,a), Nat.mem_primeFactors.mpr ⟨hp, hd, by simpa using hnum⟩⟩,
      hcut, hnot, k, a, hpos, hodd⟩

theorem detectorContactRadical_pos (t : ℚ) : 0 < detectorContactRadical t := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_detectorContactPrimeSet.mp hp).1.pos

/-- Each of the three *detector* radicals divides the gap numerator, and
its cube divides the Lucas residual. No matching to the scalar radical is involved. -/
theorem oldRows_detectorContactRadical_divisibilities
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    (detectorContactRadical (contactArgument x i) : ℤ) ∣
        ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num ∧
      (detectorContactRadical (contactArgument x i) : ℤ)^3 ∣
        sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  classical
  have localDvd (p : ℕ) (hp : p ∈ detectorContactPrimeSet (contactArgument x i)) :
      (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - sourceBeta (x 0)).num ∧
      (p : ℤ)^3 ∣ sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
    obtain ⟨hp', hcut, hnot, k, a, hpos, hodd⟩ := mem_detectorContactPrimeSet.mp hp
    let : Fact p.Prime := ⟨hp'⟩
    exact oldRows_divisibilities_of_affine_detector_contact h i p hcut hnot k a hpos hodd
  have cop (p : ℕ) (hp : p ∈ detectorContactPrimeSet (contactArgument x i))
      (q : ℕ) (hq : q ∈ detectorContactPrimeSet (contactArgument x i)) (hne : p ≠ q) :
      IsCoprime (p : ℤ) (q : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using (Nat.coprime_primes (mem_detectorContactPrimeSet.mp hp).1
      (mem_detectorContactPrimeSet.mp hq).1).mpr hne
  unfold detectorContactRadical
  rw [Nat.cast_prod, ← Finset.prod_pow]
  exact ⟨Finset.prod_dvd_of_coprime cop (fun p hp => (localDvd p hp).1),
    Finset.prod_dvd_of_coprime (fun p hp q hq hne => (cop p hp q hq hne).pow)
      (fun p hp => (localDvd p hp).2)⟩

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
