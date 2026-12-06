/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPowers
import Quartic.SourceDetectorPole
import Quartic.SourceLocalPlaces
import Quartic.SourceReferenceGroup

namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open Detector SourceReferenceReflection

noncomputable section

/-- Conjugation changes the place, including the inert case. -/
theorem sourcePlace_conjugate {π : Zs} (hπ : Prime π) (a : SourceField) :
    sourcePlace π hπ (sourceConjugate a) = sourcePlace (star π) (prime_star hπ) a := by
  change vP π hπ (sourceFieldEquiv.symm (sourceFieldEquiv (star (sourceFieldEquiv.symm a)))) =
    vP (star π) (prime_star hπ) (sourceFieldEquiv.symm a)
  rw [sourceFieldEquiv.symm_apply_apply, vP_star]

private theorem sourcePlace_of_pair_int {π : Zs} (hπ : Prime π) (a b : ℤ) :
    0 ≤ sourcePlace π hπ (sourcePair (a : ℚ) (b : ℚ)) := by
  have he : sourceFieldEquiv (Zs.toK0 ⟨a, b⟩) = sourcePair (a : ℚ) (b : ℚ) := by
    change (a : ℚ) • (1 : SourceField) + (b : ℚ) • sourceRho = _
    simp [sourcePair, Algebra.smul_def]
  rw [← he]
  change 0 ≤ vP π hπ (sourceFieldEquiv.symm (sourceFieldEquiv (Zs.toK0 ⟨a, b⟩)))
  rw [sourceFieldEquiv.symm_apply_apply]
  exact vP_toK0_nonneg hπ _

/-- `D = 11 - 6√2` is a unit at each consumed prime: both conjugates
are integral and their product is 49. -/
theorem sourcePlace_D_eq_zero (p : ℕ) [Fact p.Prime] {π : Zs} (hπ : Prime π)
    (hπp : π ∣ (p : Zs)) (hp7 : p ≠ 7) : sourcePlace π hπ sourceD = 0 := by
  let v := sourcePlace π hπ
  have hD : sourceD = sourcePair 11 (-6) := by
    unfold sourceD sourcePair
    push_cast
    norm_num
    ring
  have hDc : sourceConjugate sourceD = sourcePair 11 6 := by
    rw [hD, sourceConjugate_pair, neg_neg]
  have hD0 : 0 ≤ v sourceD := by
    rw [hD]
    exact_mod_cast sourcePlace_of_pair_int hπ 11 (-6)
  have hDc0 : 0 ≤ v (sourceConjugate sourceD) := by
    rw [hDc]
    exact_mod_cast sourcePlace_of_pair_int hπ 11 6
  have hprod : sourceD * sourceConjugate sourceD = (49 : SourceField) := by
    rw [hDc, hD, SourcePair.mul]
    norm_num [sourcePair]
  have h49 : v 49 = 0 := by
    change vP π hπ (sourceFieldEquiv.symm 49) = 0
    rw [map_ofNat, vP_apply hπ (show (49 : K0) ≠ 0 by norm_num)]
    have hnd : ¬ p ∣ 49 := by
      intro he
      have hp := (Fact.out : p.Prime)
      rw [show (49 : ℕ) = 7 * 7 by decide] at he
      have h7 := (hp.dvd_mul.mp he).elim id id
      exact hp7 ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 |>.resolve_left hp.ne_one)
    exact_mod_cast vp_natCast_of_not_dvd hπ hπp hnd
  have hsum := v.map_mul sourceD (sourceConjugate sourceD)
  rw [hprod, h49] at hsum
  exact le_antisymm (by simpa using (le_add_of_nonneg_right hDc0 : v sourceD ≤ _).trans_eq hsum.symm) hD0

private theorem equation_as_square {x y : SourceField} (h : Equation sourceCurve x y) :
    y ^ 2 = x ^ 3 - sourceD * x := by
  rw [equation_iff] at h
  simpa [sourceCurve, sub_eq_add_neg] using h

private theorem finite_order_sq (v : AddValuation SourceField (WithTop ℤ)) (r : SourceField)
    {a : ℤ} (ha : v (r ^ 2) = (a : WithTop ℤ)) : Even a := by
  have hr : r ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0), v.map_zero] at ha
    exact WithTop.top_ne_coe ha
  obtain ⟨m, hm⟩ := val_eq_coe (v := v) hr
  rw [pow_two, v.map_mul, hm, ← WithTop.coe_add, WithTop.coe_inj] at ha
  exact ⟨m, ha.symm⟩

/-- Full local orders on the semantic comparison data, leaving only the
contact and pole bounds to the scalar arithmetic proof. -/
theorem sourceContactPrime_orders_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    let g := refTranslatedReciprocal (sourceRefT x) (sourceRefS x) (sourceRefF x)
    let B : Fin 5 → SourceField := Fin.cases (sourceConjugate g) (fun k => sourceConjugate (alternateReciprocal x k))
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      let v := sourcePlace π hπ
      ((2 : WithTop ℤ) ≤ v (sourceRefF x) ∧ (3 : WithTop ℤ) ≤ v (centeredLucas x) ∧
      (1 : WithTop ℤ) ≤ v (inputDifference x) ∧ (1 : WithTop ℤ) ≤ v (comparisonDifference x 0) ∧
      (3 : WithTop ℤ) ≤ v (comparisonDifference x 1) ∧ (3 : WithTop ℤ) ≤ v (comparisonDifference x 2) ∧
      (3 : WithTop ℤ) ≤ v (comparisonDifference x 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (primaryReciprocal x k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k))) ∧
      (((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v (inputDifference x) ∧
        ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v (comparisonDifference x 0)) := by
  dsimp only
  obtain ⟨hf, hg, hH, hJ, -, hw⟩ := sourceReferenceRows_translate c x h
  have hP := testPowers_of_oldRows h hw
  apply sourceContactPrime_physical_orders_of_scaledFactors h i p ν _ _ _ _ _ _ hp hν hν₀ hq
    (storedFactor_eq_testTerms h i hP) (Detector.physicalPole_positive_of_contact h i p ν hp hν₀ hν hq)
  intro π hπ hπp
  have hp7 : p ≠ 7 := by rcases hp with hh | hh <;> omega
  have hD := sourcePlace_D_eq_zero p hπ hπp hp7
  have hD' := sourcePlace_D_eq_zero p (prime_star hπ) (star_dvd_natCast hπp) hp7
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    apply sourceFactor_even_reciprocal _ hD (equation_as_square hH)
    simpa using ha
  · intro k a ha
    exact finite_order_sq _ _ ha
  · intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · intro a ha
      change sourcePlace π hπ (sourceConjugate _) = _ at ha
      rw [sourcePlace_conjugate hπ] at ha
      apply sourceFactor_even_reciprocal _ hD' (equation_as_square hJ)
      simpa using ha
    · intro a ha
      change sourcePlace π hπ (sourceConjugate (_ ^ 2)) = _ at ha
      rw [map_pow] at ha
      exact finite_order_sq _ _ ha

/-- At primes with detector order at least three, the first comparison
coordinate has valuation at least two at the same selected source place. -/
theorem sourceContactPrime_c0_order_ge_two_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hν3 : 3 ≤ ν) (hq : padicValRat p (Detector.q x i) = -ν) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      (2 : WithTop ℤ) ≤ sourcePlace π hπ (comparisonDifference x 0) := by
  obtain ⟨π, hπ, hπp, hdata⟩ := sourceContactPrime_orders_of_oldRows h i p ν hp hν hν₀ hq
  exact ⟨π, hπ, hπp,
    sourceTestProduct_c0_order_ge_two _ hdata.2.2 hν3⟩

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
