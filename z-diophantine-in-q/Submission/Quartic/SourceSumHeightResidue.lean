/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightAtPlace
import ZInQKernel.Model.Heights.CommonDivisor
import Mathlib.Algebra.BigOperators.Associated

/-! Coverage of every prime-element completion of `ℚ(√2)` by the residue
    characteristic cases of the local sum-height estimate. -/
namespace Quartic

open ZInQ ZInQ.Mult WithZero

lemma sourceExists_rational_prime_above_norm {π : Zs} (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ (p : Zs) := by
  let t : ℤ := QuadraticAlgebra.norm π
  have ht : t ≠ 0 := Zs.norm_ne_zero hπ.ne_zero
  have htD : π ∣ (t : Zs) := by
    refine ⟨star π, ?_⟩
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    rfl
  let n := t.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr ht
  have hd : π ∣ (n : Zs) := by
    rcases Int.natAbs_eq t with ht' | ht'
    · rwa [ht', Int.cast_natCast] at htD
    · rwa [ht', Int.cast_neg, Int.cast_natCast, dvd_neg] at htD
  let s : Multiset Zs := (n.primeFactorsList.map (fun p : ℕ => (p : Zs)) : List Zs)
  have hs : s.prod = (n : Zs) := by
    change (n.primeFactorsList.map (fun p : ℕ => (p : Zs))).prod = (n : Zs)
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hn]
  obtain ⟨z, hz, hdiv⟩ := hπ.exists_mem_multiset_dvd (hs.symm ▸ hd)
  change z ∈ n.primeFactorsList.map (fun p : ℕ => (p : Zs)) at hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hdiv⟩

lemma sourceResidueChar_completion_two {π : Zs} (hπ : Prime π) (hπ2 : π ∣ (2 : Zs)) :
    ResidueChar ((primeSpec π hπ).adicCompletion K0) 2 2 where
  val_p := by
    rw [show ((2 : ℕ) : (primeSpec π hπ).adicCompletion K0) =
      algebraMap K0 _ (2 : K0) by rw [map_ofNat]; norm_num]
    erw [vComp_algebraMap hπ]
    rw [vP_apply hπ two_ne_zero, vp_eq_of_associated (prime_dvd_of_dvd_two hπ hπ2), vS_two]
    rfl
  val_coprime n hn := by
    have hn₀ : n ≠ 0 := fun h => hn (h ▸ dvd_zero 2)
    have hnOdd : Odd n := (Nat.even_or_odd n).resolve_left (fun h => hn (even_iff_two_dvd.mp h))
    rw [show ((n : ℕ) : (primeSpec π hπ).adicCompletion K0) =
      algebraMap K0 _ (n : K0) by simp]
    erw [vComp_algebraMap hπ]
    rw [vP_apply hπ (Nat.cast_ne_zero.mpr hn₀),
      vp_eq_of_associated (prime_dvd_of_dvd_two hπ hπ2),
      vS_odd_nat hnOdd]
    rfl

lemma sourceExists_residueChar_completion {π : Zs} (hπ : Prime π) :
    ∃ p e : ℕ, p.Prime ∧ (p = 2 ∨ e = 1) ∧
      ResidueChar ((primeSpec π hπ).adicCompletion K0) p e := by
  obtain ⟨p, hp, hdiv⟩ := sourceExists_rational_prime_above_norm hπ
  by_cases h : p = 2
  · subst p
    exact ⟨2, 2, hp, Or.inl rfl, sourceResidueChar_completion_two hπ hdiv⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    exact ⟨p, 1, hp, Or.inr rfl, residueChar_completion h hπ hdiv⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
