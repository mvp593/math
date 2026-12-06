/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightResidue
import Mathlib.Algebra.QuadraticAlgebra.Int

/-! Identify the prime-element valuations used in the elliptic model
with the height-one prime valuations in Mathlib's height formula. -/
namespace Quartic

open ZInQ NumberField IsDedekindDomain WithZero

private lemma sourceDisc_eight : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (2 : ℤ) 0) := by
  have h : Squarefree (2 : ℤ) := by simpa [← Int.squarefree_natAbs] using Nat.squarefree_two
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  norm_num [h]

noncomputable def sourceZsEquivOK : Zs ≃ₐ[ℤ] 𝓞 K0 :=
  QuadraticAlgebra.Int.algEquivIntegralClosure sourceDisc_eight

@[simp] lemma sourceZsEquivOK_coe (z : Zs) :
    (sourceZsEquivOK z : K0) = algebraMap Zs K0 z :=
  QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply sourceDisc_eight z

private lemma source_intValuation_eq (v : HeightOneSpectrum (𝓞 K0))
    (w : HeightOneSpectrum Zs)
    (hw : w.asIdeal.map sourceZsEquivOK.toRingEquiv = v.asIdeal) (z : Zs) :
    v.intValuation (sourceZsEquivOK z) = w.intValuation z := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : sourceZsEquivOK z ≠ 0 := by simpa using hz
  have hc (n : ℕ) : v.intValuation (sourceZsEquivOK z) ≤ exp (-(n : ℤ)) ↔
      w.intValuation z ≤ exp (-(n : ℤ)) := by
    rw [v.intValuation_le_pow_iff_mem, w.intValuation_le_pow_iff_mem, ← hw, ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff (f := sourceZsEquivOK.toRingEquiv)
  apply le_antisymm
  · rw [w.intValuation_if_neg hz]
    exact (hc _).mpr (w.intValuation_if_neg hz).le
  · rw [v.intValuation_if_neg hz']
    exact (hc _).mp (v.intValuation_if_neg hz').le

/-- The ratio of the two descriptions of a place is exactly one: no
ramification factor is introduced by changing the integral model. -/
theorem sourceExists_primeSpec_valuation_eq (v : HeightOneSpectrum (𝓞 K0)) :
    ∃ (π : Zs) (hπ : Prime π), ∀ x : K0, v.valuation K0 x = (primeSpec π hπ).valuation K0 x := by
  let I := v.asIdeal.comap sourceZsEquivOK.toRingHom
  have hmap : I.map sourceZsEquivOK.toRingEquiv = v.asIdeal :=
    Ideal.map_comap_of_surjective _ sourceZsEquivOK.surjective _
  have hI : I ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← hmap, h, Ideal.map_bot]
  let _ : I.IsPrime := Ideal.comap_isPrime _ _
  let π := Submodule.IsPrincipal.generator I
  have hπ : Prime π := Submodule.IsPrincipal.prime_generator_of_isPrime I hI
  let w := primeSpec π hπ
  have hw : w.asIdeal.map sourceZsEquivOK.toRingEquiv = v.asIdeal :=
    (congrArg (Ideal.map sourceZsEquivOK.toRingEquiv) (Ideal.span_singleton_generator I)).trans hmap
  have hv (z : Zs) : v.valuation K0 (algebraMap Zs K0 z) =
      w.valuation K0 (algebraMap Zs K0 z) := by
    calc
      _ = v.intValuation (sourceZsEquivOK z) := by
        rw [← sourceZsEquivOK_coe z]
        exact v.valuation_of_algebraMap _
      _ = w.intValuation z := source_intValuation_eq v w hw z
      _ = _ := (w.valuation_of_algebraMap (K := K0) z).symm
  refine ⟨π, hπ, fun x => ?_⟩
  change v.valuation K0 x = w.valuation K0 x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective Zs x
  simp only [map_div₀, hv]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
