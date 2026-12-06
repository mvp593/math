/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCurveTransport
import Quartic.SourceDetectorProduct
import Quartic.SourceLocalFactor
import Quartic.SourcePadic
import ZInQKernel.Multiplication.Local.Valuations
import Mathlib.RingTheory.QuadraticAlgebra

/-! Transport the two normalized valuations from the checked quadratic model. -/
namespace Quartic

open ZInQ ZInQ.Mult

noncomputable section

/-- Additive valuation at a prime of the source field, with value `⊤` at zero. -/
def sourcePlace (π : Zs) (hπ : Prime π) : AddValuation SourceField (WithTop ℤ) :=
  AddValuation.of (fun x => vP π hπ (sourceFieldEquiv.symm x))
    (by rw [map_zero, (vP π hπ).map_zero])
    (by rw [map_one, (vP π hπ).map_one])
    (fun x y => by rw [map_add]; exact (vP π hπ).map_add _ _)
    (fun x y => by rw [map_mul, (vP π hπ).map_mul])

theorem sourcePlace_apply {π : Zs} (hπ : Prime π) {x : SourceField} (hx : x ≠ 0) :
    sourcePlace π hπ x = (vp π (sourceFieldEquiv.symm x) : WithTop ℤ) := by
  exact vP_apply hπ (fun h => hx (sourceFieldEquiv.symm.injective (h.trans (map_zero _).symm)))

theorem sourcePlace_ratCast (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) {q : ℚ} (hq : q ≠ 0) :
    sourcePlace π hπ (algebraMap ℚ SourceField q) = (padicValRat p q : WithTop ℤ) := by
  have hx : algebraMap ℚ SourceField q ≠ 0 := by
    intro he
    apply hq
    exact (algebraMap ℚ SourceField).injective (he.trans (map_zero _).symm)
  rw [sourcePlace_apply hπ hx, AlgEquiv.commutes]
  have hcast : (algebraMap ℚ K0) q = (q : K0) := map_ratCast (algebraMap ℚ K0) q
  rw [hcast, vp_ratCast hp2 hπ hπp]

theorem sourceTrace_transport (x : SourceField) :
    Algebra.trace ℚ SourceField x = QuadraticAlgebra.trace (sourceFieldEquiv.symm x) := by
  rw [← Algebra.trace_eq_of_algEquiv sourceFieldEquiv.symm, Algebra.trace_quadraticAlgebra_apply]

/-- Take the place at which the trace product has larger valuation. If the
inverse trace is nonzero, its rational valuation is at least the negative
of this larger valuation. In the inert case the two places coincide. -/
theorem exists_sourcePlace_trace_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {W : SourceField} (hW : W ≠ 0) (ht : Algebra.trace ℚ SourceField W⁻¹ ≠ 0) :
    ∃ (π : Zs) (hπ : Prime π) (ℓ : ℤ), π ∣ (p : Zs) ∧
      sourcePlace π hπ W = (ℓ : WithTop ℤ) ∧
      -ℓ ≤ padicValRat p (Algebra.trace ℚ SourceField W⁻¹) := by
  obtain ⟨π, hπ, hπp⟩ := exists_prime_dvd_natCast (p := p)
  let w := sourceFieldEquiv.symm W
  let ℓ := max (vp π w) (vp (star π) w)
  have htrv : -ℓ ≤ padicValRat p (Algebra.trace ℚ SourceField W⁻¹) := by
    rw [sourceTrace_transport, map_inv₀] at ht ⊢
    apply (vp_trace_ge hp2 hπ hπp (y := w⁻¹) (m := -ℓ) ?_ ?_).resolve_left ht
    · rw [vp_inv hπ]; exact neg_le_neg (le_max_left _ _)
    · rw [vp_inv (prime_star hπ)]; exact neg_le_neg (le_max_right _ _)
  rcases le_total (vp (star π) w) (vp π w) with h | h
  · exact ⟨π, hπ, ℓ, hπp, (sourcePlace_apply hπ hW).trans (congrArg _ (max_eq_left h).symm), htrv⟩
  · exact ⟨star π, prime_star hπ, ℓ, star_dvd_natCast hπp,
      (sourcePlace_apply (prime_star hπ) hW).trans (congrArg _ (max_eq_right h).symm), htrv⟩

/-- The actual cleared trace equations imply the order tests at one place
above the contact prime. The trace product identification and the abscissa
parities are inputs to this lemma. -/
theorem sourceContactPrime_test_orders (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (w₀ w₁ τ q b : ℚ) (DH I G : SourceField) (C A : Fin 4 → SourceField)
    (B : Fin 5 → SourceField)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p q = -ν)
    (hprod : sourceTestProduct (algebraMap ℚ SourceField q) DH I G C A B =
      algebraMap ℚ SourceField w₀ + w₁ • sourceRho)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2)
    (hb : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0 → 0 < padicValRat p b)
    (hparity : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      let v := sourcePlace π hπ
      (∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      let v := sourcePlace π hπ
      ((2 : WithTop ℤ) ≤ v DH ∧ (3 : WithTop ℤ) ≤ v G ∧
      (1 : WithTop ℤ) ≤ v I ∧ (1 : WithTop ℤ) ≤ v (C 0) ∧
      (3 : WithTop ℤ) ≤ v (C 1) ∧ (3 : WithTop ℤ) ≤ v (C 2) ∧
      (3 : WithTop ℤ) ≤ v (C 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (A k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k))) ∧
      (((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I ∧
        ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v (C 0)) := by
  have hp2 : p ≠ 2 := by omega
  have hq₀ : q ≠ 0 := by rintro rfl; simp at hq; omega
  have hqv {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) :=
    (sourcePlace_ratCast p hp2 hπ hπp hq₀).trans (congrArg ((↑) : ℤ → WithTop ℤ) hq)
  obtain ⟨π₀, hπ₀, hπ₀p⟩ := exists_prime_dvd_natCast (p := p)
  obtain ⟨hd₀, ha₀, hb₀⟩ := hparity π₀ hπ₀ hπ₀p
  have hW := (sourceTestProduct_le_terms (sourcePlace π₀ hπ₀) (I := I) (G := G) (C := C)
    (hqv hπ₀ hπ₀p) hν hd₀ ha₀ hb₀).1
  rw [hprod] at hW
  have hcoords := (sourceField_chart_ne_zero_iff _ _).mp hW
  have hτ := (sourceTraceEquation_nonzero w₀ w₁ τ hcoords htrace).2
  have ht : Algebra.trace ℚ SourceField (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹ ≠ 0 := by
    intro ht
    have ht' := sourceTraceEquation_tau_eq_inverseTrace w₀ w₁ τ hcoords htrace
    rw [ht, inv_zero] at ht'
    exact hτ ht'
  obtain ⟨π, hπ, ℓ, hπp, hv, htℓ⟩ := exists_sourcePlace_trace_bound p hp2 hW ht
  have hℓ := sourceTraceSystem_contact_ell_lower_bound p ν ℓ w₀ w₁ τ q b
    hp hW htrace hsecond hν₀ hq htℓ (hb hW)
  obtain ⟨hd, ha, hB⟩ := hparity π hπ hπp
  refine ⟨π, hπ, hπp, ?_⟩
  have horders := sourceTestProduct_extract_orders_with_input_bound (sourcePlace π hπ)
    (hqv hπ hπp) hν hν₀ hd ha hB (hprod ▸ hv) hℓ
  have hc0 := sourceTestProduct_c0_order_bound (sourcePlace π hπ) (hqv hπ hπp)
    hν hd ha hB (hprod ▸ hv) hℓ
  exact ⟨horders.1, ⟨horders.2, hc0⟩⟩

/-- Source-row form of the normalized trace-to-orders step. Only the
identification of the four-factor product and the reciprocal parities
remain on the local-test side of this implication. -/
theorem sourceContactPrime_test_orders_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (DH I G : SourceField) (C A : Fin 4 → SourceField) (B : Fin 5 → SourceField)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hprod : sourceTestProduct (algebraMap ℚ SourceField (Detector.q x i)) DH I G C A B =
      algebraMap ℚ SourceField (Detector.w₀ x i) + Detector.w₁ x i • sourceRho)
    (hb : 0 < padicValRat p (Detector.b x i))
    (hparity : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      let v := sourcePlace π hπ
      (∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      let v := sourcePlace π hπ
      (2 : WithTop ℤ) ≤ v DH ∧ (3 : WithTop ℤ) ≤ v G ∧
      (1 : WithTop ℤ) ≤ v I ∧ (1 : WithTop ℤ) ≤ v (C 0) ∧
      (3 : WithTop ℤ) ≤ v (C 1) ∧ (3 : WithTop ℤ) ≤ v (C 2) ∧
      (3 : WithTop ℤ) ≤ v (C 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (A k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k)) := by
  have ht := Detector.trace_of_oldRows h i
  obtain ⟨π, hπ, hπp, hdata⟩ := sourceContactPrime_test_orders p ν _ _ _ _ _ DH I G C A B
    hp hν hν₀ hq hprod ht.trace ht.poleInput (fun _ => hb) hparity
  exact ⟨π, hπ, hπp, hdata.1⟩

/-- Order extraction on the physical detector data. The product rows have
already been checked; only the matching of each scaled test factor, pole
positivity, and the abscissa parities are supplied by the caller. -/
theorem sourceContactPrime_physical_orders_of_scaledFactors {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (DH I G : SourceField) (C A : Fin 4 → SourceField) (B : Fin 5 → SourceField)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν)
    (hT : ∀ k, Detector.storedFactor x i k =
      algebraMap ℚ SourceField (Detector.factorScale x i) *
        (∑ j, sourceTestTerms (algebraMap ℚ SourceField (Detector.q x i)) DH I G C A B k j))
    (hb : algebraMap ℚ SourceField (Detector.physicalW₀ x i) +
      Detector.physicalW₁ x i • sourceRho ≠ 0 → 0 < padicValRat p (Detector.physicalPole x i))
    (hparity : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      let v := sourcePlace π hπ
      (∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a) ∧
      (∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      let v := sourcePlace π hπ
      ((2 : WithTop ℤ) ≤ v DH ∧ (3 : WithTop ℤ) ≤ v G ∧
      (1 : WithTop ℤ) ≤ v I ∧ (1 : WithTop ℤ) ≤ v (C 0) ∧
      (3 : WithTop ℤ) ≤ v (C 1) ∧ (3 : WithTop ℤ) ≤ v (C 2) ∧
      (3 : WithTop ℤ) ≤ v (C 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (A k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k))) ∧
      (((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I ∧
        ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v (C 0)) := by
  have ht := Detector.physicalTrace_of_oldRows h i
  have hprod := Detector.physicalProduct_of_scaledFactors h i _ hT
  have hprod' : sourceTestProduct (algebraMap ℚ SourceField (Detector.q x i)) DH I G C A B =
      algebraMap ℚ SourceField (Detector.physicalW₀ x i) + Detector.physicalW₁ x i • sourceRho := by
    rw [Algebra.smul_def]
    exact hprod
  obtain ⟨π, hπ, hπp, hdata⟩ := sourceContactPrime_test_orders p ν _ _ _ _ _ DH I G C A B
    hp hν hν₀ hq hprod' ht.trace ht.poleInput hb hparity
  exact ⟨π, hπ, hπp, hdata⟩

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
