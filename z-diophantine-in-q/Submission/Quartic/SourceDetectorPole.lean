/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPoleData
import Quartic.SourceDetectorProduct
import Quartic.SourcePadic

namespace Quartic.Detector

open RawRows

private lemma normalize_preparation (b u C E s v P P₂ Q Q₂ : ℚ)
    (hu : u ≠ 0) (hC : C = b*u^2) (hP : P*P = u^2*P₂)
    (hf : 289 + 34*E - 3*E*E - 17*C*P₂ = 0)
    (hv : 17*E*u^2 - E*C - 17*s*v = 0)
    (hQ : Q*Q = Q₂) (hs : s*s + 34*s*v - 17*C*Q₂ - 867*v*v = 0) :
    ∃ e p₀ q s', sourceZeroPreparationEquations b e p₀ q s' := by
  let w := b / u
  have hw : w*u = b := div_mul_cancel₀ b hu
  refine ⟨E/17, b*P, b*w*s*Q, w*s, ?_⟩
  dsimp only [sourceZeroPreparationEquations]
  have hf' : C*P₂ = 17*(1-E/17)*(1+3*(E/17)) := by linear_combination -hf/17
  have hBh : (17*b)*(E/17*(17*b-b^2)) = w^2*(17*s*v) := by
    calc
      _ = E*b^2*(17-b) := by ring
      _ = E*(w*u)^2*(17-b) := by rw [hw]
      _ = w^2*(17*E*u^2-E*C) := by rw [hC]; ring
      _ = _ := by linear_combination w^2*hv
  constructor
  · calc
      (b*P)^2 = b*(C*P₂) := by rw [hC, mul_pow, pow_two P, hP]; ring
      _ = _ := by rw [hf']; ring
  · rw [show 3 * (17*b) * (E/17*(17*b-b^2)) = 3 * ((17*b)*(E/17*(17*b-b^2))) by ring, hBh]
    calc
      _ = w^4*s^2*(17*C*Q^2) := by rw [hC, ← hw]; ring
      _ = (w*s)^2 * w^2 * ((s-17*v)*(s+51*v)) := by
        rw [pow_two Q, hQ]
        linear_combination -(w^4*s^2)*hs
      _ = _ := by ring

/-- Read the zero-preparation equations at the *physical* detector pole.
This is the extraction direction, not the open realization converse. -/
theorem physicalPole_preparation_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x i) e p₀ q s := by
  have hs₀ : x 142 ^ 2 = x 143 := (inverseWeights_of_oldRows h 0).2
  have hs₁ : x 155 ^ 2 = x 156 := (inverseWeights_of_oldRows h 1).2
  have hn₀ : x 143 ≠ 0 := traceScale_ne_zero h 0
  have hn₁ : x 156 ≠ 0 := traceScale_ne_zero h 1
  have hu₀ : x 142 ≠ 0 := fun hz => hn₀ (by simpa [hz] using hs₀.symm)
  have hu₁ : x 155 ≠ 0 := traceScale_ne_zero h 2
  fin_cases i
  · have hB : physicalPole x 0 = x 147 / x 143 := by
      change x 143*x 147 / x 143^2 = _
      field_simp
    change ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s
    rw [hB]
    apply normalize_preparation _ (x 142) (x 147) (x 34) (x 35) (x 149) (x 36) (x 148)
      (x 37) (x 150) hu₀
    · rw [hs₀, div_mul_cancel₀ _ hn₀]
    · rw [hs₀]; linear_combination row83 h
    · exact row84 h
    · rw [hs₀]; exact row85 h
    · linear_combination row86 h
    · exact row87 h
  · have hB : physicalPole x 1 = x 160 / x 156 := by
      change x 156*x 160 / x 156^2 = _
      field_simp
    change ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s
    rw [hB]
    apply normalize_preparation _ (x 155) (x 160) (x 38) (x 39) (x 162) (x 40) (x 161)
      (x 41) (x 163) hu₁
    · rw [hs₁, div_mul_cancel₀ _ hn₁]
    · rw [hs₁]; linear_combination row96 h
    · exact row97 h
    · rw [hs₁]; exact row98 h
    · linear_combination row99 h
    · exact row100 h
  · have hB : physicalPole x 2 = x 230 := by
      change x 156*x 230 / x 155^2 = _
      rw [hs₁, mul_div_cancel_left₀ _ hn₁]
    change ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s
    rw [hB]
    apply normalize_preparation _ 1 (x 230) (x 217) (x 218) (x 232) (x 219) (x 231)
      (x 220) (x 233) one_ne_zero
    · simp
    · linear_combination row199 h
    · exact row200 h
    · linear_combination row201 h
    · linear_combination row202 h
    · exact row203 h

/-- The checked obstruction forces positive valuation for any physical
pole whose detector weight has negative odd valuation and nonzero trace data. -/
theorem physicalPole_positive_of_contact {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hp : 76176 < p ∨ p = 149) (hν₀ : 0 < ν) (hν : Odd ν)
    (hq : padicValRat p (q x i) = -ν)
    (hW : algebraMap ℚ SourceField (physicalW₀ x i) + physicalW₁ x i • sourceRho ≠ 0) :
    0 < padicValRat p (physicalPole x i) := by
  obtain ⟨_, ht, hb⟩ := physicalTrace_of_oldRows h i
  have hval := sourceTraceSystem_padic_b_valuation_at_contact_prime p ν _ _ _ _ _ hp hW ht hb hν₀ hq
  have hodd : Odd (padicValRat p (physicalPole x i)) := by
    obtain ⟨k, hk⟩ := hν
    refine ⟨k - padicValRat p (Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField (physicalW₀ x i) + physicalW₁ x i • sourceRho)⁻¹), ?_⟩
    rw [hval, hk]
    ring
  have hb₀ : physicalPole x i ≠ 0 := by
    intro hz
    simp [hz] at hodd
  obtain ⟨e, p₀, q, s, hprep⟩ := physicalPole_preparation_of_oldRows h i
  have hn : ¬ (padicValRat p (physicalPole x i) < 0 ∧ Odd (padicValRat p (physicalPole x i))) :=
    sourcePoleObstructionPremise_proved p _ e p₀ q s (by omega) (by omega) (by omega) hb₀ hprep
  have hnonneg := le_of_not_gt (fun hneg => hn ⟨hneg, hodd⟩)
  obtain ⟨z, hz⟩ := hodd
  omega

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
