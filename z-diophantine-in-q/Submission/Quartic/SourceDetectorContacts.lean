/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceAggregateSoundness
import Quartic.SourceDetectorContactData
import Quartic.SourceDetectorTraceRows

namespace Quartic.Detector

open RawRows

/-- The three contact arguments as stored by the old rows. -/
def contactArgument (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 33, x 151, x 216] i

private def contactR (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 139, x 152, x 221] i
private def contactR₂ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 140, x 153, x 222] i
private def contactV (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 184, x 185, x 234] i

private lemma S₀_explicit (x : Fin 258 → ℚ) :
    sourceAggregateS₀ x = x 46 + x 48 + 2*x 50 + x 52 := by
  simp only [sourceAggregateS₀, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 1*x 46 + (1*x 48 + (2*x 50 + (1*x 52 + 0))) = _
  ring

private lemma S₁_explicit (x : Fin 258 → ℚ) :
    sourceAggregateS₁ x = 2*(x 47 + x 49 + x 51 + x 53) := by
  simp only [sourceAggregateS₁, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 2*x 47 + (2*x 49 + (2*x 51 + (2*x 53 + 0))) = _
  ring

theorem contactArgument_scale {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    contactArgument x 1 = contactArgument x 0 * sourceAggregateS₀ x ^ 2 ∧
    contactArgument x 2 = contactArgument x 0 * (sourceAggregateS₀ x + sourceAggregateS₁ x) ^ 2 := by
  rw [S₀_explicit, S₁_explicit]
  have hs : (x 46 + x 48 + 2*x 50 + x 52)^2 = x 214 := by linear_combination row189 h
  have ht : (x 46 + x 48 + 2*x 50 + x 52 + 2*(x 47 + x 49 + x 51 + x 53))^2 = x 215 := by
    linear_combination row190 h
  constructor
  · change x 151 = x 33 * _
    rw [hs]
    linear_combination -row88 h
  · change x 216 = x 33 * _
    rw [ht]
    linear_combination -row191 h

/-- The five normalized contacts of v21, in the square of `t - 1`. -/
def contactPolynomial (r : ℚ) : ℚ :=
  (r-1) * (r-(1+1/2)^2) * (r-4) * (r-(1-1/2399)^2) * (r-(1+32/407)^2)

private lemma contactPolynomial_scaled (r : ℚ) :
    3813373161796 * contactPolynomial r = 3813373161796*r^5 - 35893742479489*r^4 +
      122376041313918*r^3 - 192222345736537*r^2 + 141822723674536*r - 39896049934224 := by
  unfold contactPolynomial
  ring

private lemma clear_contact_circuit (r r₂ v s q : ℚ)
    (hr : r₂ = r^2) (hi : q*s = 1)
    (hv : 122376041313918*r + 3813373161796*r*r₂ + 122376041313918*r*s -
      35893742479489*r₂ - 35893742479489*r₂*s - 3813373161796*v = 0)
    (hn : 39896049934224 - 141822723674536*r - 141822723674536*r*s +
      192222345736537*r₂ + 192222345736537*r₂*s - 3813373161796*r₂*v +
      39896049934224*s = 0) :
    (1+q) * contactPolynomial r = r^5 := by
  rw [hr] at hv hn
  have hs : 3813373161796*r^5 - (1+s)*(3813373161796*r^5 -
      3813373161796*contactPolynomial r) = 0 := by
    rw [contactPolynomial_scaled]
    linear_combination r^2 * hv - hn
  linear_combination (q * hs + (3813373161796*r^5 - 3813373161796*contactPolynomial r)*hi) /
    3813373161796

/-- Exact clearing identity, with no exclusion of the `t = 1` branch. -/
theorem contactCircuit_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    let r := (contactArgument x i - 1)^2
    contactPolynomial r ≠ 0 ∧ (1+q x i) * contactPolynomial r = r^5 := by
  have hr : contactR x i = (contactArgument x i - 1)^2 := by
    fin_cases i
    · change x 139 = (x 33 - 1)^2
      linear_combination -row76 h
    · change x 152 = (x 151 - 1)^2
      linear_combination -row89 h
    · change x 221 = (x 216 - 1)^2
      linear_combination -row192 h
  have hr₂ : contactR₂ x i = contactR x i ^ 2 := by
    fin_cases i
    · change x 140 = x 139 ^ 2
      linear_combination -row77 h
    · change x 153 = x 152 ^ 2
      linear_combination -row90 h
    · change x 222 = x 221 ^ 2
      linear_combination -row193 h
  have he := clear_contact_circuit (contactR x i) (contactR₂ x i) (contactV x i)
    (inverseWeight x i) (q x i) hr₂ (inverseWeights_of_oldRows h i).1
    (by fin_cases i <;> first | exact row155 h | exact row156 h | exact row205 h)
    (by fin_cases i <;> first | exact row78 h | exact row91 h | exact row194 h)
  rw [hr] at he
  refine ⟨?_, he⟩
  intro hn
  rw [hn, mul_zero] at he
  have hzero : (contactArgument x i - 1)^2 = 0 := by
    by_contra hne
    exact pow_ne_zero 5 hne he.symm
  rw [hzero] at hn
  norm_num [contactPolynomial] at hn

theorem contactArgument_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    contactArgument x i ≠ 0 := by
  have hn := (contactCircuit_of_oldRows h i).1
  intro hzero
  norm_num [hzero, contactPolynomial] at hn

/-- The square-scaling identities for the three detector arguments force
 their p-adic valuations to have the same parity. This records the exact
 parity consequence of the old rows, independently of the contact-prime
 matching input. -/
theorem contactArgument_padicVal_difference_even
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (p : ℕ) [Fact p.Prime] :
    Even (padicValRat p (contactArgument x 1) - padicValRat p (contactArgument x 0)) ∧
    Even (padicValRat p (contactArgument x 2) - padicValRat p (contactArgument x 0)) := by
  have hscale := contactArgument_scale h
  have hS0 : sourceAggregateS₀ x ≠ 0 := by
    intro hz
    have hz1 : contactArgument x 1 = 0 := by rw [hscale.1, hz]; ring
    exact contactArgument_ne_zero h 1 hz1
  have hS01 : sourceAggregateS₀ x + sourceAggregateS₁ x ≠ 0 := by
    intro hz
    have hz2 : contactArgument x 2 = 0 := by rw [hscale.2, hz]; ring
    exact contactArgument_ne_zero h 2 hz2
  have hv1 : padicValRat p (contactArgument x 1) =
      padicValRat p (contactArgument x 0) + 2 * padicValRat p (sourceAggregateS₀ x) := by
    rw [hscale.1, padicValRat.mul (contactArgument_ne_zero h 0) (pow_ne_zero 2 hS0),
      padicValRat.pow]
    ring
  have hv2 : padicValRat p (contactArgument x 2) =
      padicValRat p (contactArgument x 0) +
        2 * padicValRat p (sourceAggregateS₀ x + sourceAggregateS₁ x) := by
    rw [hscale.2, padicValRat.mul (contactArgument_ne_zero h 0)
      (pow_ne_zero 2 hS01), padicValRat.pow]
    ring
  constructor
  · rw [hv1]
    exact ⟨padicValRat p (sourceAggregateS₀ x), by ring⟩
  · rw [hv2]
    exact ⟨padicValRat p (sourceAggregateS₀ x + sourceAggregateS₁ x), by ring⟩

/-- The two rational height transfers used with the exact fourth-column aggregate. -/
theorem contactArgument_height_scales {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    2*sourceRationalLogHeight (sourceAggregateS₀ x) ≤
      sourceRationalLogHeight (contactArgument x 0) + sourceRationalLogHeight (contactArgument x 1) ∧
    2*sourceRationalLogHeight (sourceAggregateS₀ x + sourceAggregateS₁ x) ≤
      sourceRationalLogHeight (contactArgument x 0) + sourceRationalLogHeight (contactArgument x 2) := by
  have H (u t : ℚ) (ht : t = contactArgument x 0 * u^2) :
      2*sourceRationalLogHeight u ≤
        sourceRationalLogHeight (contactArgument x 0) + sourceRationalLogHeight t := by
    have he : u^2 = (contactArgument x 0)⁻¹ * t := by
      rw [ht, ← mul_assoc, inv_mul_cancel₀ (contactArgument_ne_zero h 0), one_mul]
    have hb := Height.logHeight₁_mul_le (contactArgument x 0)⁻¹ t
    rw [← he, Height.logHeight₁_pow, Height.logHeight₁_inv] at hb
    simpa only [sourceRationalLogHeight_eq_mathlib, Nat.cast_ofNat] using hb
  exact ⟨H _ _ (contactArgument_scale h).1, H _ _ (contactArgument_scale h).2⟩

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
