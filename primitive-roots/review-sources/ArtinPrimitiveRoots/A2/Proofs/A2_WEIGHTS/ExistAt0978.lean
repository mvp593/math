import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pRadialSchwartzWeightBound (g : SchwartzMap ℂ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖g z‖ * Complex.normSq z ^ σ ≤ C * bridgeComplexMajorant σ z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (σ + 3)
  let C0 : ℝ := max ((SchwartzMap.seminorm ℂ 0 0) g) 0
  let Cn : ℝ := max ((SchwartzMap.seminorm ℂ (2 * n) 0) g) 0
  let p : ℝ := σ + 3
  let C : ℝ := max C0 Cn * 2 ^ p
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCn : 0 ≤ Cn := le_max_right _ _
  have hp : 0 < p := by dsimp [p]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z
  by_cases hz : z = 0
  · subst z
    simp [bridgeComplexMajorant, hσ.ne']
  · have hqpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    have hqnonneg : 0 ≤ Complex.normSq z := le_of_lt hqpos
    have hnorm : ‖g z‖ ≤ C0 := by
      have h := SchwartzMap.norm_le_seminorm ℂ g z
      exact h.trans (le_max_left _ _)
    have hpow : Complex.normSq z ^ n = ‖z‖ ^ (2 * n) := by
      rw [Complex.normSq_eq_norm_sq, ← pow_mul]
    have hjet : Complex.normSq z ^ n * ‖g z‖ ≤ Cn := by
      rw [hpow]
      simpa only [norm_iteratedFDeriv_zero] using
        (SchwartzMap.le_seminorm ℂ (2 * n) 0 g z).trans (le_max_left _ _)
    let q : ℝ := Complex.normSq z
    have hqpos' : 0 < q := hqpos
    have hqnonneg' : 0 ≤ q := hqnonneg
    have htail : ‖g z‖ ≤ Cn * q ^ (-(n : ℝ)) := by
      have hqpow : 0 < q ^ n := pow_pos hqpos' n
      have hdiv : ‖g z‖ ≤ Cn / q ^ n := by
        apply (le_div_iff₀ hqpow).2
        simpa [q, mul_comm] using hjet
      calc
        ‖g z‖ ≤ Cn / q ^ n := hdiv
        _ = Cn * q ^ (-(n : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast, Real.rpow_neg hqpos'.le]
    have hmajorant_pos : 0 < (1 + q) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hsmall (hq : q ≤ 1) :
        ‖g z‖ * q ^ σ ≤ C0 * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by
      have hden : (1 + q) ^ p ≤ 2 ^ p := by
        apply Real.rpow_le_rpow (by positivity) (by linarith) hp.le
      have hpow : q ^ σ ≤ 2 ^ p * q ^ σ / (1 + q) ^ p := by
        apply (le_div_iff₀ hmajorant_pos).2
        calc
          q ^ σ * (1 + q) ^ p ≤ q ^ σ * 2 ^ p :=
            mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hqnonneg' σ)
          _ = 2 ^ p * q ^ σ := by ring
      have hpow' : q ^ σ ≤ 2 ^ p * (q ^ σ / (1 + q) ^ p) := by
        simpa [mul_div_assoc] using hpow
      calc
        ‖g z‖ * q ^ σ ≤ C0 * q ^ σ :=
          mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg hqnonneg' σ)
        _ ≤ C0 * (2 ^ p * (q ^ σ / (1 + q) ^ p)) :=
          mul_le_mul_of_nonneg_left hpow' hC0
        _ = C0 * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by ring
    have hlarge (hq : 1 ≤ q) :
        ‖g z‖ * q ^ σ ≤ Cn * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by
      have hden : (1 + q) ^ p ≤ 2 ^ p * q ^ p := by
        calc
          (1 + q) ^ p ≤ (2 * q) ^ p :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) hp.le
          _ = 2 ^ p * q ^ p := Real.mul_rpow (by norm_num) hqnonneg'
      have hfactor : q ^ (-3 : ℝ) ≤ 2 ^ p * q ^ σ / (1 + q) ^ p := by
        apply (le_div_iff₀ hmajorant_pos).2
        calc
          q ^ (-3 : ℝ) * (1 + q) ^ p ≤ q ^ (-3 : ℝ) * (2 ^ p * q ^ p) :=
            mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hqnonneg' _)
          _ = 2 ^ p * (q ^ (-3 : ℝ) * q ^ p) := by ring
          _ = 2 ^ p * q ^ (p - 3) := by
            rw [← Real.rpow_add hqpos']
            congr 2 <;> ring
          _ = 2 ^ p * q ^ σ := by dsimp [p]; ring
      have hfactor' : q ^ (-3 : ℝ) ≤ 2 ^ p * (q ^ σ / (1 + q) ^ p) := by
        simpa [mul_div_assoc] using hfactor
      have hqexp : q ^ (σ - (n : ℝ)) ≤ q ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      have htail' : ‖g z‖ * q ^ σ ≤ Cn * q ^ (-3 : ℝ) := by
        calc
          ‖g z‖ * q ^ σ ≤ (Cn * q ^ (-(n : ℝ))) * q ^ σ :=
            mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hqnonneg' σ)
          _ = Cn * q ^ (σ - (n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hqpos']
            congr 1
            ring
          _ ≤ Cn * q ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hqexp hCn
      calc
        ‖g z‖ * q ^ σ ≤ Cn * q ^ (-3 : ℝ) := htail'
        _ ≤ Cn * (2 ^ p * (q ^ σ / (1 + q) ^ p)) :=
          mul_le_mul_of_nonneg_left hfactor' hCn
        _ = Cn * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by ring
    have hbound : ‖g z‖ * q ^ σ ≤ C * (q ^ σ / (1 + q) ^ p) := by
      dsimp [C]
      have hratio : 0 ≤ 2 ^ p * (q ^ σ / (1 + q) ^ p) := by positivity
      by_cases hq : q ≤ 1
      · calc
          ‖g z‖ * q ^ σ ≤ C0 * 2 ^ p * (q ^ σ / (1 + q) ^ p) := hsmall hq
          _ = C0 * (2 ^ p * (q ^ σ / (1 + q) ^ p)) := by ring
          _ ≤ max C0 Cn * (2 ^ p * (q ^ σ / (1 + q) ^ p)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hratio
          _ = max C0 Cn * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by ring
      · calc
          ‖g z‖ * q ^ σ ≤ Cn * 2 ^ p * (q ^ σ / (1 + q) ^ p) :=
            hlarge (le_of_not_ge hq)
          _ = Cn * (2 ^ p * (q ^ σ / (1 + q) ^ p)) := by ring
          _ ≤ max C0 Cn * (2 ^ p * (q ^ σ / (1 + q) ^ p)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hratio
          _ = max C0 Cn * 2 ^ p * (q ^ σ / (1 + q) ^ p) := by ring
    simpa [bridgeComplexMajorant, q, p, hz] using hbound


end ArtinPrimitiveRoots.Proofs.a2_weights_p
