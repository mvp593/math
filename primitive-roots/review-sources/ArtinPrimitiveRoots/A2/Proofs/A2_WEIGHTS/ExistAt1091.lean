import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0978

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

theorem pRadialSchwartzWeightBound_uniformScale
    (g : SchwartzMap ℂ ℂ) (σ δ : ℝ) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ δ → ∀ z : ℂ,
      ‖g ((Real.exp (t / 2) : ℂ) * z)‖ * Complex.normSq z ^ σ ≤
        C * bridgeComplexMajorant σ z := by
  obtain ⟨C₀, hC₀, hbase⟩ := pRadialSchwartzWeightBound g σ hσ
  let b : ℝ := Real.exp (-δ / 2)
  let c : ℝ := min 1 (b ^ 2)
  let p : ℝ := σ + 3
  let C : ℝ := C₀ * c ^ (-p)
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hb)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcb : c ≤ b ^ 2 := min_le_right _ _
  have hp : 0 < p := by dsimp [p]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht z
  let a : ℝ := Real.exp (t / 2)
  have ha : 0 < a := Real.exp_pos _
  have hta : b ≤ a := by
    dsimp [a, b]
    apply Real.exp_le_exp.mpr
    linarith [neg_abs_le t, ht]
  have hqa : Complex.normSq ((a : ℂ) * z) = a ^ 2 * Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    ring
  by_cases hz : z = 0
  · subst z
    simp [bridgeComplexMajorant, hσ.ne']
  · have hq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    have hqa_pos : 0 < Complex.normSq ((a : ℂ) * z) := by
      rw [hqa]
      positivity
    have hden : 0 < (1 + Complex.normSq ((a : ℂ) * z)) ^ p :=
      Real.rpow_pos_of_pos (by positivity) p
    have hqpow : 0 < Complex.normSq ((a : ℂ) * z) ^ σ :=
      Real.rpow_pos_of_pos hqa_pos σ
    have hpoint := hbase ((a : ℂ) * z)
    have hnorm : ‖g ((a : ℂ) * z)‖ ≤ C₀ /
        (1 + Complex.normSq ((a : ℂ) * z)) ^ p := by
      have haz : (a : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hz
      have hmul :
          Complex.normSq ((a : ℂ) * z) ^ σ *
            (‖g ((a : ℂ) * z)‖ *
              (1 + Complex.normSq ((a : ℂ) * z)) ^ p) ≤
            Complex.normSq ((a : ℂ) * z) ^ σ * C₀ := by
        have hpoint' :
            ‖g ((a : ℂ) * z)‖ * Complex.normSq ((a : ℂ) * z) ^ σ ≤
              C₀ * (Complex.normSq ((a : ℂ) * z) ^ σ /
                (1 + Complex.normSq ((a : ℂ) * z)) ^ p) := by
          simpa [bridgeComplexMajorant, p, haz] using hpoint
        calc
          _ = (‖g ((a : ℂ) * z)‖ * Complex.normSq ((a : ℂ) * z) ^ σ) *
                (1 + Complex.normSq ((a : ℂ) * z)) ^ p := by ring
          _ ≤ (C₀ * (Complex.normSq ((a : ℂ) * z) ^ σ /
                (1 + Complex.normSq ((a : ℂ) * z)) ^ p)) *
                (1 + Complex.normSq ((a : ℂ) * z)) ^ p :=
                  mul_le_mul_of_nonneg_right hpoint' (Real.rpow_nonneg (by positivity) p)
          _ = _ := by field_simp [hden.ne'] <;> ring
      have hnormden : ‖g ((a : ℂ) * z)‖ *
          (1 + Complex.normSq ((a : ℂ) * z)) ^ p ≤ C₀ :=
        le_of_mul_le_mul_left hmul hqpow
      exact (le_div_iff₀ hden).2 hnormden
    have hcscale : c * (1 + Complex.normSq z) ≤
        1 + Complex.normSq ((a : ℂ) * z) := by
      rw [hqa]
      have hca : c ≤ a ^ 2 := le_trans hcb (pow_le_pow_left₀ (by linarith) hta 2)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (Complex.normSq_nonneg z),
        mul_nonneg (sub_nonneg.mpr hca) (Complex.normSq_nonneg z)]
    have hdenCompare :
        (1 + Complex.normSq ((a : ℂ) * z)) ^ p ≥
          c ^ p * (1 + Complex.normSq z) ^ p := by
      calc
        _ = (1 + Complex.normSq ((a : ℂ) * z)) ^ p := rfl
        _ ≥ (c * (1 + Complex.normSq z)) ^ p :=
          Real.rpow_le_rpow (by positivity) hcscale hp.le
        _ = _ := by rw [Real.mul_rpow hc.le (by positivity)]
    have hratio :
        (‖g ((a : ℂ) * z)‖ * Complex.normSq z ^ σ) ≤
          C₀ * c ^ (-p) *
            (Complex.normSq z ^ σ / (1 + Complex.normSq z) ^ p) := by
      calc
        _ ≤ (C₀ / (1 + Complex.normSq ((a : ℂ) * z)) ^ p) *
              Complex.normSq z ^ σ :=
                mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (by positivity) σ)
        _ ≤ (C₀ / (c ^ p * (1 + Complex.normSq z) ^ p)) *
              Complex.normSq z ^ σ := by
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left hC₀
                    (mul_pos (Real.rpow_pos_of_pos hc p)
                      (Real.rpow_pos_of_pos (by positivity) p)) hdenCompare)
                  (Real.rpow_nonneg (by positivity) σ)
        _ = _ := by
          rw [Real.rpow_neg hc.le]
          field_simp [hc.ne', (Real.rpow_pos_of_pos hc p).ne',
            (Real.rpow_pos_of_pos (by positivity) p).ne']
    simpa [a, bridgeComplexMajorant, C, p, hz] using hratio


end ArtinPrimitiveRoots.Proofs.a2_weights_p
