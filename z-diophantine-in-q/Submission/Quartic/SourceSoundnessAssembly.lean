/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceFixedSoundness
import Quartic.SourceLucasCutoff

namespace Quartic

private theorem cast_dyadic_succ_le {k L : ℕ} (h : (2 : ℕ)^k + 1 ≤ L) :
    sourceContactDyadic k + 1 ≤ (L : ℝ) := by
  rw [sourceContactDyadic_eq]
  exact_mod_cast h

private theorem cast_dyadic_mul_lt {k L : ℕ} (h : 40 * (2 : ℕ)^k < L) :
    40 * sourceContactDyadic k < (L : ℝ) := by
  rw [sourceContactDyadic_eq]
  exact_mod_cast h

private theorem two_le_dyadic (k : ℕ) (hk : k ≠ 0) : 2 ≤ sourceContactDyadic k := by
  rw [sourceContactDyadic_eq]
  exact le_self_pow₀ (by norm_num) hk

/-- The final elementary soundness argument, with its interfaces to the
    scalar and contact geometry explicit. The hypotheses still have to be
    established for a solution of the exact row table. -/
theorem sourceFixedSoundness_den_one (X : ℚ) (n a t b : ℤ) (c M₀ : ℕ)
    (M : Fin 3 → ℕ) (H : Fin 3 → ℝ) (B U V : ℝ)
    (hc : 0 < c) (hM₀ : 1 ≤ M₀) (hM : ∀ i, 1 ≤ M i)
    (hcB : (c : ℝ) - 1 ≤ B) (hca : (c : ℝ) - 1 ≤ (|a| : ℤ))
    (hn : (|n| : ℤ) ≤ B) (ha : (|a| : ℤ) ≤ B)
    (ht : (|t| : ℤ) ≤ B) (hb : (|b| : ℤ) ≤ B) (hb₀ : b ≠ 0)
    (hscalar : (149 : ℕ)^45988 * M₀^3 ∣ c)
    (hβ : Height.logHeight₁ (51*X^2+2504) ≤
      sourceContactDyadic 221234 * (M₀ : ℝ)^(7/3 : ℝ))
    (hΔ : ∀ i, (M i : ℤ)^3 ∣ sourceLucasDelta a t b)
    (hinput : ∀ i, (M i : ℤ) ∣ ((n : ℚ) - (51*X^2+2504)).num)
    (hheight : ∀ i, H i ≤ sourceComparisonK₂ * (M i : ℝ) * (22 + Real.log (M i : ℝ) / 2)^2)
    (hU : 2*U ≤ H 0 + H 1) (hV : 2*V ≤ H 0 + H 2)
    (hB : B^2 ≤ 2*U + 2*V + 82) : X.den = 1 := by
  let L : ℕ := 149^45988
  let β : ℚ := 51*X^2+2504
  have hLc : L ≤ c := Nat.le_of_dvd hc (dvd_trans (dvd_mul_right L (M₀^3)) hscalar)
  have hLcr : (L : ℝ) ≤ c := Nat.cast_le.mpr hLc
  have hLlarge : (4640000 : ℝ) < (L : ℝ) := by
    have e := (Nat.cast_lt (α := ℝ)).mpr sourceSoundnessThresholds_9682.2.2.1
    simpa only [Nat.cast_ofNat] using e
  have hclarge := hLlarge.trans_le hLcr
  have hK : 40 * sourceContactDyadic 221234 < (L : ℝ) :=
    cast_dyadic_mul_lt sourceSoundnessThresholds_9682.2.1
  have hlim : sourceContactDyadic 331969 ≤ B := by
    have ee : sourceContactDyadic 331969 + 1 ≤ (L : ℝ) :=
      cast_dyadic_succ_le sourceSoundnessThresholds_9682.1
    linarith only [ee, hLcr, hcB]
  have hB₂ : 2 ≤ B := (two_le_dyadic _ (by decide)).trans hlim
  have hB₁ : 1 ≤ B := by linarith only [hB₂]
  have hβsmall : Height.logHeight₁ β < (c : ℝ)/40 :=
    sourceScalar_height_lt hc hK hM₀ hscalar hβ
  have hdelta : sourceLucasDelta a t b = 0 := by
    by_contra hd
    have hj : (1 : ℝ) ≤ (sourceLucasDelta a t b).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hd
    have htr := sourceComparison_heightTransfer M H B U V _ 3 (by decide) hd hM hΔ hheight hU hV hB
    simp only [Nat.cast_ofNat, show (2:ℝ)*3 = 6 by norm_num] at htr
    have he := sourceLucasComparison_of_heightTransfer hB₁ hj (sourceLucas_delta_bound hB₂ ha ht hb) htr
    exact (not_lt_of_ge (sourceLucasComparison_cutoff hlim).le) he
  have heq : (n : ℚ) = β := by
    by_contra he
    let J := ((n : ℚ) - β).num
    have hJ : J ≠ 0 := Rat.num_ne_zero.mpr (sub_ne_zero.mpr he)
    have hj : (1 : ℝ) ≤ J.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hJ
    have hd : ∀ i, (M i : ℤ)^1 ∣ J := by simpa only [pow_one] using hinput
    have htr := sourceComparison_heightTransfer M H B U V J 1 (by decide) hJ hM hd hheight hU hV hB
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at htr
    have hh := Height.zero_le_logHeight₁ β
    have hlog := sourceInput_log_of_heightTransfer hB₁ hh hj (sourceInput_num_bound n β hB₁ hn) htr
    have hup := sourceInput_log_upper hB₁ hh hclarge hβsmall hlog
    have hlow := sourceLucas_log_lower (by linarith only [hclarge]) hca ht hb₀ hdelta
    linarith only [hup, hlow, hclarge]
  exact sourceInput_den_one_of_beta_int X n heq

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
