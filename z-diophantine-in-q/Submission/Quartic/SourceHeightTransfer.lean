/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactHeight

namespace Quartic

/-- The explicit constant of the two-block height argument. -/
noncomputable def sourceComparisonK₂ : ℝ := sourceContactDyadic 221274

private theorem sourceComparisonK₂_ge_one : 1 ≤ sourceComparisonK₂ := by
  rw [sourceComparisonK₂, sourceContactDyadic_eq]
  exact one_le_pow₀ (by norm_num)

/-- `|J|^(1/k)` uniformly bounds the three radicals if each radical's
    `k`th power divides the same nonzero integer. They need not be coprime. -/
theorem sourceRadical_le_rpow_natAbs {M k : ℕ} {J : ℤ} (hk : 0 < k) (hJ : J ≠ 0)
    (h : (M : ℤ)^k ∣ J) : (M : ℝ) ≤ (J.natAbs : ℝ)^(1 / (k : ℝ)) := by
  have hd : M^k ∣ J.natAbs := by
    obtain ⟨q, hq⟩ := h
    refine ⟨q.natAbs, ?_⟩
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hq
  have hb : (M : ℝ)^k ≤ (J.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hJ) hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp := Real.rpow_le_rpow (by positivity) hb (one_div_nonneg.mpr hk'.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hk'), Real.rpow_one] at hp

/-- Transfer of the three contact bounds to the maximum gap, with the
    constants of the explicit-parameter soundness argument. `H 0`,
    `H 1`, `H 2` are the three contact parameter heights. -/
theorem sourceComparison_heightTransfer (M : Fin 3 → ℕ) (H : Fin 3 → ℝ) (B U V : ℝ)
    (J : ℤ) (k : ℕ) (hk : 0 < k) (hJ : J ≠ 0)
    (hM : ∀ i, 1 ≤ M i) (hdiv : ∀ i, (M i : ℤ)^k ∣ J)
    (hheight : ∀ i, H i ≤ sourceComparisonK₂ * (M i : ℝ) * (22 + Real.log (M i : ℝ) / 2)^2)
    (hU : 2*U ≤ H 0 + H 1) (hV : 2*V ≤ H 0 + H 2)
    (hB : B^2 ≤ 2*U + 2*V + 82) :
    B^2 ≤ 5*sourceComparisonK₂*(J.natAbs : ℝ)^(1 / (k : ℝ)) *
      (22 + Real.log (J.natAbs : ℝ)/(2*(k : ℝ)))^2 := by
  let X := (J.natAbs : ℝ)^(1 / (k : ℝ))
  have hJone : (1 : ℝ) ≤ J.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hJ
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 1 ≤ X := Real.one_le_rpow hJone (by positivity)
  let D := sourceComparisonK₂ * X * (22 + Real.log X / 2)^2
  have hD (i : Fin 3) : H i ≤ D := by
    have hp : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
    have hle : (M i : ℝ) ≤ X := sourceRadical_le_rpow_natAbs hk hJ (hdiv i)
    have hlog := Real.log_le_log (zero_lt_one.trans_le hp) hle
    have hlog₀ := Real.log_nonneg hp
    have hK : 0 ≤ sourceComparisonK₂ := zero_le_one.trans sourceComparisonK₂_ge_one
    apply (hheight i).trans
    dsimp only [D]
    gcongr
  have hlogX := Real.log_nonneg hX
  have hD82 : 82 ≤ D := by
    have hKX : 1 ≤ sourceComparisonK₂ * X := one_le_mul_of_one_le_of_one_le sourceComparisonK₂_ge_one hX
    have hs : (22 : ℝ)^2 ≤ (22 + Real.log X / 2)^2 := by gcongr; linarith
    calc
      (82 : ℝ) ≤ 1 * 22^2 := by norm_num
      _ ≤ D := mul_le_mul hKX hs (by norm_num) (zero_le_one.trans hKX)
  have hlogEq : Real.log X / 2 = Real.log (J.natAbs : ℝ) / (2*(k : ℝ)) := by
    rw [Real.log_rpow (zero_lt_one.trans_le hJone)]
    ring
  calc
    B^2 ≤ 5*D := by linarith only [hU, hV, hB, hD 0, hD 1, hD 2, hD82]
    _ = _ := by dsimp only [D]; rw [hlogEq]; dsimp only [X]; ring

/-- The logarithmic inequality for a nonzero input difference forces the
    maximum gap to have log less than `c/10` at the source threshold. -/
theorem sourceInput_log_upper {B t c : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t)
    (hc : 4640000 < c) (htc : t < c/40)
    (h : Real.log B ≤ Real.log (10*sourceComparisonK₂) + t +
      2*Real.log (23 + (Real.log B+t)/2)) : Real.log B < c/10 := by
  let b := Real.log B
  have hb : 0 ≤ b := Real.log_nonneg hB
  let z := 1 + (b+t)/46
  have hz : 0 < z := by dsimp only [z]; linarith
  have hzLog := Real.log_le_sub_one_of_pos hz
  have hFactor : 23 + (b+t)/2 = 23*z := by dsimp only [z]; ring
  change b ≤ _ + t + 2*Real.log (23 + (b+t)/2) at h
  rw [hFactor, Real.log_mul (by norm_num) hz.ne'] at h
  have hK : 0 < sourceComparisonK₂ := zero_lt_one.trans_le sourceComparisonK₂_ge_one
  have hLogConst : Real.log (10*sourceComparisonK₂) + 2*Real.log 23 =
      Real.log (5290*sourceComparisonK₂) := by
    have hsq : Real.log ((23 : ℝ)^2) = 2*Real.log 23 := by rw [Real.log_pow]; norm_num
    rw [← hsq, ← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hd : Real.log (5290 * sourceComparisonK₂) < 221287 := by
    rw [sourceComparisonK₂, sourceContactDyadic_eq]
    have h1 : (5290 : ℝ) < 2^13 := by norm_num
    have h2 : Real.log (5290 : ℝ) < 13 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using (Real.log_lt_log (by norm_num) h1)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [h2, Real.log_two_lt_d9]
  dsimp only [z] at hzLog
  linarith only [h, hzLog, hLogConst, hd, ht, hc, htc]

/-- The scalar divisibility inequality yields `h(β)<c/40` at `N=9682`
    once the base contact-height bound and the scalar radical divisor are
    supplied. `L` is the forced prime power `149^45988`. -/
theorem sourceScalar_height_lt {β : ℚ} {L M c : ℕ} (hc : 0 < c)
    (hL : 40 * sourceContactDyadic 221234 < (L : ℝ)) (hM : 1 ≤ M)
    (hd : L * M^3 ∣ c)
    (hh : Height.logHeight₁ β ≤ sourceContactDyadic 221234 * (M : ℝ)^(7/3 : ℝ)) :
    Height.logHeight₁ β < (c : ℝ)/40 := by
  have hK : 0 < sourceContactDyadic 221234 := by rw [sourceContactDyadic_eq]; positivity
  have hL' : 0 < (L : ℝ) := by linarith only [hK, hL]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd' : (L : ℝ) * (M : ℝ)^3 ≤ c := by exact_mod_cast Nat.le_of_dvd hc hd
  have hs : (M : ℝ)^(7/3 : ℝ) ≤ (M : ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM' (by norm_num)
  have h := mul_le_mul_of_nonneg_left hs hK.le
  have hpos : 0 < (M : ℝ)^3 := pow_pos (zero_lt_one.trans_le hM') _
  have hstrict := mul_lt_mul_of_pos_right hL hpos
  linarith only [hh.trans h, hstrict, hd']

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
