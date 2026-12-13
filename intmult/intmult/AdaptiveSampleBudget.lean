/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSampleRaw
import SharpRate

/-! Convert the raw command's asymptotic resource bounds into bounds on the
actual selected sample calls. -/

namespace AdaptiveTape

open Filter
open OAI.Computability.NearSquareRoot
open Asymptotics Real

theorem sampleRawWidth_tendsto : Tendsto sampleRawWidth atTop atTop := by
  apply tendsto_atTop.mpr
  intro v
  filter_upwards [eventually_ge_atTop (v ^ 2)] with n hn
  let r := sampleSplitCount n
  let u := sampleLimbWidth n
  let h := Nat.clog 2 (2 * r)
  let w := sampleRawWidth n
  have hr : 0 < r := sampleSplitCount_pos n
  have hh : 0 < h := Nat.clog_pos (by decide) (by omega)
  have hrw : r ≤ w := (Nat.le_mul_of_pos_right r hh).trans (Nat.le_add_left _ _)
  have huw : u ≤ w := Nat.le_add_right _ _
  have hw : n ≤ w ^ 2 := by
    rw [pow_two]
    exact (sampleLimbWidth_padding n).1.trans (Nat.mul_le_mul hrw huw)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn.trans hw)

theorem sampleLogWidth_tendsto : Tendsto sampleLogWidth atTop atTop := by
  apply tendsto_atTop.mpr
  intro v
  filter_upwards [eventually_ge_atTop (2 ^ v)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (Nat.le_add_left _ _))

/-- Any fixed-degree preprocessing of the short interpolation weights fits
in a linear budget, for both time and reusable space. -/
theorem sampleSplitPolynomial_eventually_linear (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (sampleSplitCount n + 1) ^ d ≤ n + 1 := by
  have htop : Tendsto (fun n => (sampleLogWidth n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sampleLogWidth_tendsto
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (d : ℝ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).bound
    (show (0 : ℝ) < 1 / (2 * 2 ^ d) by positivity)
  filter_upwards [htop.eventually hsmall, sampleLogWidth_tendsto.eventually_ge_atTop 1]
    with n hsmall hk
  let k := sampleLogWidth n
  let r := sampleSplitCount n
  have hrk : r ≤ k := (show r ≤ r ^ 5 by
    simpa only [pow_one] using Nat.pow_le_pow_right (sampleSplitCount_pos n)
      (show (1 : ℕ) ≤ 5 by decide)).trans (sampleSplitCount_fifthRoot n).1
  have hle : (r + 1 : ℝ) ≤ 2 * k := by exact_mod_cast (show r + 1 ≤ 2 * k by omega)
  have hpow : ((k : ℝ) ^ d) ≤ (1 / (2 * 2 ^ d)) * (2 : ℝ) ^ k := by
    change ‖(k : ℝ) ^ (d : ℝ)‖ ≤ _ at hsmall
    simp only [Real.rpow_natCast, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hsmall
    change ‖(k : ℝ) ^ d‖ ≤ (1 / (2 * 2 ^ d)) * ‖(2 : ℝ) ^ k‖ at hsmall
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ d),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k)] at hsmall
  have hbase : (2 : ℝ) ^ k ≤ (n : ℝ) + 2 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2 + n ≠ 0 by omega)).trans_eq (Nat.add_comm 2 n)
  have htwo : (0 : ℝ) < 2 ^ d := by positivity
  have hwork : (2 : ℝ) ^ d * (k : ℝ) ^ d ≤ (2 : ℝ) ^ k / 2 := by
    calc
      _ ≤ 2 ^ d * ((1 / (2 * 2 ^ d)) * 2 ^ k) := mul_le_mul_of_nonneg_left hpow htwo.le
      _ = _ := by field_simp
  have hfinal : ((r : ℝ) + 1) ^ d ≤ (n : ℝ) + 1 := by
    calc
      _ ≤ (2 * (k : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hle _
      _ = 2 ^ d * (k : ℝ) ^ d := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k / 2 := hwork
      _ ≤ _ := by linarith only [hbase, Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hfinal

theorem rawSampleSpace_eventually_linear (A : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (rawSpace : ∀ᶠ v in atTop, (A v : ℝ) ≤ C * v * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (A (sampleRawWidth n) : ℝ) ≤ (14 * C) * (n + 1) := by
  filter_upwards [sampleRawWidth_tendsto.eventually rawSpace,
    sampleLogWidth_tendsto.eventually (eventually_ge_atTop (1024 : ℕ))] with n hraw hk
  let w := sampleRawWidth n
  have hwn : w ≤ n := sampleOperandWidth_le_of_large_input hk
  have hlog : (sampleLogWidth w : ℝ) ≤ (sampleLogWidth n : ℝ) := by
    exact_mod_cast Nat.log_mono_right (b := 2) (Nat.add_le_add_left hwn 2)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hlog (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hk1 : (1 : ℝ) ≤ (sampleLogWidth n : ℝ) := by
    exact_mod_cast (show 1 ≤ sampleLogWidth n by omega)
  have hpen := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
    hk1 (by norm_num : (-1 / 30 : ℝ) ≤ 0)
  rw [Real.one_rpow] at hpen
  have hcap : (w : ℝ) * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ) ≤ 6 * (n : ℝ) + 8 := by
    refine (sampleOperandWorkspace_le n).trans ?_
    exact mul_le_of_le_one_right (by positivity) hpen
  calc
    _ ≤ C * w * (sampleLogWidth w : ℝ) ^ (1 / 6 : ℝ) := hraw
    _ ≤ C * w * (sampleLogWidth n : ℝ) ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ C * (6 * (n : ℝ) + 8) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcap hC
    _ ≤ _ := by nlinarith

theorem rawSampleTime_eventually_sharp (T : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (rawTime : ∀ᶠ v in atTop, (T v : ℝ) ≤ sharpTime C v) :
    ∀ᶠ n : ℕ in atTop, (((2 * sampleSplitCount n - 1) * T (sampleRawWidth n) : ℕ) : ℝ) ≤
      14 * sharpTime C n := by
  filter_upwards [sampleRawWidth_tendsto.eventually rawTime,
    sampleLogWidth_tendsto.eventually (eventually_ge_atTop (1024 : ℕ)),
    (sharpLogWidth_tendsto.comp sampleRawWidth_tendsto).eventually
      (eventually_ge_atTop (1 : ℝ)),
    sampleRawWidth_tendsto.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with n hraw hk hsharp hpos hn
  let w := sampleRawWidth n
  let d := 2 * sampleSplitCount n - 1
  have hwn : w ≤ n := sampleOperandWidth_le_of_large_input hk
  have hpos' : (1 : ℝ) ≤ w := by exact_mod_cast hpos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln := Real.log_nonneg hn'
  have hlw := Real.log_nonneg hpos'
  have hlog := Real.log_le_log (zero_lt_one.trans_le hpos')
    (Nat.cast_le.mpr hwn : (w : ℝ) ≤ n)
  have hx : sharpLogWidth w ≤ sharpLogWidth n := by
    exact Real.log_le_log (by linarith) (add_le_add_right hlog 1)
  have hpen : sharpPenalty (sharpLogWidth w) ≤ sharpPenalty (sharpLogWidth n) := by
    unfold sharpPenalty
    have hbase := (show 1 ≤ sharpLogWidth w from hsharp)
    have hx₀ := zero_le_one.trans hbase
    have hy₀ := zero_le_one.trans (hbase.trans hx)
    have hlogx := Real.log_nonneg hbase
    have hlogy := Real.log_nonneg (hbase.trans hx)
    have hb := Real.log_le_log (zero_lt_one.trans_le hbase) hx
    exact mul_le_mul
      (Real.rpow_le_rpow hx₀ hx (by norm_num))
      (Real.rpow_le_rpow hlogx hb (by norm_num))
      (Real.rpow_nonneg hlogx _) (Real.rpow_nonneg hy₀ _)
  have ha :
      (1 + Real.log w) ^ (1 / 2 : ℝ) * Real.exp (C * sharpPenalty (sharpLogWidth w)) ≤
      (1 + Real.log n) ^ (1 / 2 : ℝ) * Real.exp (C * sharpPenalty (sharpLogWidth n)) := by
    apply mul_le_mul (Real.rpow_le_rpow (by linarith) (add_le_add_right hlog 1) (by norm_num))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpen hC)) (Real.exp_pos _).le
    exact Real.rpow_nonneg (by linarith) _
  have hdw : (d : ℝ) * w ≤ 14 * (n : ℝ) := by
    have inh : d * w ≤ 6 * n + 8 := sampleOperandWidths_total_le n
    exact_mod_cast (inh.trans (show 6 * n + 8 ≤ 14 * n by omega))
  change ((d * T w : ℕ) : ℝ) ≤ 14 * sharpTime C n
  rw [Nat.cast_mul]
  calc
    _ ≤ (d : ℝ) * sharpTime C w := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg _)
    _ = C * ((d : ℝ) * w) *
        ((1 + Real.log w) ^ (1 / 2 : ℝ) * Real.exp (C * sharpPenalty (sharpLogWidth w))) := by
      unfold sharpTime
      ring
    _ ≤ (C * (14 * (n : ℝ))) *
        ((1 + Real.log n) ^ (1 / 2 : ℝ) * Real.exp (C * sharpPenalty (sharpLogWidth n))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdw hC) ha (by positivity) (by positivity)
    _ = _ := by unfold sharpTime; ring

/-- The factor multiplying the total input width in the sweep's ordinary
operations fits within the square-root logarithmic prefactor. -/
theorem sampleHornerFactor_le_sqrt_log (n : ℕ) :
    (((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) : ℕ) : ℝ) ≤
      2 * Real.sqrt ((sampleLogWidth n : ℝ)) := by
  have hsq : ((((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) : ℕ) : ℝ) ^ 2) ≤
      4 * (sampleLogWidth n : ℝ) := by exact_mod_cast sampleLinearScanFactor_squared_le n
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (sampleLogWidth n))
  have hn := Real.sqrt_nonneg (sampleLogWidth n : ℝ)
  nlinarith

theorem sampleHornerFactor_le_logPrefactor {n : ℕ} (hn : 1 ≤ n) :
    (((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) : ℕ) : ℝ) ≤
      4 * (1 + Real.log n) ^ (1 / 2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (2 : ℝ) ^ (sampleLogWidth n) ≤ 2 + (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2 + n ≠ 0 by omega)
  have hkl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hkl
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by positivity)
    rw [Real.log_inv] at hx
    norm_num at hx
    linarith
  have h3 := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
  have hln := Real.log_nonneg hn'
  have hscale : Real.log (2 + (n : ℝ)) ≤ 2 + Real.log n := by
    have hs := Real.log_le_log (show (0 : ℝ) < 2 + n by positivity)
      (show 2 + (n : ℝ) ≤ 3 * n by linarith)
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hn').ne'] at hs
    linarith
  have hlin : (sampleLogWidth n : ℝ) ≤ 4 * (1 + Real.log n) := by
    have hlow := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (sampleLogWidth n))
    have hhalf := hlow.trans (hkl.trans hscale)
    linarith only [hhalf, hln]
  calc
    _ ≤ 2 * Real.sqrt (sampleLogWidth n : ℝ) := sampleHornerFactor_le_sqrt_log n
    _ ≤ 2 * Real.sqrt (4 * (1 + Real.log n)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlin) (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_eq_rpow]
      norm_num [Real.sqrt_eq_rpow]
      ring

/-- Charge interpolation scans and polynomial-size weight preprocessing to
the reconstruction budgets consumed by the final machine assembly. -/
theorem reconstructionBudget_of_scan (R B : ℕ → ℕ) (d : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ᶠ n : ℕ in atTop, (R n : ℝ) ≤
      K * ((n + 1) * (((sampleSplitCount n) ^ 2 * Nat.clog 2 (2 * sampleSplitCount n) : ℕ) : ℝ) +
        (((sampleSplitCount n + 1) ^ d : ℕ) : ℝ)))
    (hs : ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤
      K * (n + 1 + (((sampleSplitCount n + 1) ^ d : ℕ) : ℝ))) :
    (∀ᶠ n : ℕ in atTop, (R n : ℝ) ≤ 10 * K * n * (1 + Real.log n) ^ (1 / 2 : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤ 2 * K * (n + 1)) := by
  constructor
  · filter_upwards [ht, sampleSplitPolynomial_eventually_linear d, eventually_ge_atTop (1 : ℕ)]
      with n hn hp hpos
    let P := (1 + Real.log ↑n) ^ (1 / 2 : ℝ)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have hP : 1 ≤ P := Real.one_le_rpow (by linarith only [Real.log_nonneg hn']) (by norm_num)
    have hpoly : ((((sampleSplitCount n + 1) ^ d : ℕ) : ℝ)) ≤ n + 1 := by exact_mod_cast hp
    have hlinear : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hn']
    have hlinP : 2 * (n : ℝ) ≤ 2 * n * P := le_mul_of_one_le_right (by positivity) hP
    have hscan := mul_le_mul hlinear (sampleHornerFactor_le_logPrefactor hpos)
      (Nat.cast_nonneg _) (show 0 ≤ 2 * (n : ℝ) by positivity)
    apply hn.trans
    rw [show 10 * K * (n : ℝ) * P = K * (10 * n * P) by ring]
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith only [hscan, hpoly, hlinear, hlinP]
  · filter_upwards [hs, sampleSplitPolynomial_eventually_linear d] with n hn hp
    have hpoly : ((((sampleSplitCount n + 1) ^ d : ℕ) : ℝ)) ≤ n + 1 := by exact_mod_cast hp
    apply hn.trans
    rw [show 2 * K * ((n : ℝ) + 1) = K * (2 * (n + 1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpoly]) hK

end AdaptiveTape

#print axioms AdaptiveTape.sampleRawWidth_tendsto
#print axioms AdaptiveTape.sampleSplitPolynomial_eventually_linear
#print axioms AdaptiveTape.rawSampleSpace_eventually_linear
#print axioms AdaptiveTape.rawSampleTime_eventually_sharp
#print axioms AdaptiveTape.sampleHornerFactor_le_sqrt_log
#print axioms AdaptiveTape.sampleHornerFactor_le_logPrefactor
#print axioms AdaptiveTape.reconstructionBudget_of_scan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
