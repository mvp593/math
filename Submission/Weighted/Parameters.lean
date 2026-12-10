/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Generated exact certificate for a PROPOSED weighted-cache ledger.
No theorem here asserts that a complete 3SUM program has this runtime.
Log proof technique: Mathlib finite atanh remainder, as in the existing
ternary parameter certificates. No floating-point arithmetic is trusted. -/
noncomputable section
namespace WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

def pi0 : ℝ := (243616779804761123 / 300000000000000000 : ℝ)
def pi1 : ℝ := (11898831362460169 / 75000000000000000 : ℝ)
def pi2 : ℝ := (2929298248466067 / 100000000000000000 : ℝ)
def alpha0 : ℝ := (33792967597268441 / 37500000000000000 : ℝ)
def alpha1 : ℝ := (5345392194677281 / 60000000000000000 : ℝ)
def alpha2 : ℝ := (976432749488689 / 100000000000000000 : ℝ)
def deficit : ℝ := (2761618839492810247 / 205350000000000000000 : ℝ)
def yRoot : ℝ := (24968873950568899 / 25000000000000000 : ℝ)
def zRoot : ℝ := (124764045564793603 / 125000000000000000 : ℝ)
def cutSlope : ℝ := (8371359446423733569 / 30000000000000000 : ℝ)
def dropSlope : ℝ := (2761618839492810247 / 150000000000000000 : ℝ)
def targetExponent : ℝ := (2400349260231 / 1250000000000 : ℝ)
theorem positive_parameters :
    0 < pi0 ∧ 0 < pi1 ∧ 0 < pi2 ∧
    0 < yRoot ∧ yRoot < 1 ∧ 0 < zRoot ∧ zRoot < 1 ∧
    0 < cutSlope ∧ 0 < dropSlope := by
  norm_num [pi0, pi1, pi2, yRoot, zRoot, cutSlope, dropSlope]
theorem pi_sum : pi0 + pi1 + pi2 = 1 := by norm_num [pi0, pi1, pi2]
theorem alpha_schedule : alpha0 = pi0 + pi1 / 2 + pi2 / 3 ∧
    alpha1 = pi1 / 2 + pi2 / 3 ∧ alpha2 = pi2 / 3 := by
  norm_num [alpha0, alpha1, alpha2, pi0, pi1, pi2]
theorem cut_drop_schedule : cutSlope + dropSlope = 1369 * pi1 + 2740 * pi2 := by
  norm_num [cutSlope, dropSlope, pi1, pi2]
theorem base_layer_margin : 2740 * (alpha1 + 2 * alpha2) < 2 * cutSlope := by
  norm_num [alpha1, alpha2, cutSlope]
def bankArg : ℝ := 1 + yRoot ^ 1369 + yRoot ^ 2740
def queryArg1 : ℝ := 1 + zRoot ^ 1369
def queryArg2 : ℝ := 1 + zRoot ^ 1371 + zRoot ^ 2740

private theorem log_two_raw :
    (346573590279972654708616060729 / 500000000000000000000000000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (693147180559945309417232121459 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 3 : ℝ)| < 1) 36
  have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

private theorem log_pi0_raw :
    (96992224396229962379517495231 / 200000000000000000000000000000 : ℝ) ≤ Real.log (243616779804761123 / 150000000000000000 : ℝ) ∧ Real.log (243616779804761123 / 150000000000000000 : ℝ) ≤ (121240280495287452974396869039 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(93616779804761123 / 393616779804761123 : ℝ)| < 1) 27
  have heq : (1 + (93616779804761123 / 393616779804761123 : ℝ)) / (1 - (93616779804761123 / 393616779804761123 : ℝ)) = (243616779804761123 / 150000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-26023257322349437189955580663 / 125000000000000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-104093029289397748759822322651 / 500000000000000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (243616779804761123 / 150000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (59598404650829677893477107777 / 250000000000000000000000000000 : ℝ) ≤ Real.log (11898831362460169 / 9375000000000000 : ℝ) ∧ Real.log (11898831362460169 / 9375000000000000 : ℝ) ≤ (238393618603318711573908431109 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(2523831362460169 / 21273831362460169 : ℝ)| < 1) 18
  have heq : (1 + (2523831362460169 / 21273831362460169 : ℝ)) / (1 - (2523831362460169 / 21273831362460169 : ℝ)) = (11898831362460169 / 9375000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-1841047923076517216677787933269 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-368209584615303443335557586653 / 200000000000000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (11898831362460169 / 9375000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (314237893035759482050151059437 / 500000000000000000000000000000 : ℝ) ≤ Real.log (2929298248466067 / 1562500000000000 : ℝ) ∧ Real.log (2929298248466067 / 1562500000000000 : ℝ) ≤ (5027806288572151712802416951 / 8000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1366798248466067 / 4491798248466067 : ℝ)| < 1) 33
  have heq : (1 + (1366798248466067 / 4491798248466067 : ℝ)) / (1 - (1366798248466067 / 4491798248466067 : ℝ)) = (2929298248466067 / 1562500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-88260182432203822310077265247 / 25000000000000000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-3530407297288152892403090609873 / 1000000000000000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (2929298248466067 / 1562500000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (589058969172811360137570410643 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (33792967597268441 / 18750000000000000 : ℝ) ∧ Real.log (33792967597268441 / 18750000000000000 : ℝ) ≤ (147264742293202840034392602661 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(15042967597268441 / 52542967597268441 : ℝ)| < 1) 31
  have heq : (1 + (15042967597268441 / 52542967597268441 : ℝ)) / (1 - (15042967597268441 / 52542967597268441 : ℝ)) = (33792967597268441 / 18750000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-3252756605847935914989428463 / 31250000000000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-52044105693566974639830855407 / 500000000000000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (33792967597268441 / 18750000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (70895815558962069819245835703 / 200000000000000000000000000000 : ℝ) ≤ Real.log (5345392194677281 / 3750000000000000 : ℝ) ∧ Real.log (5345392194677281 / 3750000000000000 : ℝ) ≤ (88619769448702587274057294629 / 250000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1595392194677281 / 9095392194677281 : ℝ)| < 1) 22
  have heq : (1 + (1595392194677281 / 9095392194677281 : ℝ)) / (1 - (1595392194677281 / 9095392194677281 : ℝ)) = (5345392194677281 / 3750000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-2418109644444970888572699307321 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-604527411111242722143174826829 / 250000000000000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (5345392194677281 / 3750000000000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (223010677963354582122289003409 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (976432749488689 / 781250000000000 : ℝ) ∧ Real.log (976432749488689 / 781250000000000 : ℝ) ≤ (22301067796335458212228900341 / 100000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(195182749488689 / 1757682749488689 : ℝ)| < 1) 18
  have heq : (1 + (195182749488689 / 1757682749488689 : ℝ)) / (1 - (195182749488689 / 1757682749488689 : ℝ)) = (976432749488689 / 781250000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-1157254896489065645949583961701 / 250000000000000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-1157254896489065645949583961699 / 250000000000000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (976432749488689 / 781250000000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (691901362874011952221135742393 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (24968873950568899 / 12500000000000000 : ℝ) ∧ Real.log (24968873950568899 / 12500000000000000 : ℝ) ≤ (345950681437005976110567871197 / 500000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(12468873950568899 / 37468873950568899 : ℝ)| < 1) 36
  have heq : (1 + (12468873950568899 / 37468873950568899 : ℝ)) / (1 - (12468873950568899 / 37468873950568899 : ℝ)) = (24968873950568899 / 12500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-622908842966678598048189533 / 500000000000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-155727210741669649512047383 / 125000000000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (24968873950568899 / 12500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (172814440312318057740258878349 / 250000000000000000000000000000 : ℝ) ≤ Real.log (124764045564793603 / 62500000000000000 : ℝ) ∧ Real.log (124764045564793603 / 62500000000000000 : ℝ) ≤ (691257761249272230961035513397 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(62264045564793603 / 187264045564793603 : ℝ)| < 1) 36
  have heq : (1 + (62264045564793603 / 187264045564793603 : ℝ)) / (1 - (62264045564793603 / 187264045564793603 : ℝ)) = (124764045564793603 / 62500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-1889419310673078456196608063 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-1889419310673078456196608061 / 1000000000000000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (124764045564793603 / 62500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_three_raw :
    (50683138513520547747251639433 / 125000000000000000000000000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (81093021621632876395602623093 / 200000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 5 : ℝ)| < 1) 24
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = (3 / 2 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_three_bounds :
    (549306144334054845697622618461 / 500000000000000000000000000000 : ℝ) ≤ Real.log ((3 : ℝ)) ∧ Real.log ((3 : ℝ)) ≤ (274653072167027422848811309231 / 250000000000000000000000000000 : ℝ) := by
  have h := log_three_raw
  have ht := log_two_raw
  have heq : ((3 : ℝ)) = (3 / 2 : ℝ) * (2 : ℝ) ^ 1 := by norm_num []
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_bankArg_lower_raw :
    (194416050752364157863687943339 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((242920302744346345204491406293 / 200000000000000000000000000000 : ℝ)) ∧ Real.log ((242920302744346345204491406293 / 200000000000000000000000000000 : ℝ)) ≤ (9720802537618207893184397167 / 50000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(42920302744346345204491406293 / 442920302744346345204491406293 : ℝ)| < 1) 17
  have heq : (1 + (42920302744346345204491406293 / 442920302744346345204491406293 : ℝ)) / (1 - (42920302744346345204491406293 / 442920302744346345204491406293 : ℝ)) = ((242920302744346345204491406293 / 200000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (194416050752364157863687943339 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((242920302744346345204491406293 / 200000000000000000000000000000 : ℝ))) ∧ Real.log (((242920302744346345204491406293 / 200000000000000000000000000000 : ℝ))) ≤ (9720802537618207893184397167 / 50000000000000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (194416050752364157863687943359 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((121460151372173172602245703149 / 100000000000000000000000000000 : ℝ)) ∧ Real.log ((121460151372173172602245703149 / 100000000000000000000000000000 : ℝ)) ≤ (607550158601137993324024823 / 3125000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(21460151372173172602245703149 / 221460151372173172602245703149 : ℝ)| < 1) 17
  have heq : (1 + (21460151372173172602245703149 / 221460151372173172602245703149 : ℝ)) / (1 - (21460151372173172602245703149 / 221460151372173172602245703149 : ℝ)) = ((121460151372173172602245703149 / 100000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (194416050752364157863687943359 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((121460151372173172602245703149 / 100000000000000000000000000000 : ℝ))) ∧ Real.log (((121460151372173172602245703149 / 100000000000000000000000000000 : ℝ))) ≤ (607550158601137993324024823 / 3125000000000000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (194416050752364157863687943339 / 1000000000000000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (607550158601137993324024823 / 3125000000000000000000000000 : ℝ) := by
  have hp : (242920302744346345204491406293 / 200000000000000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (121460151372173172602245703149 / 100000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (242920302744346345204491406293 / 200000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (242920302744346345204491406293 / 200000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (36287947279811874651240928449 / 500000000000000000000000000000 : ℝ) ≤ Real.log ((268818602617827234525708763319 / 250000000000000000000000000000 : ℝ)) ∧ Real.log ((268818602617827234525708763319 / 250000000000000000000000000000 : ℝ)) ≤ (72575894559623749302481856899 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(18818602617827234525708763319 / 518818602617827234525708763319 : ℝ)| < 1) 12
  have heq : (1 + (18818602617827234525708763319 / 518818602617827234525708763319 : ℝ)) / (1 - (18818602617827234525708763319 / 518818602617827234525708763319 : ℝ)) = ((268818602617827234525708763319 / 250000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (36287947279811874651240928449 / 500000000000000000000000000000 : ℝ) ≤ Real.log (((268818602617827234525708763319 / 250000000000000000000000000000 : ℝ))) ∧ Real.log (((268818602617827234525708763319 / 250000000000000000000000000000 : ℝ))) ≤ (72575894559623749302481856899 / 1000000000000000000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (72575894559623749302481856919 / 1000000000000000000000000000000 : ℝ) ≤ Real.log ((537637205235654469051417526649 / 500000000000000000000000000000 : ℝ)) ∧ Real.log ((537637205235654469051417526649 / 500000000000000000000000000000 : ℝ)) ≤ (1814397363990593732562046423 / 25000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(37637205235654469051417526649 / 1037637205235654469051417526649 : ℝ)| < 1) 12
  have heq : (1 + (37637205235654469051417526649 / 1037637205235654469051417526649 : ℝ)) / (1 - (37637205235654469051417526649 / 1037637205235654469051417526649 : ℝ)) = ((537637205235654469051417526649 / 500000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (72575894559623749302481856919 / 1000000000000000000000000000000 : ℝ) ≤ Real.log (((537637205235654469051417526649 / 500000000000000000000000000000 : ℝ))) ∧ Real.log (((537637205235654469051417526649 / 500000000000000000000000000000 : ℝ))) ≤ (1814397363990593732562046423 / 25000000000000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (36287947279811874651240928449 / 500000000000000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (1814397363990593732562046423 / 25000000000000000000000000000 : ℝ) := by
  have hp : (268818602617827234525708763319 / 250000000000000000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (537637205235654469051417526649 / 500000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (268818602617827234525708763319 / 250000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (268818602617827234525708763319 / 250000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (15509833422439923469166450681 / 200000000000000000000000000000 : ℝ) ≤ Real.log ((216127072574509572859519855241 / 200000000000000000000000000000 : ℝ)) ∧ Real.log ((216127072574509572859519855241 / 200000000000000000000000000000 : ℝ)) ≤ (38774583556099808672916126703 / 500000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(16127072574509572859519855241 / 416127072574509572859519855241 : ℝ)| < 1) 12
  have heq : (1 + (16127072574509572859519855241 / 416127072574509572859519855241 : ℝ)) / (1 - (16127072574509572859519855241 / 416127072574509572859519855241 : ℝ)) = ((216127072574509572859519855241 / 200000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (15509833422439923469166450681 / 200000000000000000000000000000 : ℝ) ≤ Real.log (((216127072574509572859519855241 / 200000000000000000000000000000 : ℝ))) ∧ Real.log (((216127072574509572859519855241 / 200000000000000000000000000000 : ℝ))) ≤ (38774583556099808672916126703 / 500000000000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (38774583556099808672916126713 / 500000000000000000000000000000 : ℝ) ≤ Real.log ((1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ)) ∧ Real.log ((1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ)) ≤ (77549167112199617345832253427 / 1000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(80635362872547864297599276227 / 2080635362872547864297599276227 : ℝ)| < 1) 12
  have heq : (1 + (80635362872547864297599276227 / 2080635362872547864297599276227 : ℝ)) / (1 - (80635362872547864297599276227 / 2080635362872547864297599276227 : ℝ)) = ((1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (38774583556099808672916126713 / 500000000000000000000000000000 : ℝ) ≤ Real.log (((1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ))) ∧ Real.log (((1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ))) ≤ (77549167112199617345832253427 / 1000000000000000000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (15509833422439923469166450681 / 200000000000000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (77549167112199617345832253427 / 1000000000000000000000000000000 : ℝ) := by
  have hp : (216127072574509572859519855241 / 200000000000000000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (1080635362872547864297599276227 / 1000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (216127072574509572859519855241 / 200000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (216127072574509572859519855241 / 200000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (70569891664894010596399132453 / 125000000000000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (564559133319152084771193059627 / 1000000000000000000000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (354426991663370585396518357747 / 1000000000000000000000000000000 : ℝ) ≤ An ∧ An ≤ (1417707966653482341586073431 / 4000000000000000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (2843003653480429864838290481 / 20000000000000000000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (35537545668505373310478631013 / 250000000000000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (271027819603848176672133300747 / 500000000000000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (271027819603848176672133301037 / 500000000000000000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (48571597225555015194025431211 / 1000000000000000000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (48571597225555015194025431253 / 1000000000000000000000000000000 : ℝ) := by
  have hqueryArg1 := log_queryArg1_bounds
  have hqueryArg2 := log_queryArg2_bounds
  have hzRoot := log_zRoot_bounds
  norm_num [Qn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

theorem Hn_pos : 0 < Hn := by linarith [Hn_bounds.1]
theorem numerator_bounds :
    2 * Bn < targetExponent * Hn ∧
    2 * Hn - Gn + 2 * Qn < targetExponent * Hn ∧
    2 * An < targetExponent * Hn ∧
    Hn + Gn < targetExponent * Hn ∧
    2 * Hn - Gn < targetExponent * Hn := by
  obtain ⟨hH0, hH1⟩ := Hn_bounds
  obtain ⟨hA0, hA1⟩ := An_bounds
  obtain ⟨hG0, hG1⟩ := Gn_bounds
  obtain ⟨hB0, hB1⟩ := Bn_bounds
  obtain ⟨hQ0, hQ1⟩ := Qn_bounds
  norm_num [targetExponent] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

def proposedLedger : List ℝ :=
  [2 * Bn / Hn, (2 * Hn - Gn + 2 * Qn) / Hn,
   2 * An / Hn, (Hn + Gn) / Hn, (2 * Hn - Gn) / Hn, 1]
theorem proposed_ledger_lt_target : ∀ t ∈ proposedLedger, t < targetExponent := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := numerator_bounds
  intro t ht
  simp only [proposedLedger, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (div_lt_iff₀ Hn_pos).2 h1
  · exact (div_lt_iff₀ Hn_pos).2 h2
  · exact (div_lt_iff₀ Hn_pos).2 h3
  · exact (div_lt_iff₀ Hn_pos).2 h4
  · exact (div_lt_iff₀ Hn_pos).2 h5
  · norm_num [targetExponent]

theorem target_lt_record : targetExponent <
    (4800698571997281331 / 2500000000000000000 : ℝ) := by norm_num [targetExponent]
theorem target_lt_submitted : targetExponent < (96013971 / 50000000 : ℝ) := by norm_num [targetExponent]
#print axioms proposed_ledger_lt_target
#print axioms target_lt_record
end WeightedCacheParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
