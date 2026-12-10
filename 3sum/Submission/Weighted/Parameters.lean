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
def deficit : ℝ := (920539613164270061 / 68450000000000000000 : ℝ)
def yRoot : ℝ := (24968873950633053 / 25000000000000000 : ℝ)
def zRoot : ℝ := (124764045564898011 / 125000000000000000 : ℝ)
def cutSlope : ℝ := (41856797232118667909 / 150000000000000000 : ℝ)
def dropSlope : ℝ := (920539613164270061 / 50000000000000000 : ℝ)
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
    (86643397569993163677154015182272071 / 125000000000000000000000000000000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (693147180559945309417232121458176569 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 3 : ℝ)| < 1) 42
  have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

private theorem log_pi0_raw :
    (121240280495287452974396869038969441 / 250000000000000000000000000000000000 : ℝ) ≤ Real.log (243616779804761123 / 150000000000000000 : ℝ) ∧ Real.log (243616779804761123 / 150000000000000000 : ℝ) ≤ (96992224396229962379517495231175553 / 200000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(93616779804761123 / 393616779804761123 : ℝ)| < 1) 32
  have heq : (1 + (93616779804761123 / 393616779804761123 : ℝ)) / (1 - (93616779804761123 / 393616779804761123 : ℝ)) = (243616779804761123 / 150000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-41637211715759099503928929060459761 / 200000000000000000000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-208186058578795497519644645302298803 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (243616779804761123 / 150000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (119196809301659355786954215554012473 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (11898831362460169 / 9375000000000000 : ℝ) ∧ Real.log (11898831362460169 / 9375000000000000 : ℝ) ≤ (238393618603318711573908431108024947 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(2523831362460169 / 21273831362460169 : ℝ)| < 1) 22
  have heq : (1 + (2523831362460169 / 21273831362460169 : ℝ)) / (1 - (2523831362460169 / 21273831362460169 : ℝ)) = (11898831362460169 / 9375000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-1841047923076517216677787933266504761 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-1841047923076517216677787933266504757 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (11898831362460169 / 9375000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (125695157214303792820060423774858239 / 200000000000000000000000000000000000 : ℝ) ≤ Real.log (2929298248466067 / 1562500000000000 : ℝ) ∧ Real.log (2929298248466067 / 1562500000000000 : ℝ) ≤ (157118946517879741025075529718572799 / 250000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1366798248466067 / 4491798248466067 : ℝ)| < 1) 39
  have heq : (1 + (1366798248466067 / 4491798248466067 : ℝ)) / (1 - (1366798248466067 / 4491798248466067 : ℝ)) = (2929298248466067 / 1562500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-3530407297288152892403090609874768219 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-882601824322038223100772652468692053 / 250000000000000000000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (2929298248466067 / 1562500000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (589058969172811360137570410643258279 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (33792967597268441 / 18750000000000000 : ℝ) ∧ Real.log (33792967597268441 / 18750000000000000 : ℝ) ≤ (14726474229320284003439260266081457 / 25000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(15042967597268441 / 52542967597268441 : ℝ)| < 1) 37
  have heq : (1 + (15042967597268441 / 52542967597268441 : ℝ)) / (1 - (15042967597268441 / 52542967597268441 : ℝ)) = (33792967597268441 / 18750000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-10408821138713394927966171081491829 / 100000000000000000000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-6505513211695871829978856925932393 / 62500000000000000000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (33792967597268441 / 18750000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (44309884724351293637028647314482797 / 125000000000000000000000000000000000 : ℝ) ≤ Real.log (5345392194677281 / 3750000000000000 : ℝ) ∧ Real.log (5345392194677281 / 3750000000000000 : ℝ) ≤ (354479077794810349096229178515862377 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1595392194677281 / 9095392194677281 : ℝ)| < 1) 26
  have heq : (1 + (1595392194677281 / 9095392194677281 : ℝ)) / (1 - (1595392194677281 / 9095392194677281 : ℝ)) = (5345392194677281 / 3750000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-24181096444449708885726993073168439 / 10000000000000000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-483621928888994177714539861463368779 / 200000000000000000000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (5345392194677281 / 3750000000000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (111505338981677291061144501704971029 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (976432749488689 / 781250000000000 : ℝ) ∧ Real.log (976432749488689 / 781250000000000 : ℝ) ≤ (223010677963354582122289003409942059 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(195182749488689 / 1757682749488689 : ℝ)| < 1) 21
  have heq : (1 + (195182749488689 / 1757682749488689 : ℝ)) / (1 - (195182749488689 / 1757682749488689 : ℝ)) = (976432749488689 / 781250000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-185160783438250503351933433871891757 / 40000000000000000000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-4629019585956262583798335846797293917 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (976432749488689 / 781250000000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (138380272575316262236178390051824587 / 200000000000000000000000000000000000 : ℝ) ≤ Real.log (24968873950633053 / 12500000000000000 : ℝ) ∧ Real.log (24968873950633053 / 12500000000000000 : ℝ) ≤ (86487670359572663897611493782390367 / 125000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(12468873950633053 / 37468873950633053 : ℝ)| < 1) 42
  have heq : (1 + (12468873950633053 / 37468873950633053 : ℝ)) / (1 - (12468873950633053 / 37468873950633053 : ℝ)) = (24968873950633053 / 12500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-622908841681999118170085599526817 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-19465901302562472442815174985213 / 15625000000000000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (24968873950633053 / 12500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (691257761250109074616812403043458931 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (124764045564898011 / 62500000000000000 : ℝ) ∧ Real.log (124764045564898011 / 62500000000000000 : ℝ) ≤ (172814440312527268654203100760864733 / 250000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(62264045564898011 / 187264045564898011 : ℝ)| < 1) 42
  have heq : (1 + (62264045564898011 / 187264045564898011 : ℝ)) / (1 - (62264045564898011 / 187264045564898011 : ℝ)) = (124764045564898011 / 62500000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-944709654918117400209859207358819 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-472354827459058700104929603679409 / 250000000000000000000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (124764045564898011 / 62500000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_three_raw :
    (25341569256760273873625819716521821 / 62500000000000000000000000000000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (405465108108164381978013115464349137 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 5 : ℝ)| < 1) 29
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = (3 / 2 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_three_bounds :
    (137326536083513711424405654615315713 / 125000000000000000000000000000000000 : ℝ) ≤ Real.log ((3 : ℝ)) ∧ Real.log ((3 : ℝ)) ≤ (549306144334054845697622618461262853 / 500000000000000000000000000000000000 : ℝ) := by
  have h := log_three_raw
  have ht := log_two_raw
  have heq : ((3 : ℝ)) = (3 / 2 : ℝ) * (2 : ℝ) ^ 1 := by norm_num []
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_bankArg_lower_raw :
    (194416051469331736490586867642687731 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log ((121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ)) ∧ Real.log ((121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ)) ≤ (48604012867332934122646716910671933 / 250000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(21460151459256163262427158017516007 / 221460151459256163262427158017516007 : ℝ)| < 1) 20
  have heq : (1 + (21460151459256163262427158017516007 / 221460151459256163262427158017516007 : ℝ)) / (1 - (21460151459256163262427158017516007 / 221460151459256163262427158017516007 : ℝ)) = ((121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (194416051469331736490586867642687731 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (((121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ))) ∧ Real.log (((121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ))) ≤ (48604012867332934122646716910671933 / 250000000000000000000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (24302006433666467061323358455335969 / 125000000000000000000000000000000000 : ℝ) ≤ Real.log ((242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ)) ∧ Real.log ((242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ)) ≤ (194416051469331736490586867642687753 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(42920302918512326524854316035032019 / 442920302918512326524854316035032019 : ℝ)| < 1) 20
  have heq : (1 + (42920302918512326524854316035032019 / 442920302918512326524854316035032019 : ℝ)) / (1 - (42920302918512326524854316035032019 / 442920302918512326524854316035032019 : ℝ)) = ((242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (24302006433666467061323358455335969 / 125000000000000000000000000000000000 : ℝ) ≤ Real.log (((242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ))) ∧ Real.log (((242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ))) ≤ (194416051469331736490586867642687753 / 1000000000000000000000000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (194416051469331736490586867642687731 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (194416051469331736490586867642687753 / 1000000000000000000000000000000000000 : ℝ) := by
  have hp : (121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (242920302918512326524854316035032019 / 200000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (121460151459256163262427158017516007 / 100000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (36287947319912009505795217748683753 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log ((1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ)) ∧ Real.log ((1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ)) ≤ (72575894639824019011590435497367507 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274410557546235837394882975525911 / 2075274410557546235837394882975525911 : ℝ)| < 1) 14
  have heq : (1 + (75274410557546235837394882975525911 / 2075274410557546235837394882975525911 : ℝ)) / (1 - (75274410557546235837394882975525911 / 2075274410557546235837394882975525911 : ℝ)) = ((1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (36287947319912009505795217748683753 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (((1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ))) ∧ Real.log (((1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ))) ≤ (72575894639824019011590435497367507 / 1000000000000000000000000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (72575894639824019011590435497367527 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log ((537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ)) ∧ Real.log ((537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ)) ≤ (9071986829978002376448804437170941 / 125000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(37637205278773117918697441487762967 / 1037637205278773117918697441487762967 : ℝ)| < 1) 14
  have heq : (1 + (37637205278773117918697441487762967 / 1037637205278773117918697441487762967 : ℝ)) / (1 - (37637205278773117918697441487762967 / 1037637205278773117918697441487762967 : ℝ)) = ((537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (72575894639824019011590435497367527 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (((537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ))) ∧ Real.log (((537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ))) ≤ (9071986829978002376448804437170941 / 125000000000000000000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (36287947319912009505795217748683753 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (9071986829978002376448804437170941 / 125000000000000000000000000000000000 : ℝ) := by
  have hp : (1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (537637205278773117918697441487762967 / 500000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1075274410557546235837394882975525911 / 1000000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (38774583601897379868215016596618387 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log ((108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ)) ∧ Real.log ((108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ)) ≤ (3101966688151790389457201327729471 / 40000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(8063536297152881423675868633648203 / 208063536297152881423675868633648203 : ℝ)| < 1) 14
  have heq : (1 + (8063536297152881423675868633648203 / 208063536297152881423675868633648203 : ℝ)) / (1 - (8063536297152881423675868633648203 / 208063536297152881423675868633648203 : ℝ)) = ((108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (38774583601897379868215016596618387 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (((108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ))) ∧ Real.log (((108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ))) ≤ (3101966688151790389457201327729471 / 40000000000000000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (38774583601897379868215016596618397 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log ((270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ)) ∧ Real.log ((270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ)) ≤ (15509833440758951947286006638647359 / 200000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(20158840742882203559189671584120513 / 520158840742882203559189671584120513 : ℝ)| < 1) 14
  have heq : (1 + (20158840742882203559189671584120513 / 520158840742882203559189671584120513 : ℝ)) / (1 - (20158840742882203559189671584120513 / 520158840742882203559189671584120513 : ℝ)) = ((270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (38774583601897379868215016596618397 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (((270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ))) ∧ Real.log (((270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ))) ≤ (15509833440758951947286006638647359 / 200000000000000000000000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (38774583601897379868215016596618387 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (15509833440758951947286006638647359 / 200000000000000000000000000000000000 : ℝ) := by
  have hp : (108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (270158840742882203559189671584120513 / 250000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (108063536297152881423675868633648203 / 100000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (564559133319152084771193059624845941 / 1000000000000000000000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (70569891664894010596399132453105743 / 125000000000000000000000000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (354426991663370585396518357748173337 / 1000000000000000000000000000000000000 : ℝ) ≤ An ∧ An ≤ (17721349583168529269825917887408667 / 50000000000000000000000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (142150182674021493241914524050930909 / 1000000000000000000000000000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (14215018267402149324191452405093091 / 100000000000000000000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (542055639207696352535761463719623469 / 1000000000000000000000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (542055639207696352535761463719624051 / 1000000000000000000000000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (24285798612777507189738873724751267 / 500000000000000000000000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (3035724826597188398717359215593911 / 62500000000000000000000000000000000 : ℝ) := by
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
