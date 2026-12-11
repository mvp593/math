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

def pi0 : ℝ := (81205593206678747 / 100000000000000000 : ℝ)
def pi1 : ℝ := (7932554263159689 / 50000000000000000 : ℝ)
def pi2 : ℝ := (4686877227203 / 160000000000000 : ℝ)
def alpha0 : ℝ := (270343740676517183 / 300000000000000000 : ℝ)
def alpha1 : ℝ := (13363480528240471 / 150000000000000000 : ℝ)
def alpha2 : ℝ := (4686877227203 / 480000000000000 : ℝ)
def deficit : ℝ := (2761618851624445787 / 205350000000000000000 : ℝ)
def yRoot : ℝ := (12484436975347777 / 12500000000000000 : ℝ)
def zRoot : ℝ := (7797752847812417 / 7812500000000000 : ℝ)
def cutSlope : ℝ := (20928398692275051593 / 75000000000000000 : ℝ)
def dropSlope : ℝ := (2761618851624445787 / 150000000000000000 : ℝ)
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
    (4849611212228897190662291350188191 / 10000000000000000000000000000000000 : ℝ) ≤ Real.log (81205593206678747 / 50000000000000000 : ℝ) ∧ Real.log (81205593206678747 / 50000000000000000 : ℝ) ≤ (484961121222889719066229135018819101 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(31205593206678747 / 131205593206678747 : ℝ)| < 1) 32
  have heq : (1 + (31205593206678747 / 131205593206678747 : ℝ)) / (1 - (31205593206678747 / 131205593206678747 : ℝ)) = (81205593206678747 / 50000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi0_bounds :
    (-208186059337055590351002986439357469 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (pi0) ∧ Real.log (pi0) ≤ (-208186059337055590351002986439357467 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_pi0_raw
  have ht := log_two_raw
  have heq : (pi0) = (81205593206678747 / 50000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [pi0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi1_raw :
    (119196810658068379199736993262246719 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (7932554263159689 / 6250000000000000 : ℝ) ∧ Real.log (7932554263159689 / 6250000000000000 : ℝ) ≤ (238393621316136758399473986524493439 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1682554263159689 / 14182554263159689 : ℝ)| < 1) 22
  have heq : (1 + (1682554263159689 / 14182554263159689 : ℝ)) / (1 - (1682554263159689 / 14182554263159689 : ℝ)) = (7932554263159689 / 6250000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi1_bounds :
    (-1841047920363699169852222377850036269 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (pi1) ∧ Real.log (pi1) ≤ (-368209584072739833970444475570007253 / 200000000000000000000000000000000000 : ℝ) := by
  have h := log_pi1_raw
  have ht := log_two_raw
  have heq : (pi1) = (7932554263159689 / 6250000000000000 : ℝ) / (2 : ℝ) ^ 3 := by norm_num [pi1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_pi2_raw :
    (628475792399248805560290350581977783 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (4686877227203 / 2500000000000 : ℝ) ∧ Real.log (4686877227203 / 2500000000000 : ℝ) ≤ (78559474049906100695036293822747223 / 125000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(2186877227203 / 7186877227203 : ℝ)| < 1) 39
  have heq : (1 + (2186877227203 / 7186877227203 : ℝ)) / (1 - (2186877227203 / 7186877227203 : ℝ)) = (4686877227203 / 2500000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_pi2_bounds :
    (-3530407290960423050943102378167081631 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (pi2) ∧ Real.log (pi2) ≤ (-441300911370052881367887797270885203 / 125000000000000000000000000000000000 : ℝ) := by
  have h := log_pi2_raw
  have ht := log_two_raw
  have heq : (pi2) = (4686877227203 / 2500000000000 : ℝ) / (2 : ℝ) ^ 6 := by norm_num [pi2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha0_raw :
    (589058968796881276731260033587833561 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (270343740676517183 / 150000000000000000 : ℝ) ∧ Real.log (270343740676517183 / 150000000000000000 : ℝ) ≤ (294529484398440638365630016793916781 / 500000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(120343740676517183 / 420343740676517183 : ℝ)| < 1) 37
  have heq : (1 + (120343740676517183 / 420343740676517183 : ℝ)) / (1 - (120343740676517183 / 420343740676517183 : ℝ)) = (270343740676517183 / 150000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha0_bounds :
    (-3252756617595751021436627745948219 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log (alpha0) ∧ Real.log (alpha0) ≤ (-52044105881532016342986043935171503 / 500000000000000000000000000000000000 : ℝ) := by
  have h := log_alpha0_raw
  have ht := log_two_raw
  have heq : (alpha0) = (270343740676517183 / 150000000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [alpha0]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha1_raw :
    (354479080903825884142319048595980383 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (13363480528240471 / 9375000000000000 : ℝ) ∧ Real.log (13363480528240471 / 9375000000000000 : ℝ) ≤ (11077471278244558879447470268624387 / 31250000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(3988480528240471 / 22738480528240471 : ℝ)| < 1) 26
  have heq : (1 + (3988480528240471 / 22738480528240471 : ℝ)) / (1 - (3988480528240471 / 22738480528240471 : ℝ)) = (13363480528240471 / 9375000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha1_bounds :
    (-2418109641335955353526609437236725893 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (alpha1) ∧ Real.log (alpha1) ≤ (-18891481572937151199426636228411921 / 7812500000000000000000000000000000 : ℝ) := by
  have h := log_alpha1_raw
  have ht := log_two_raw
  have heq : (alpha1) = (13363480528240471 / 9375000000000000 : ℝ) / (2 : ℝ) ^ 4 := by norm_num [alpha1]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_alpha2_raw :
    (111505342145542211791138617558814323 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (4686877227203 / 3750000000000 : ℝ) ∧ Real.log (4686877227203 / 3750000000000 : ℝ) ≤ (223010684291084423582277235117628647 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(936877227203 / 8436877227203 : ℝ)| < 1) 21
  have heq : (1 + (936877227203 / 8436877227203 : ℝ)) / (1 - (936877227203 / 8436877227203 : ℝ)) = (4686877227203 / 3750000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_alpha2_bounds :
    (-4629019579628532742338347615089607337 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (alpha2) ∧ Real.log (alpha2) ≤ (-4629019579628532742338347615089607329 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_alpha2_raw
  have ht := log_two_raw
  have heq : (alpha2) = (4686877227203 / 3750000000000 : ℝ) / (2 : ℝ) ^ 7 := by norm_num [alpha2]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_yRoot_raw :
    (691901362879084467715844025835313807 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (12484436975347777 / 6250000000000000 : ℝ) ∧ Real.log (12484436975347777 / 6250000000000000 : ℝ) ≤ (43243835179942779232240251614707113 / 62500000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(6234436975347777 / 18734436975347777 : ℝ)| < 1) 42
  have heq : (1 + (6234436975347777 / 18734436975347777 : ℝ)) / (1 - (6234436975347777 / 18734436975347777 : ℝ)) = (12484436975347777 / 6250000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_yRoot_bounds :
    (-622908840430420850694047811431381 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (yRoot) ∧ Real.log (yRoot) ≤ (-31145442021521042534702390571569 / 25000000000000000000000000000000000 : ℝ) := by
  have h := log_yRoot_raw
  have ht := log_two_raw
  have heq : (yRoot) = (12484436975347777 / 6250000000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [yRoot]
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]

private theorem log_zRoot_raw :
    (345628880625457942790907965084369819 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (7797752847812417 / 3906250000000000 : ℝ) ∧ Real.log (7797752847812417 / 3906250000000000 : ℝ) ≤ (691257761250915885581815930168739639 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(3891502847812417 / 11704002847812417 : ℝ)| < 1) 42
  have heq : (1 + (3891502847812417 / 11704002847812417 : ℝ)) / (1 - (3891502847812417 / 11704002847812417 : ℝ)) = (7797752847812417 / 3906250000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_zRoot_bounds :
    (-1889419309029423835416191289436931 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (zRoot) ∧ Real.log (zRoot) ≤ (-1889419309029423835416191289436929 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := log_zRoot_raw
  have ht := log_two_raw
  have heq : (zRoot) = (7797752847812417 / 3906250000000000 : ℝ) / (2 : ℝ) ^ 1 := by norm_num [zRoot]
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
    (97208026083912920627036097143144323 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log ((1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ)) ∧ Real.log ((1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ)) ≤ (194416052167825841254072194286288647 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(214601515440953630500274681418300121 / 2214601515440953630500274681418300121 : ℝ)| < 1) 20
  have heq : (1 + (214601515440953630500274681418300121 / 2214601515440953630500274681418300121 : ℝ)) / (1 - (214601515440953630500274681418300121 / 2214601515440953630500274681418300121 : ℝ)) = ((1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_lower_bounds :
    (97208026083912920627036097143144323 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (((1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ))) ∧ Real.log (((1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ))) ≤ (194416052167825841254072194286288647 / 1000000000000000000000000000000000000 : ℝ) := log_bankArg_lower_raw

private theorem log_bankArg_upper_raw :
    (97208026083912920627036097143144333 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log ((607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ)) ∧ Real.log ((607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ)) ≤ (194416052167825841254072194286288667 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(107300757720476815250137340709150073 / 1107300757720476815250137340709150073 : ℝ)| < 1) 20
  have heq : (1 + (107300757720476815250137340709150073 / 1107300757720476815250137340709150073 : ℝ)) / (1 - (107300757720476815250137340709150073 / 1107300757720476815250137340709150073 : ℝ)) = ((607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_bankArg_upper_bounds :
    (97208026083912920627036097143144333 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log (((607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ))) ∧ Real.log (((607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ))) ≤ (194416052167825841254072194286288667 / 1000000000000000000000000000000000000 : ℝ) := log_bankArg_upper_raw

theorem log_bankArg_bounds :
    (97208026083912920627036097143144323 / 500000000000000000000000000000000000 : ℝ) ≤ Real.log bankArg ∧ Real.log bankArg ≤ (194416052167825841254072194286288667 / 1000000000000000000000000000000000000 : ℝ) := by
  have hp : (1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ) ≤ bankArg ∧ bankArg ≤ (607300757720476815250137340709150073 / 500000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [bankArg, yRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1214601515440953630500274681418300121 / 1000000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_bankArg_lower_bounds).1.trans hl, hu.trans (log_bankArg_upper_bounds).2⟩

private theorem log_queryArg1_lower_raw :
    (2267996709910814285839885417797419 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log ((1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ)) ∧ Real.log ((1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ)) ≤ (72575894717146057146876333369517409 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274410640688644819636908559877109 / 2075274410640688644819636908559877109 : ℝ)| < 1) 14
  have heq : (1 + (75274410640688644819636908559877109 / 2075274410640688644819636908559877109 : ℝ)) / (1 - (75274410640688644819636908559877109 / 2075274410640688644819636908559877109 : ℝ)) = ((1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_lower_bounds :
    (2267996709910814285839885417797419 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log (((1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ))) ∧ Real.log (((1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ))) ≤ (72575894717146057146876333369517409 / 1000000000000000000000000000000000000 : ℝ) := log_queryArg1_lower_raw

private theorem log_queryArg1_upper_raw :
    (72575894717146057146876333369517429 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log ((1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ)) ∧ Real.log ((1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ)) ≤ (7257589471714605714687633336951743 / 100000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(75274410640688644819636908559877131 / 2075274410640688644819636908559877131 : ℝ)| < 1) 14
  have heq : (1 + (75274410640688644819636908559877131 / 2075274410640688644819636908559877131 : ℝ)) / (1 - (75274410640688644819636908559877131 / 2075274410640688644819636908559877131 : ℝ)) = ((1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg1_upper_bounds :
    (72575894717146057146876333369517429 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (((1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ))) ∧ Real.log (((1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ))) ≤ (7257589471714605714687633336951743 / 100000000000000000000000000000000000 : ℝ) := log_queryArg1_upper_raw

theorem log_queryArg1_bounds :
    (2267996709910814285839885417797419 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (7257589471714605714687633336951743 / 100000000000000000000000000000000000 : ℝ) := by
  have hp : (1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ) ≤ queryArg1 ∧ queryArg1 ≤ (1075274410640688644819636908559877131 / 1000000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg1, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1075274410640688644819636908559877109 / 1000000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg1_lower_bounds).1.trans hl, hu.trans (log_queryArg1_upper_bounds).2⟩

private theorem log_queryArg2_lower_raw :
    (2423411477878210336387408821657609 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log ((1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ)) ∧ Real.log ((1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ)) ≤ (77549167292102730764397082293043489 / 1000000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(80635363066957530566058667103338239 / 2080635363066957530566058667103338239 : ℝ)| < 1) 14
  have heq : (1 + (80635363066957530566058667103338239 / 2080635363066957530566058667103338239 : ℝ)) / (1 - (80635363066957530566058667103338239 / 2080635363066957530566058667103338239 : ℝ)) = ((1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_lower_bounds :
    (2423411477878210336387408821657609 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log (((1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ))) ∧ Real.log (((1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ))) ≤ (77549167292102730764397082293043489 / 1000000000000000000000000000000000000 : ℝ) := log_queryArg2_lower_raw

private theorem log_queryArg2_upper_raw :
    (77549167292102730764397082293043509 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log ((540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ)) ∧ Real.log ((540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ)) ≤ (7754916729210273076439708229304351 / 100000000000000000000000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(40317681533478765283029333551669131 / 1040317681533478765283029333551669131 : ℝ)| < 1) 14
  have heq : (1 + (40317681533478765283029333551669131 / 1040317681533478765283029333551669131 : ℝ)) / (1 - (40317681533478765283029333551669131 / 1040317681533478765283029333551669131 : ℝ)) = ((540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ)) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem log_queryArg2_upper_bounds :
    (77549167292102730764397082293043509 / 1000000000000000000000000000000000000 : ℝ) ≤ Real.log (((540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ))) ∧ Real.log (((540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ))) ≤ (7754916729210273076439708229304351 / 100000000000000000000000000000000000 : ℝ) := log_queryArg2_upper_raw

theorem log_queryArg2_bounds :
    (2423411477878210336387408821657609 / 31250000000000000000000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (7754916729210273076439708229304351 / 100000000000000000000000000000000000 : ℝ) := by
  have hp : (1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ) ≤ queryArg2 ∧ queryArg2 ≤ (540317681533478765283029333551669131 / 500000000000000000000000000000000000 : ℝ) := by
    constructor <;> norm_num [queryArg2, zRoot]
  have hl := Real.log_le_log (by norm_num : 0 < (1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ)) hp.1
  have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num : 0 < (1080635363066957530566058667103338239 / 1000000000000000000000000000000000000 : ℝ)) hp.1) hp.2
  exact ⟨(log_queryArg2_lower_bounds).1.trans hl, hu.trans (log_queryArg2_upper_bounds).2⟩

def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
theorem Hn_bounds : (141139783659430636051712854918010413 / 250000000000000000000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (112911826927544508841370283934408331 / 200000000000000000000000000000000000 : ℝ) := by
  have hpi0 := log_pi0_bounds
  have hpi1 := log_pi1_bounds
  have hpi2 := log_pi2_bounds
  norm_num [Hn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
theorem An_bounds : (70885398516777982781495710023741481 / 200000000000000000000000000000000000 : ℝ) ≤ An ∧ An ≤ (22151687036493119619217409382419213 / 62500000000000000000000000000000000 : ℝ) := by
  have halpha0 := log_alpha0_bounds
  have halpha1 := log_alpha1_bounds
  have halpha2 := log_alpha2_bounds
  norm_num [An, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
theorem Gn_bounds : (8884386448498926936233225640454229 / 62500000000000000000000000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (28430036635196566195946322049453533 / 200000000000000000000000000000000000 : ℝ) := by
  have htwo := log_two_raw
  have hthree := log_three_bounds
  norm_num [Gn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
theorem Bn_bounds : (108411128094741640344302479228403163 / 200000000000000000000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (108411128094741640344302479228403279 / 200000000000000000000000000000000000 : ℝ) := by
  have hbankArg := log_bankArg_bounds
  have hyRoot := log_yRoot_bounds
  norm_num [Bn, pi0, pi1, pi2, alpha0, alpha1, alpha2, cutSlope, dropSlope] at *
  constructor <;> linarith

def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Qn_bounds : (24285798711988536502016261605291087 / 500000000000000000000000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (6071449677997134125504065401322777 / 125000000000000000000000000000000000 : ℝ) := by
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
