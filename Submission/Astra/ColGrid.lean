/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColKnots
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed Real

theorem grid_le {i : ℤ} (hl : -256 ≤ i) (hu : i ≤ 256) :
    (i:ℝ)/256 * log (i/256) ≤ grid i / (1000000:ℝ) := by
  have h := knots (i+256).toNat (by omega)
  rw [show (((i+256).toNat:ℤ)-256) = i by omega] at h
  simp only [knotCheck] at h
  split_ifs at h with hi
  · have hp : (0:ℝ) ≤ grid i := by exact_mod_cast of_decide_eq_true h
    rw [hi] at hp ⊢
    norm_num
    exact div_nonneg hp (by norm_num)
  split at h
  · contradiction
  rename_i v e he
  have hb := (LogEval.logQ_spec he).2
  simp only [LogEval.Enc] at hb
  have hc := Rat.cast_le (K := ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at hc hb
  rw [Real.log_abs] at hb
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg ((i:ℝ)/256))
  rw [← abs_mul] at hm
  linarith only [hc, (le_abs_self _).trans hm]

theorem exp_loc : 94/256 ≤ exp (-1) ∧ exp (-1) ≤ 368/1000 := by
  rw [exp_neg, ← one_div]
  constructor
  · rw [le_div_iff₀ (exp_pos _)]
    linarith only [exp_one_lt_d9]
  · rw [div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]

theorem neg_peak {y : ℝ} (hy : y ≤ 0) : y * log y ≤ 368/1000 := by
  have h : exp (-1) * log (exp (-1)) ≤ (-y) * log (-y) := by
    rcases le_total (-y) (exp (-1)) with ht|ht
    · exact mul_log_strictAntiOn.antitoneOn ⟨by linarith, ht⟩ ⟨(exp_pos _).le, le_rfl⟩ ht
    · exact mul_log_strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht
  rw [log_neg_eq_log, log_exp] at h
  linarith [exp_loc.2]

/-- On the negative half, the maximum is at -1/e or at an endpoint.
On the positive half, only the endpoints can maximize. -/
theorem peak_up {a b : ℤ} (ha : -256 ≤ a) (hb : b ≤ 256) {y : ℝ}
    (hl : (a:ℝ)/256 ≤ y) (hu : y ≤ (b:ℝ)/256) : y * log y ≤ peak a b / (1000000:ℝ) := by
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b by linarith)
  have h₁ : (a:ℝ)/256 * log (a/256) ≤ peak a b / (1000000:ℝ) := by
    refine (grid_le ha (hab.trans hb)).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast (show grid a ≤ peak a b by unfold peak; split_ifs <;> simp)
  have h₂ : (b:ℝ)/256 * log (b/256) ≤ peak a b / (1000000:ℝ) := by
    refine (grid_le (ha.trans hab) hb).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast (show grid b ≤ peak a b by unfold peak; split_ifs <;> simp)
  rcases le_total y 0 with hy|hy
  · by_cases h : a ≤ -95 ∧ -94 ≤ b
    · have h3 : 368000 ≤ peak a b := by unfold peak; simp [h]
      have h4 : (368000:ℝ) ≤ peak a b := by exact_mod_cast h3
      linarith [neg_peak hy]
    rcases le_or_gt (-94) a with h'|h'
    · have ha' : (-94:ℝ) ≤ a := by exact_mod_cast h'
      have ht : -(a:ℝ)/256 ≤ exp (-1) := by linarith [exp_loc.1]
      have hm : (-(a/256:ℝ)) * log (-(a/256:ℝ)) ≤ -y * log (-y) :=
        mul_log_strictAntiOn.antitoneOn ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      rw [log_neg_eq_log, log_neg_eq_log] at hm
      linarith
    · have hb' : (b:ℝ) ≤ -95 := by exact_mod_cast (show b ≤ -95 by omega)
      have ht : exp (-1) ≤ -(b/256:ℝ) := by linarith [exp_loc.2]
      have hm : (-(b/256:ℝ)) * log (-(b/256:ℝ)) ≤ -y * log (-y) :=
        mul_log_strictMonoOn.monotoneOn ht (show exp (-1) ≤ -y by linarith) (by linarith)
      rw [log_neg_eq_log, log_neg_eq_log] at hm
      linarith
  · rcases le_total (exp (-1)) y with ht|ht
    · exact (mul_log_strictMonoOn.monotoneOn ht (ht.trans hu) hu).trans h₂
    by_cases h : 0 ≤ (a:ℝ)/256
    · exact (mul_log_strictAntiOn.antitoneOn ⟨h,hl.trans ht⟩ ⟨hy,ht⟩ hl).trans h₁
    · have ha' : (-256:ℝ) ≤ a := by exact_mod_cast ha
      have hneg : log ((a:ℝ)/256) ≤ 0 := by
        rw [← log_abs]
        apply Real.log_nonpos (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith
      have hpos := mul_nonneg_of_nonpos_of_nonpos (not_le.mp h).le hneg
      have hyl := Real.log_nonpos hy (by linarith [exp_loc.2])
      exact (mul_nonpos_of_nonneg_of_nonpos hy hyl).trans (hpos.trans h₁)

#print axioms peak_up
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
