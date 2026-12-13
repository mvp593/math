/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitPredictor
import AdaptiveWalshMomentEventual

/-! # The actual predictor fits a linear number of extra bits -/
namespace AdaptiveTape

private theorem predictor_linear_le_pow (e : ℕ) (he : 8 ≤ e) :
    62 * (e + 1) + 12 ≤ 2 ^ (e + 2) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : 8 ≤ e
    · have h₀ := ih h
      have h₁ : 62 * (e + 1 + 1) + 12 ≤ 2 * (62 * (e + 1) + 12) := by omega
      rw [show e + 1 + 2 = (e + 2) + 1 by omega, pow_succ]
      exact h₁.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 h₀)
    · have : e = 7 := by omega
      subst e
      decide

theorem walshPredictorBits_le_of_clog (k : ℕ) (hk : 256 ≤ Nat.clog 2 (2 + k)) :
    walshPredictorBits k ≤ k := by
  let x := Nat.clog 2 (2 + k)
  let v := Nat.clog 2 x
  let e := walshQueryExponent k
  have h8 : 8 ≤ v := by
    by_contra! h
    have hle := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mp
      (show Nat.clog 2 x ≤ 7 by change v ≤ 7; omega)
    change 256 ≤ x at hk
    norm_num at hle
    omega
  have hdef : e = 2 ^ (2 * v / 5) := rfl
  have he8 : 8 ≤ e := by
    rw [hdef, show 8 = (2 : ℕ)^3 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hfour : 4 * e < x := by
    have hx : 1 < x := by change 256 ≤ x at hk; omega
    calc
      4 * e = 2 ^ (2 * v / 5 + 2) := by rw [hdef, pow_add]; omega
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < x := Nat.pow_pred_clog_lt_self (by decide) hx
  have hq : walshQueryCount k ≤ 2 ^ (e + 1) := by
    change 1 + 2 ^ e ≤ _
    rw [pow_succ]
    have : 0 < (2 : ℕ)^e := by positivity
    omega
  have hm : walshShiftMoment k = 6 * (e + 1) := by
    unfold walshShiftMoment walshShiftDegree
    rw [walshQueryCount_clog]
  have hr : walshWindowRadius k ≤ walshQueryCount k * (6 * (e + 1)) + 1 := by
    unfold walshWindowRadius
    rw [hm]
    exact Nat.succ_le_succ (Nat.sqrt_le_self _)
  have hb : walshPredictorBits k ≤ walshQueryCount k * (62 * (e + 1) + 12) := by
    have hp : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
    have hone : 12 ≤ walshQueryCount k * 12 := by omega
    unfold walshPredictorBits walshWindowDegree
    nlinarith
  have hbound : walshPredictorBits k ≤ 2 ^ (2 * e + 3) := by
    calc
      walshPredictorBits k ≤ walshQueryCount k * (62 * (e + 1) + 12) := hb
      _ ≤ 2 ^ (e + 1) * 2 ^ (e + 2) := Nat.mul_le_mul hq (predictor_linear_le_pow e he8)
      _ = 2 ^ (2 * e + 3) := by rw [← pow_add]; congr 1; omega
  have hcut : 2 ^ (2 * e + 4) < 2 + k :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 2 * e + 4 ≤ x - 1 by omega)).trans_lt
      (Nat.pow_pred_clog_lt_self (by decide) (by omega))
  rw [show 2 * e + 4 = (2 * e + 3) + 1 by omega, pow_succ] at hcut
  have : 0 < (2 : ℕ)^(2 * e + 3) := by positivity
  omega

theorem eventually_walshPredictorBits_le :
    ∀ᶠ k : ℕ in Filter.atTop, walshPredictorBits k ≤ k := by
  filter_upwards [eventually_clog_ge 256] with k hk
  exact walshPredictorBits_le_of_clog k hk

#print axioms walshPredictorBits_le_of_clog
#print axioms eventually_walshPredictorBits_le
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
