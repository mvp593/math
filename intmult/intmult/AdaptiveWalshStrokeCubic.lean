/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePrecision
import AdaptiveWalshWidthBudget

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open Filter OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot.FixedPoint
noncomputable section
set_option maxHeartbeats 520000

theorem small_axes (k : ℕ) : walshShiftCount k ≤ walshBatchWidth k ∧
    walshRepairChecks k ≤ walshBatchWidth k ∧ walshQueryCount k ≤ walshBatchWidth k ∧
    walshShiftDegree k ≤ walshBatchWidth k ∧ walshWindowDegree k ≤ 16 * walshBatchWidth k := by
  let w := walshBatchWidth k
  have hr : walshShiftCount k ≤ w := Nat.le_mul_of_pos_right _ (by positivity)
  have hs : walshRepairChecks k ≤ w := (Nat.div_le_self ..).trans hr
  have hd : walshShiftDegree k ≤ walshQueryCount k := by
    rw [walshShiftDegree,walshQueryCount_clog,walshQueryCount]
    have := Nat.lt_two_pow_self (n := walshQueryExponent k); omega
  have hq : walshQueryCount k ≤ w := by
    refine le_trans ?_ hr
    have h : walshQueryCount k ≤ 2 ^ walshShiftDegree k := Nat.le_pow_clog (by decide) _
    exact le_trans (b := (2^walshShiftDegree k)^1) (by simpa using h)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (walshShiftMoment_pos k))
  refine ⟨hr,hs,hq,hd.trans hq,?_⟩
  have hx : walshQueryCount k * walshShiftMoment k ≤ (3*w)^2 := by
    refine (Nat.mul_le_mul hq (Nat.mul_le_mul_left 6 (hd.trans hq))).trans ?_
    nlinarith
  have hv := Nat.sqrt_le_sqrt hx
  rw [pow_two,Nat.sqrt_eq] at hv
  have hw : 0 < w := walshBatchWidth_pos k
  change 4 * (Nat.sqrt (walshQueryCount k * walshShiftMoment k) + 1) ≤ 16*w
  omega

theorem precision_cube (k : ℕ) : precision k ≤ 400*walshBatchWidth k^3 := by
  let w := walshBatchWidth k
  obtain ⟨hr,hs,hq,hd,hg⟩ := small_axes k
  have hw : 0 < w := walshBatchWidth_pos k
  have h1 : w ≤ w^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hw
  have h2 : w^2 ≤ w^3 := Nat.pow_le_pow_right hw (by decide)
  have h3 : walshShiftCount k ^ 2 * walshRepairChecks k ≤ w^3 := by
    rw [pow_succ w]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hs
  have h4 : walshWindowDegree k ^ 2 ≤ 256*w^2 := by
    simpa only [mul_pow,show (16:ℕ)^2 = 256 from rfl] using Nat.pow_le_pow_left hg 2
  have h5 : liftBits k ≤ 6*w^3+1 := by
    unfold liftBits
    rw [pow_succ w,← Nat.mul_assoc]; gcongr
  have h6 : columnBits k ≤ w^2+w := by
    rw [columnBits,pow_two,← Nat.succ_mul]; exact Nat.mul_le_mul (Nat.succ_le_succ hr) hs
  have h7 : walshPredictorBits k ≤ 51*w := by
    unfold walshPredictorBits
    unfold walshWindowDegree at hg ⊢
    unfold w at *; omega
  dsimp only [precision,denBits,weightBits]
  unfold w at *; omega

theorem poly_fits {I : Type} (k : I → ℕ) {f : I → ℕ}
    (h : Dom (fun i => walshBatchWidth (k i)) f) :
    ∃ n, ∀ i, n ≤ k i → f i ≤ k i := by
  obtain ⟨d,C,h⟩ := h
  obtain ⟨n,hn⟩ := eventually_atTop.mp (walshBatchWidth_pow_fits d)
  refine ⟨max n (2^(C*2^d)),fun i hi => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hi
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  refine (h i).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (show walshBatchWidth (k i)+1 ≤ 2*walshBatchWidth (k i) by have := walshBatchWidth_pos (k i); omega) d)).trans ?_)
  rw [mul_pow,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (hh.trans (Nat.le_succ _))).trans ((hn _ ha).trans (Nat.div_le_self ..))

theorem eventually_short : ∀ᶠ k : ℕ in atTop, precision k ≤ k ∧
    ∀ j : Check k, liftFactor j = 2 ^ walshScaledScale k j.val := by
  obtain ⟨n,hn⟩ := poly_fits id (f := precision)
    (((Dom.const _ 400).mul ((Dom.base _).pow 3)).mono precision_cube)
  filter_upwards [eventually_ge_atTop n] with k hk
  have hp : precision k ≤ k := hn k hk
  refine ⟨hp,fun j => ?_⟩
  have h : walshScaledScale k j.val ≤ liftBits k := Nat.add_le_add_right (Nat.mul_le_mul_left _ j.isLt) _
  unfold liftFactor
  rw [min_eq_right (by unfold precision at hp; unfold fractionBits; omega)]

#print axioms precision_cube
#print axioms poly_fits
#print axioms eventually_short
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
