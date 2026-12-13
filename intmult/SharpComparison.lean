/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpSpec

/-! Compare the proposed bound to the time guarantees stated with fixed epsilons. -/

namespace OAI.Computability.NearSquareRoot

open Asymptotics Filter IntegerMultiplication
open scoped Topology

/-- The fixed-exponent reference bound from the leaderboard statement.
A constant factor in this reference does not change the little-o comparison. -/
noncomputable def fixedExponentTime (ε : ℝ) (n : ℕ) : ℝ :=
  n * (1 + Real.log n) ^ (1 / 2 + ε)

theorem sharpTime_isLittleO_fixedExponent (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    sharpTime C =o[atTop] fixedExponentTime ε := by
  have ratioTendsto : Tendsto
      (fun n => C * (sharpPenalty (sharpLogWidth n) / sharpLogWidth n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (sharpPenalty_isLittleO.tendsto_div_nhds_zero.comp sharpLogWidth_tendsto).const_mul C
  have exponentTendsto : Tendsto
      (fun n => C * sharpPenalty (sharpLogWidth n) - ε * sharpLogWidth n) atTop atBot := by
    have lower : Tendsto (fun n => -(ε / 2) * sharpLogWidth n) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith : -(ε / 2) < 0)).mpr sharpLogWidth_tendsto
    refine tendsto_atBot_mono' atTop ?_ lower
    filter_upwards [ratioTendsto.eventually_lt_const (show (0 : ℝ) < ε / 2 by linarith),
      sharpLogWidth_tendsto.eventually_gt_atTop 0] with n hratio hwidth
    have h := (div_lt_iff₀ hwidth).mp (show
        C * sharpPenalty (sharpLogWidth n) / sharpLogWidth n < ε / 2 by
      simpa only [mul_div_assoc] using hratio)
    linarith
  have ratio : Tendsto
      (fun n => C * Real.exp (C * sharpPenalty (sharpLogWidth n) - ε * sharpLogWidth n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp exponentTendsto).const_mul C
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hzero
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 0 < 1 + Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      linarith
    exact ((mul_pos hn' (Real.rpow_pos_of_pos hb _)).ne' hzero).elim
  · apply ratio.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 0 < 1 + Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      linarith
    unfold sharpTime fixedExponentTime
    rw [Real.rpow_add hb, show (1 + Real.log (n : ℝ)) ^ ε =
      Real.exp (ε * sharpLogWidth n) by rw [Real.rpow_def_of_pos hb, sharpLogWidth, mul_comm ε]]
    rw [Real.exp_sub]
    field_simp [hn'.ne', (Real.rpow_pos_of_pos hb (1 / 2 : ℝ)).ne', (Real.exp_pos _).ne']

/-- The proposed exponent penalty is smaller even than a logarithmically
reduced linear penalty. This is stronger than the fixed-epsilon comparison. -/
theorem sharpPenalty_isLittleO_divLog :
    sharpPenalty =o[atTop] (fun x : ℝ => x / Real.log x) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [(Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with x hl hx hz
    exact ((div_pos hx hl).ne' hz).elim
  · have h := (isLittleO_log_rpow_rpow_atTop (4 / 3 : ℝ)
        (by norm_num : 0 < (1 / 6 : ℝ))).tendsto_div_nhds_zero
    apply h.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (0 : ℝ)] with x hl hx
    have hlog : Real.log x ^ (4 / 3 : ℝ) =
        Real.log x ^ (1 / 3 : ℝ) * Real.log x := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hl, Real.rpow_one]
    have hpow : x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = x := by
      rw [← Real.rpow_add hx, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
    change Real.log x ^ (4 / 3 : ℝ) / x ^ (1 / 6 : ℝ) =
      sharpPenalty x / (x / Real.log x)
    rw [hlog, sharpPenalty, div_div_eq_mul_div]
    conv_rhs =>
      arg 2
      rw [← hpow]
    field_simp [(Real.rpow_pos_of_pos hx (5 / 6 : ℝ)).ne',
      (Real.rpow_pos_of_pos hx (1 / 6 : ℝ)).ne']

private theorem divLog_tendsto_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  have hsmall := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : 0 < (1 / 2 : ℝ)))) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (0 : ℝ)] with x hsmall hl hx
  have hlog : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
    simpa [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hl,
      abs_of_pos (Real.rpow_pos_of_pos hx _)] using hsmall
  apply (le_div_iff₀ hl).mpr
  calc
    x ^ (1 / 2 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le _)
    _ = x := by rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one]

/-- A comparator between the adaptive target and explicit overheads
at least as large as the log-reduced linear penalty. -/
noncomputable def divLogExponentTime (D : ℝ) (n : ℕ) : ℝ :=
  n * (1 + Real.log n) ^ (1 / 2 : ℝ) *
    Real.exp (D * (sharpLogWidth n / Real.log (sharpLogWidth n)))

theorem sharpTime_isLittleO_divLogExponent (C : ℝ) {D : ℝ} (hD : 0 < D) :
    sharpTime C =o[atTop] divLogExponentTime D := by
  let p := fun n => sharpLogWidth n / Real.log (sharpLogWidth n)
  have hp : Tendsto p atTop atTop := divLog_tendsto_atTop.comp sharpLogWidth_tendsto
  have penaltyRatio : Tendsto (fun n => C * (sharpPenalty (sharpLogWidth n) / p n))
      atTop (𝓝 0) := by
    simpa only [p, Function.comp_def, mul_zero] using
      (sharpPenalty_isLittleO_divLog.tendsto_div_nhds_zero.comp sharpLogWidth_tendsto).const_mul C
  have exponents : Tendsto
      (fun n => C * sharpPenalty (sharpLogWidth n) - D * p n) atTop atBot := by
    have lower : Tendsto (fun n => -(D / 2) * p n) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith : -(D / 2) < 0)).mpr hp
    refine tendsto_atBot_mono' atTop ?_ lower
    filter_upwards [penaltyRatio.eventually_lt_const (show (0 : ℝ) < D / 2 by linarith),
      hp.eventually_gt_atTop 0] with n hratio hp
    have h := (div_lt_iff₀ hp).mp (show C * sharpPenalty (sharpLogWidth n) / p n < D / 2 by
      simpa only [mul_div_assoc] using hratio)
    linarith
  have ratio : Tendsto
      (fun n => C * Real.exp (C * sharpPenalty (sharpLogWidth n) - D * p n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp exponents).const_mul C
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hzero
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 0 < 1 + Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      linarith
    exact ((mul_pos (mul_pos hn' (Real.rpow_pos_of_pos hb _)) (Real.exp_pos _)).ne' hzero).elim
  · apply ratio.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 0 < 1 + Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      linarith
    dsimp [p, sharpTime, divLogExponentTime]
    rw [Real.exp_sub]
    field_simp [hn'.ne', (Real.rpow_pos_of_pos hb (1 / 2 : ℝ)).ne', (Real.exp_pos _).ne']

/-- Once the machine-level theorem holds, the same machine's worst-case
time is little-o of every fixed positive epsilon reference. -/
theorem SharpWorstCaseSpec.exists_machine_beats_fixedExponentBounds (h : SharpWorstCaseSpec) :
    ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
      (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
      (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
      Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
      (∀ ε : ℝ, 0 < ε → (fun n => (W n : ℝ)) =o[atTop] fixedExponentTime ε) ∧
      (∀ n : ℕ, 0 < n → IsGreatest
        (haltingTimes m
          (initialConfig start inp bit sep blank) n) (W n)) ∧
      ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
        let init := initialConfig start inp bit sep blank x y
        ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
          Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
          TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
          bitValue z =
            bitValue x * bitValue y ∧
          VisitsAtMost m init t (S * n) := by
  obtain ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, inj,
    distinct, sep_ne, ⟨C, hC, htime⟩, greatest, run⟩ := h
  refine ⟨A, Q, I, hA, hQ, hI, bit, sep, blank, inp, out, start, m, W, S, inj,
    distinct, sep_ne, ?_, greatest, run⟩
  intro ε hε
  refine (IsBigO.trans_isLittleO ?_ (sharpTime_isLittleO_fixedExponent C hε))
  apply IsBigO.of_bound 1
  filter_upwards [htime] with n hn
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hn.trans (le_abs_self _)

end OAI.Computability.NearSquareRoot

#print axioms OAI.Computability.NearSquareRoot.sharpPenalty_isLittleO_divLog
#print axioms OAI.Computability.NearSquareRoot.sharpTime_isLittleO_divLogExponent
#print axioms OAI.Computability.NearSquareRoot.sharpTime_isLittleO_fixedExponent
#print axioms OAI.Computability.NearSquareRoot.SharpWorstCaseSpec.exists_machine_beats_fixedExponentBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
