/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSharperLedger
import AdaptivePositionTableBudget
import OAI.Computability.NearSquareRoot.Asymptotic

/-! Bounds for the rounded rectangle factor and the complete native
position-table pass. -/

namespace AdaptiveTape.PositionSharpRate

open Filter Asymptotics
open OAI.Computability.NearSquareRoot Controlled

noncomputable section

def penalty (k : ℕ) : ℝ := adaptiveSharpTargetPenalty (Real.log (2 + k))

def rectangle (C : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 + k) * Real.exp (C * penalty k)

def opcode (C : ℝ) (k : ℕ) : ℕ := ⌈rectangle C k⌉₊

def table (C : ℝ) (k : ℕ) : ℕ := (1 + Nat.clog 2 (k + 1)) * opcode C k

theorem penalty_nonneg (k : ℕ) : 0 ≤ penalty k := by
  have log : 0 ≤ Real.log (2 + (k : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact mul_nonneg (Real.rpow_nonneg log _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

theorem rectangle_one {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 1 ≤ rectangle C k := by
  have root : 1 ≤ Real.sqrt (2 + (k : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact one_le_mul_of_one_le_of_one_le root (Real.one_le_exp (mul_nonneg hC (penalty_nonneg k)))

theorem opcode_positive {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 1 ≤ opcode C k := by
  have one : (1 : ℝ) ≤ (opcode C k : ℝ) := (rectangle_one hC k).trans (Nat.le_ceil _)
  exact_mod_cast one

theorem opcode_mono {C : ℝ} (hC : 0 ≤ C) : Monotone (opcode C) := by
  intro h k hk
  let a := Real.log (2 + (h : ℝ))
  let b := Real.log (2 + (k : ℝ))
  have ah : 0 ≤ a := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have hw : (2 : ℝ) + h ≤ 2 + k := by gcongr
  have ab : a ≤ b := Real.log_le_log (by positivity) hw
  have xa : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have xb : Real.log (2 + a) ≤ Real.log (2 + b) := Real.log_le_log (by linarith) (by linarith)
  have pen : penalty h ≤ penalty k :=
    mul_le_mul (Real.rpow_le_rpow ah ab (by norm_num)) (Real.rpow_le_rpow xa xb (by norm_num))
      (Real.rpow_nonneg xa _) (Real.rpow_nonneg (ah.trans ab) _)
  apply Nat.ceil_mono
  exact mul_le_mul (Real.sqrt_le_sqrt hw) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left pen hC))
    (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem table_positive {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 1 ≤ table C k :=
  Nat.mul_pos (by omega) (opcode_positive hC k)

private theorem opcode_upper {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    (opcode C k : ℝ) ≤ 2 * rectangle C k := by
  have pos := rectangle_one hC k
  exact (Nat.ceil_lt_add_one (zero_le_one.trans pos)).le.trans (by linarith)

private def logWidth (k : ℕ) : ℝ := Real.log (2 + k)

private theorem logWidth_tendsto : Tendsto logWidth atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)

private theorem penalty_upper {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ k in atTop, C * penalty k ≤ logWidth k := by
  have hshift : Tendsto (fun k => 2 + logWidth k) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 logWidth_tendsto
  have small := (isLittleO_iff.mp (sharpPenalty_isLittleO.const_mul_left C))
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [hshift.eventually small, logWidth_tendsto.eventually_ge_atTop 2] with k hk h2
  let x := logWidth k
  have hx : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have shift : penalty k ≤ sharpPenalty (2 + x) := by
    unfold penalty sharpPenalty adaptiveSharpTargetPenalty
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (show x ≤ 2+x by linarith) (by norm_num))
      (Real.rpow_nonneg hl _)
  have hpos : 0 ≤ C * sharpPenalty (2 + x) :=
    mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hl _))
  have bound : C * sharpPenalty (2 + x) ≤ 1/2 * (2 + x) := by
    change ‖C * sharpPenalty (2 + x)‖ ≤ 1 / 2 * ‖2 + x‖ at hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2+x by linarith), abs_of_nonneg hpos] using hk
  exact (mul_le_mul_of_nonneg_left shift hC).trans (bound.trans (by linarith))

private theorem penalty_pays_log :
    ∀ᶠ k in atTop, logWidth k ≤ Real.exp (penalty k) := by
  have small := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : 0 < (1 / 2 : ℝ)))) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [logWidth_tendsto.eventually small, logWidth_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp logWidth_tendsto).eventually_ge_atTop 1] with k hs hx hl
  let x := logWidth k
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have log : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
    apply (le_abs_self _).trans
    simpa [x, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hs
  have power : x ^ (1 / 2 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have log₂ : 1 ≤ Real.log (2 + x) := hl.trans (Real.log_le_log hxpos (by linarith))
  have logPower : 1 ≤ Real.log (2 + x) ^ (1 / 3 : ℝ) := Real.one_le_rpow log₂ (by norm_num)
  have bound : Real.log x ≤ penalty k :=
    log.trans (power.trans (le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) logPower))
  simpa only [Real.exp_log hxpos] using Real.exp_le_exp.mpr bound

/-- The literal high reserve accommodates the whole position-table factor
at every positive width, including the finite small cases. -/
theorem table_high {C : ℝ} (hC : 0 ≤ C) :
    ∃ e : ℕ, ∀ k : ℕ, 0 < k → table C k ≤ 2 ^ payloadBits e k := by
  obtain ⟨K, bound⟩ := eventually_atTop.1 (penalty_upper hC)
  let e := max 6 (table C K)
  refine ⟨e, fun k kpos => ?_⟩
  have padding (d : ℕ) (hd : d ≤ e) : (k+1)^d ≤ 2^payloadBits e k :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans
      (by simpa using payload_capacity e k 1 (by decide))
  by_cases large : K ≤ k
  · have log : 1 + Nat.clog 2 (k+1) ≤ k+1 := by
      have : Nat.clog 2 (k+1) ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)
      omega
    have area : Real.sqrt (2 + (k : ℝ)) ≤ 2 + (k : ℝ) := by
      have one : 1 ≤ 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have le := Real.rpow_le_rpow_of_exponent_le one (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      simpa only [← Real.sqrt_eq_rpow, Real.rpow_one] using le
    have paid : (opcode C k : ℝ) ≤ 2 * (2 + (k : ℝ))^2 := by
      refine (opcode_upper hC k).trans ?_
      have exp : Real.exp (C * penalty k) ≤ 2 + (k : ℝ) := by
        simpa only [logWidth, Real.exp_log (by positivity : 0 < (2 : ℝ) + k)] using
          Real.exp_le_exp.mpr (bound k large)
      unfold rectangle
      calc
        _ ≤ 2 * ((2 + (k : ℝ)) * (2 + (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul area exp (Real.exp_pos _).le (by positivity)) (by norm_num)
        _ = _ := by ring
    have paidNat : opcode C k ≤ 2 * (2+k)^2 := by exact_mod_cast paid
    have power : 8 ≤ (k+1)^3 :=
      (show 8 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left (by omega) 3)
    have bound' : table C k ≤ (k+1)^6 := by
      calc
        _ ≤ (k+1) * (2 * (2+k)^2) := Nat.mul_le_mul log paidNat
        _ ≤ (k+1) * (2 * (2*(k+1))^2) := by gcongr; omega
        _ = (k+1)^3 * 8 := by ring
        _ ≤ (k+1)^3 * (k+1)^3 := Nat.mul_le_mul_left _ power
        _ = _ := (pow_add _ 3 3).symm
    exact bound'.trans (padding 6 (le_max_left ..))
  · have h : k ≤ K := by omega
    have mono : table C k ≤ table C K :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.succ_le_succ h)) 1) (opcode_mono hC h)
    have clogPos : 1 ≤ Nat.clog 2 (k+1) := Nat.clog_pos (by decide) (by omega)
    have ep : table C K ≤ payloadBits e k :=
      (le_max_right 6 (table C K)).trans (Nat.le_mul_of_pos_right _ clogPos)
    exact mono.trans (ep.trans (Nat.lt_two_pow_self.le))

/-- The extra logarithm from the emitted opcode count is paid by one
additional copy of the logarithmic penalty in the exponent. -/
theorem table_sharp {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, (table C k : ℝ) ≤
      A * Real.sqrt (2 + k) * Real.exp ((C+1) * penalty k) := by
  let a := 1 + (Real.log 2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨2 * (1+2*a), by positivity, ?_⟩
  filter_upwards [penalty_pays_log] with k hpay
  have clog := clog_le_logScale (show 0 < k+1 by omega)
  have cast_le : (Nat.clog 2 (k+1) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (k+1))) := by
    exact_mod_cast le_max_right 1 (Nat.clog 2 (k+1))
  have width : logScale (k+1) ≤ 1 + logWidth k := by
    unfold logScale logWidth
    push_cast
    exact add_le_add le_rfl (Real.log_le_log (by positivity : (0 : ℝ) < k+1)
      (show (k : ℝ)+1 ≤ 2+k by linarith))
  have clogBound := cast_le.trans (clog.trans (mul_le_mul_of_nonneg_left width ha))
  have epos : 1 ≤ Real.exp (penalty k) := Real.one_le_exp (penalty_nonneg k)
  have ends : 1 + (Nat.clog 2 (k+1) : ℝ) ≤ (1+2*a) * Real.exp (penalty k) := by
    change (Nat.clog 2 (k+1) : ℝ) ≤ a * (1 + logWidth k) at clogBound
    nlinarith only [clogBound, epos, mul_le_mul_of_nonneg_left hpay ha,
      mul_le_mul_of_nonneg_left epos ha]
  unfold table
  push_cast
  calc
    _ ≤ ((1+2*a) * Real.exp (penalty k)) * (2 * rectangle C k) :=
      mul_le_mul ends (opcode_upper hC k) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      unfold rectangle
      rw [add_mul C 1 (penalty k), one_mul, Real.exp_add]
      ring

#print axioms table_high
#print axioms table_sharp

end

end AdaptiveTape.PositionSharpRate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
