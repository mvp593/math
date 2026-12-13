/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshEmittedRates

/-! # Rate slack for the grouped Walsh tick

Given a program `p` and a second time function `T : ℕ → ℕ` satisfying the
same eventual bound form as `p.timeBound` (with its own positive constant
`C`), we build a new program `p2` identical to `p` except that
`p2.time k = max (p.time k) (T k)` and
`p2.timeConstant = max p.timeConstant C`.  The new program's `run` field is
obtained from `p.run` by the *actual* monotonicity of
`EffectiveBoundedTask.Runs` (underlying `NativeAt`), and the new
`timeBound` follows by monotonicity of each factor in the constant
(nonnegativity of `nativeVolume`, of the square root, positivity of the
exponential, and nonnegativity of `adaptiveSharpTargetPenalty` at
`log (2 + k)`).  No specification is weakened: every other field is copied
from `p` verbatim.

Finally `T (addressBits v) ≤ walshGroupedTick p2 1 1 1 1 1 v` for every
`v`, because `T k` is one of the two arguments of the maximum charged as
`p2.time k` in the tick's base, and the tick's sweep factor
`(Nat.log 2 k + 1) * walshBatchWidth k ^ 1` is at least `1`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter
open PhysicalWalsh.GatherProgram
open scoped Topology

noncomputable section

/-- `adaptiveSharpTargetPenalty` is nonnegative at `log (2 + k)`, for every
`k`: both `log (2 + k)` and `log (2 + log (2 + k))` are nonnegative, and a
nonnegative real raised to any real power is nonnegative. -/
theorem adaptiveSharpTargetPenalty_nonneg_at (k : ℕ) :
    0 ≤ adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlog : 0 ≤ Real.log (2 + (k : ℝ)) :=
    Real.log_nonneg (by linarith)
  unfold AdaptiveTape.adaptiveSharpTargetPenalty
  exact mul_nonneg (Real.rpow_nonneg hlog _)
    (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

/-- The eventual rate-bound factor is monotone in its constant. -/
theorem rateFactor_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    a * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (a * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))
      ≤ b * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (b * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) := by
  have hpen := adaptiveSharpTargetPenalty_nonneg_at k
  have hexp : Real.exp (a * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))
      ≤ Real.exp (b * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hpen)
  have hvol : (0 : ℝ) ≤ (nativeVolume k : ℝ) := Nat.cast_nonneg _
  have hsqrt : (0 : ℝ) ≤ Real.sqrt (2 + (k : ℝ)) := Real.sqrt_nonneg _
  have hprod_nonneg : (0 : ℝ) ≤ b * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) :=
    mul_nonneg (mul_nonneg (ha.trans hab) hvol) hsqrt
  calc a * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (a * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))
      ≤ b * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (a * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hab hvol) hsqrt) (Real.exp_pos _).le
    _ ≤ b * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (b * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp hprod_nonneg

/-- The slack program: identical to `p` except that the time function is
pointwise `max (p.time ·) (T ·)` and the time constant is
`max p.timeConstant C`.  Its `run` obligation is discharged by the actual
monotonicity lemma `EffectiveBoundedTask.Runs.mono` applied to `p.run`
(raising the time allowance from `p.time` to `max (p.time ·) (T ·)`, leaving
the space allowance unchanged), and its `timeBound` by monotonicity in the
constant of each of the two eventual bounds. -/
def slackProgram (p : InterchangeProgram) (T : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hT : ∀ᶠ k : ℕ in atTop, (T k : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))) :
    InterchangeProgram where
  frames := p.frames
  packetTimeConstant := p.packetTimeConstant
  packetSpaceConstant := p.packetSpaceConstant
  packetTimeConstant_pos := p.packetTimeConstant_pos
  packetSpaceConstant_nonneg := p.packetSpaceConstant_nonneg
  packetTime := p.packetTime
  packetSpace := p.packetSpace
  native := p.native
  time := fun k => max (p.time k) (T k)
  space := p.space
  run := p.run.mono (fun q => le_max_left _ _) (fun _ => le_refl _)
  timeConstant := max p.timeConstant C
  spaceConstant := p.spaceConstant
  timeConstant_pos := p.timeConstant_pos.trans_le (le_max_left _ _)
  spaceConstant_nonneg := p.spaceConstant_nonneg
  timeBound := by
    filter_upwards [p.timeBound, hT] with k hp hTk
    have hmax : ((max (p.time k) (T k) : ℕ) : ℝ)
        = max ((p.time k : ℝ)) ((T k : ℝ)) := by
      push_cast
      rfl
    rw [hmax]
    apply max_le
    · exact hp.trans (rateFactor_mono p.timeConstant_pos.le (le_max_left _ _) k)
    · exact hTk.trans (rateFactor_mono hC.le (le_max_right _ _) k)
  spaceBound := p.spaceBound

theorem slackProgram_time (p : InterchangeProgram) (T : ℕ → ℕ) (C : ℝ)
    (hC : 0 < C)
    (hT : ∀ᶠ k : ℕ in atTop, (T k : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))))
    (k : ℕ) :
    (slackProgram p T C hC hT).time k = max (p.time k) (T k) := rfl

theorem slackProgram_timeConstant (p : InterchangeProgram) (T : ℕ → ℕ) (C : ℝ)
    (hC : 0 < C)
    (hT : ∀ᶠ k : ℕ in atTop, (T k : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) ) :
    (slackProgram p T C hC hT).timeConstant = max p.timeConstant C := rfl

/-- **Rate slack.** For every program `p` and every time function `T`
satisfying the same eventual bound form as `p.timeBound`, with positive
constant `C`, the slack program `p2` (identical to `p` except
`time := max (p.time ·) (T ·)` and `timeConstant := max p.timeConstant C`)
charges `T (addressBits v)` within its grouped Walsh tick at the unit
constants `1 1 1 1 1`, for every `v`. -/
theorem slack_le_groupedTick (p : InterchangeProgram) (T : ℕ → ℕ) (C : ℝ)
    (hC : 0 < C)
    (hT : ∀ᶠ k : ℕ in atTop, (T k : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))) :
    ∃ p2 : InterchangeProgram,
      (∀ k, p2.time k = max (p.time k) (T k)) ∧
      p2.timeConstant = max p.timeConstant C ∧
      ∀ v, T (addressBits v) ≤ walshGroupedTick p2 1 1 1 1 1 v := by
  refine ⟨slackProgram p T C hC hT, fun k => rfl, rfl, fun v => ?_⟩
  set k := addressBits v with hk_def
  have hsweep : 1 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 1 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _)
      (pow_ne_zero 1 (walshBatchWidth_pos k).ne'))
  have hbase : T k ≤
      max (p.time k) (T k) +
        fourierRowClock (fourierBatchClock (slackProgram p T C hC hT))
          (permutationArena (slackProgram p T C hC hT)) v +
        walshScheduleScanTime k +
        walshSpectralRepairCost 1 1 k +
        1 * (walshBatchWidth k + k + 1) ^ 1 +
        Odd.time k := by
    have h1 : T k ≤ max (p.time k) (T k) := le_max_right _ _
    omega
  unfold walshGroupedTick
  dsimp only
  calc T k ≤ max (p.time k) (T k) +
          fourierRowClock (fourierBatchClock (slackProgram p T C hC hT))
            (permutationArena (slackProgram p T C hC hT)) v +
          walshScheduleScanTime k +
          walshSpectralRepairCost 1 1 k +
          1 * (walshBatchWidth k + k + 1) ^ 1 +
          Odd.time k := hbase
    _ = 1 * (max (p.time k) (T k) +
          fourierRowClock (fourierBatchClock (slackProgram p T C hC hT))
            (permutationArena (slackProgram p T C hC hT)) v +
          walshScheduleScanTime k +
          walshSpectralRepairCost 1 1 k +
          1 * (walshBatchWidth k + k + 1) ^ 1 +
          Odd.time k) := (one_mul _).symm
    _ ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ 1 *
          (max (p.time k) (T k) +
          fourierRowClock (fourierBatchClock (slackProgram p T C hC hT))
            (permutationArena (slackProgram p T C hC hT)) v +
          walshScheduleScanTime k +
          walshSpectralRepairCost 1 1 k +
          1 * (walshBatchWidth k + k + 1) ^ 1 +
          Odd.time k) :=
        Nat.mul_le_mul_right _ hsweep

#print axioms adaptiveSharpTargetPenalty_nonneg_at
#print axioms rateFactor_mono
#print axioms slackProgram_time
#print axioms slackProgram_timeConstant
#print axioms slack_le_groupedTick

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
