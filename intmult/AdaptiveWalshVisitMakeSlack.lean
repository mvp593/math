/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRateSlack

/-! # Make the guarded Walsh clock fit in the grouped tick, by rate slack

Assume the eventual rate bound for the guarded clock:

`∀ᶠ k, ∀ σ j,
  (guardedClock K k σ j : ℝ) ≤ C * nativeVolume k * √(2 + k) *
    exp (C * adaptiveSharpTargetPenalty (log (2 + k)))`

with `C > 0`.  Put `T k := ⌊C * nativeVolume k * √(2 + k) *
exp (C * adaptiveSharpTargetPenalty (log (2 + k)))⌋₊` (the floor of the
rate bound).  The hypothesis says exactly that every guarded clock value
is at most `T k` eventually (`Nat.le_floor`), and `T k` as a real is at
most the rate bound (`Nat.floor_le`, the bound being nonnegative).  Hence
`slack_le_groupedTick` applies to `T`: for every program `p` it produces
`p2` with `T (addressBits v) ≤ walshGroupedTick p2 1 1 1 1 1 v` for all
`v`.  Transporting the eventual hypothesis along
`addressBits_tendsto_atTop` gives, eventually in `v`, the bound for every
`t : Fin (addressBits v + 1)` and every `j`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter
open PhysicalWalsh.GatherProgram
open scoped Topology

noncomputable section

/-- **Guarded-clock slack.**  Given `K` and a positive constant `C` for
which the guarded clock satisfies the eventual rate bound
`∀ᶠ k, ∀ σ j, (guardedClock K k σ j : ℝ) ≤ C * nativeVolume k *
√(2 + k) * exp (C * adaptiveSharpTargetPenalty (log (2 + k)))`,
then for every program `p` there is a program `p2` (the slack program for
the floored rate bound `T k = ⌊…⌋₊`) such that eventually in `v`, for
every `t : Fin (addressBits v + 1)` and every `j`,
`guardedClock K (addressBits v) t.val j ≤ walshGroupedTick p2 1 1 1 1 1 v`. -/
theorem guardedClock_eventually_le_groupedTick_of_rate_bound
    {K : ℕ} {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ k : ℕ in atTop, ∀ σ j : ℕ,
      (guardedClock K k σ j : ℝ) ≤
        C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
          Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))))
    (p : InterchangeProgram) :
    ∃ p2 : InterchangeProgram,
      ∀ᶠ v : ℕ in atTop, ∀ t : Fin (addressBits v + 1), ∀ j : ℕ,
        guardedClock K (addressBits v) t.val j ≤ walshGroupedTick p2 1 1 1 1 1 v := by
  -- The floored rate bound, as a natural-number time function.
  set T : ℕ → ℕ := fun k =>
    ⌊C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
      Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))))⌋₊ with hTdef
  -- The rate bound is nonnegative (positive constant, casts, sqrt, exp).
  have hRHS : ∀ k : ℕ, (0 : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) := by
    intro k
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le
  -- Hence `T` satisfies the eventual rate bound required by the slack lemma,
  -- by `Nat.floor_le`.
  have hT : ∀ᶠ k : ℕ in atTop, (T k : ℝ) ≤
      C * (nativeVolume k : ℝ) * Real.sqrt (2 + (k : ℝ)) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ)))) :=
    Filter.Eventually.of_forall fun k => Nat.floor_le (hRHS k)
  -- Rate slack: some program charges `T (addressBits v)` in its grouped tick.
  obtain ⟨p2, _htime, _hconst, hle⟩ := slack_le_groupedTick p T C hC hT
  refine ⟨p2, ?_⟩
  -- Transport the hypothesis along `addressBits → ∞`.
  filter_upwards [addressBits_tendsto_atTop.eventually h] with v hv t j
  -- The hypothesis at `k = addressBits v`, `σ = t.val`, floors to `T`.
  have hfloor : guardedClock K (addressBits v) t.val j ≤ T (addressBits v) :=
    Nat.le_floor (hv t.val j)
  exact hfloor.trans (hle v)

#print axioms guardedClock_eventually_le_groupedTick_of_rate_bound

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
