/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI

/-! # Clamped root clock for the actual Walsh visit splice

The task's suggested `PhysicalWalsh.Pieces.depth` does not exist in the
canonical sources: `PhysicalWalsh.Pieces` (PhysicalWalshPieceGeometry)
provides `digit`/`offset`/`shape`/`schedule`/`extent`, while the depth of
a piece schedule is `WalshPadding.depth (A k) σ = Nat.log (A k) (σ / 2)`
(OAI.Computability.NearSquareRoot.WalshPadding).  We therefore guard with
that actual depth.  `agenda_root_level_le_depth` (VisitAgendaGuard) says
every agenda root's level is at most this depth, so the guarded clock
agrees with `Root.clock` on every actual `Occurrence` under the half
selector `σ ≤ k / 2`, and `(A k) ^ level ≤ k + 1` there. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0

noncomputable section

/-- The clamped root clock: `clock K k σ j` inside the half-selector /
depth domain, and `0` outside it. -/
def guardedClock (K k σ j : ℕ) : ℕ :=
  if σ ≤ k / 2 ∧ j ≤ WalshPadding.depth (A k) σ then clock K k σ j else 0

/-- Inside the guard domain the clamped clock is the plain clock. -/
theorem guardedClock_eq_clock {K k σ j : ℕ}
    (h : σ ≤ k / 2 ∧ j ≤ WalshPadding.depth (A k) σ) :
    guardedClock K k σ j = clock K k σ j := by
  unfold guardedClock
  rw [if_pos h]

theorem Occurrence.level_le_depth (o : Occurrence) :
    o.shape.level ≤ WalshPadding.depth (A o.k) o.σ :=
  AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_root_level_le_depth o.mem

/-- **The clamped clock agrees with `clock` on every actual occurrence
under the half selector**, at its actual level. -/
theorem Occurrence.guardedClock_eq_clock_at_level (o : Occurrence) (K : ℕ)
    (hσ : o.σ ≤ o.k / 2) :
    guardedClock K o.k o.σ o.shape.level = clock K o.k o.σ o.shape.level :=
  _root_.AdaptiveTape.SharedExecution.VisitSplice.Root.guardedClock_eq_clock ⟨hσ, o.level_le_depth⟩

/-- `(A k) ^ j ≤ k + 1` for any `j` at most the padding depth, under the
half selector: if `σ / 2 ≠ 0` then `(A k)^j ≤ (A k)^depth ≤ σ / 2 ≤ k / 2`;
if `σ / 2 = 0` then `depth = 0`, so `j = 0` and `(A k)^0 = 1 ≤ k + 1`. -/
theorem pow_A_le_of_le_depth {k σ j : ℕ} (hσ : σ ≤ k / 2)
    (hj : j ≤ WalshPadding.depth (A k) σ) : (A k) ^ j ≤ k + 1 := by
  have hdepth : WalshPadding.depth (A k) σ = Nat.log (A k) (σ / 2) := rfl
  rw [hdepth] at hj
  by_cases h0 : σ / 2 = 0
  · have hj0 : j = 0 := by
      have : Nat.log (A k) (σ / 2) = 0 := by rw [h0]; simp
      omega
    rw [hj0]; simp
  · have hA : 1 ≤ A k := by
      have := AdaptiveTape.SharedExecution.VisitSplice.A_ge_two k; omega
    have h1 : (A k) ^ j ≤ (A k) ^ (Nat.log (A k) (σ / 2)) :=
      Nat.pow_le_pow_right hA hj
    have h2 : (A k) ^ (Nat.log (A k) (σ / 2)) ≤ σ / 2 :=
      Nat.pow_log_le_self _ h0
    omega

/-- **Actual-level bound:** for an actual occurrence under the half
selector, `(A k) ^ level ≤ k + 1`. -/
theorem Occurrence.pow_A_level_le (o : Occurrence) (hσ : o.σ ≤ o.k / 2) :
    (A o.k) ^ o.shape.level ≤ o.k + 1 :=
  pow_A_le_of_le_depth hσ o.level_le_depth

#print axioms guardedClock_eq_clock
#print axioms Occurrence.guardedClock_eq_clock_at_level
#print axioms Occurrence.pow_A_level_le

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
