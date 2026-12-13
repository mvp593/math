/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankAllowance
import AdaptiveWalshBankBranch
import AdaptiveWalshBankHorner

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint WalshGeneratedPhysical
open AstraPredict BankAgenda Scale Filter
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 350000

private theorem wide (X : ℕ) : ∀ᶠ k : ℕ in atTop, X ≤ Nat.clog 2 (2 + k) := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ X)] with k hk
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^X ≤ 2+k)).trans (Nat.log_le_clog 2 (2+k))

theorem from_local (t : TreeRun) (hlocal : ∀ᶠ k : ℕ in atTop, ∀ p : Parent, Route.Good p k →
    1 ≤ p.k → 4076863488 ≤ Nat.clog 2 (2+p.k) → (∀ n, ‖(numeratorCoeff p.k n : ℂ)‖ ≤ reserve p.k) →
    spent degree p.k p.s.level ≤ 2*p.k → Local t degree p) :
    ∀ᶠ k : ℕ in atTop, t.Branch (cap degree) (tol degree) k := by
  filter_upwards [hlocal,fits degree,coeff_reserve,agenda_descendant_guards_eventually,
    wide 4076863488,eventually_ge_atTop 4] with k useLocal h hc sizes lg hk
  have g : TreeRun.Range (cap degree) k := by
    refine ⟨by omega,fun σ hs s hm => cap_start (h _ (level_bound hk hs hm)),?_,sizes⟩
    exact pow_le_pow_right₀ (by norm_num) (by omega : 16*k - spent degree k 0 ≤ 19*k)
  apply branch t hk g
  intro p e good hl
  subst k
  exact useLocal p good (by omega) lg hc (h _ hl)

#print axioms from_local
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
