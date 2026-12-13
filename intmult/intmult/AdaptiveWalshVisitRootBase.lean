/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie
import AdaptiveWalshVisitAgendaGuard
import AdaptiveWalshVisitSize
import AdaptiveWalshWidthBudget
import OAI.Computability.NearSquareRoot.PrecisionEffectiveExtent

/-! # Root count bounds for actual agenda roots, via the padding occupancy bound

For the actual agenda `VisitAgendaGuard.agenda k σ` at a valid selector
`σ ≤ k / 2`, every root `root ∈ agenda k σ` satisfies

`2 ^ (k / 2) ≤ count (A k) root ∧ count (A k) root ≤ 2 ^ (2 * k)`,

eventually in `k`.  The proof is the exact padded-extent identity
`PhysicalWalsh.Padding.total`: at `σ ≤ k`,

`count (A k) root = 2 ^ k + PaddingHeader.extra (A k) (W k) k σ`,

so the lower bound is `2 ^ (k / 2) ≤ 2 ^ k ≤ count`, and under the actual
occupancy hypothesis `occ : PaddingHeader.extra (A k) (W k) k σ ≤ 2 ^ k`
(for `1 ≤ k`) the upper bound is `count ≤ 2 ^ k + 2 ^ k ≤ 2 ^ (2 * k)`.
The occupancy hypothesis is itself discharged eventually, for all
`σ ≤ k / 2`, by `PhysicalWalsh.Pieces.extra_le_of_budget` fed with
`AdaptiveTape.walshBatchWidth_pow_fits 1` — so the headline theorem is
unconditional (eventually), and the `occ`-carrying form is kept as the
pointwise statement. -/
namespace AdaptiveTape.SharedExecution.VisitSplice

open Filter
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical

noncomputable section

variable {k σ : ℕ} {root : Shape}

/-- The exact padded extent of an agenda root, split as the unpadded tape
`2 ^ k` plus the padding-header occupancy `extra`. -/
theorem agenda_root_count_eq {root : Shape}
    (hroot : root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ)
    (hσ : σ ≤ k) :
    count (A k) root =
      2 ^ k + PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ := by
  have hcnt := (AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_root_geometry hroot).2.1
  have htot := PhysicalWalsh.Padding.total (A k)
    (AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k) hσ
  rw [hcnt]
  exact htot.symm

/-- Pointwise root count bounds under the actual occupancy hypothesis
`occ : PaddingHeader.extra (A k) (W k) k σ ≤ 2 ^ k` (concretely at
`1 ≤ k` and `σ ≤ k / 2`). -/
theorem agenda_root_count_bounds_of_occ {root : Shape}
    (hroot : root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ)
    (hσ : σ ≤ k / 2) (hk1 : 1 ≤ k)
    (occ : PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ ≤ 2 ^ k) :
    2 ^ (k / 2) ≤ count (A k) root ∧ count (A k) root ≤ 2 ^ (2 * k) := by
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  have heq := agenda_root_count_eq hroot hσk
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k 2)).trans
      (Nat.le_add_right _ _)
  · calc count (A k) root
        = 2 ^ k + PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ := heq
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left occ _
      _ = 2 ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Eventual form of the `occ`-carrying root bounds. -/
theorem agenda_root_count_bounds_eventually_of_occ :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ (root : Shape),
      root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ →
      PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ ≤ 2 ^ k →
      2 ^ (k / 2) ≤ count (A k) root ∧ count (A k) root ≤ 2 ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop 1] with k hk1 σ hσ root hroot occ
  exact agenda_root_count_bounds_of_occ hroot hσ hk1 occ

/-- The occupancy bound `extra ≤ 2 ^ k`, discharged eventually for every
valid selector `σ ≤ k / 2`: `extra_le_of_budget` with the room
`Nat.log 2 k * W k ≤ k - σ` from `walshBatchWidth_pow_fits 1`. -/
theorem extra_le_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 →
      PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ ≤ 2 ^ k := by
  filter_upwards [AdaptiveTape.walshBatchWidth_pow_fits 1, eventually_ge_atTop 1]
    with k hfit hk1 σ hσ
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  have hfit' : (Nat.log 2 k + 1) * W k ≤ k / 2 := by simpa using hfit
  have hroom : Nat.log 2 k * W k ≤ k - σ := by
    have h1 : Nat.log 2 k * W k ≤ (Nat.log 2 k + 1) * W k :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  exact PhysicalWalsh.Pieces.extra_le_of_budget (A_ge_two k)
    (AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k) hk1 hσk hroom

/-- **Root count bounds (eventual, unconditional):** eventually in `k`,
for every valid selector `σ ≤ k / 2` and every actual agenda root
`root ∈ agenda k σ`, `2 ^ (k / 2) ≤ count (A k) root ≤ 2 ^ (2 * k)`,
via the padded extent `count = 2 ^ k + extra` and the eventual
occupancy bound `extra ≤ 2 ^ k`. -/
theorem agenda_root_count_bounds_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (σ : ℕ), σ ≤ k / 2 → ∀ (root : Shape),
      root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ →
      2 ^ (k / 2) ≤ count (A k) root ∧ count (A k) root ≤ 2 ^ (2 * k) := by
  filter_upwards [extra_le_eventually, eventually_ge_atTop 1]
    with k hocc hk1 σ hσ root hroot
  exact agenda_root_count_bounds_of_occ hroot hσ hk1 (hocc σ hσ)

#print axioms agenda_root_count_eq
#print axioms agenda_root_count_bounds_of_occ
#print axioms agenda_root_count_bounds_eventually_of_occ
#print axioms extra_le_eventually
#print axioms agenda_root_count_bounds_eventually

end

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
