/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootABI
import AdaptiveWalshEmittedRates

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter
noncomputable section

/-- **Root arena bounded by the grouped Walsh room.**
For every program/constants, eventually in `v`, for every half selector
`σ ≤ addressBits v / 2`, `arena (addressBits v) σ ≤ 1000 * walshGroupedRoom … v`.

Proof: transport `extra_le_eventually` along `addressBits`; by
`PhysicalWalsh.Padding.total` the span `extent …` equals
`2^k + extra ≤ 2·2^k`.  Hence
`arena = span * (4*(componentBits k + 1) + 4) + 1 ≤ 1000 * Odd.volume k`
(componentBits `k = 96k+4`, `Odd.volume k = 2^k (k+1)`), and
`Odd.volume k ≤ walshGroupedRoom … v` since the room is a stack factor
`≥ 1` times a base containing `Odd.volume k`. -/
theorem root_arena_le_groupedRoom (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ) :
    ∃ C : ℕ, ∀ᶠ v : ℕ in atTop, ∀ σ : ℕ, σ ≤ addressBits v / 2 →
      arena (addressBits v) σ ≤
        C * walshGroupedRoom p padC padDeg repairC repairDeg stackPow v := by
  refine ⟨1000, ?_⟩
  filter_upwards [DigitPacking.addressBits_tendsto_atTop.eventually
      AdaptiveTape.SharedExecution.VisitSplice.extra_le_eventually]
    with v hextra σ hσ
  set k := addressBits v with hk_def
  have hσk : σ ≤ k := hσ.trans (Nat.div_le_self k 2)
  -- span = 2^k + extra ≤ 2 * 2^k
  have htot := PhysicalWalsh.Padding.total (A k)
    (AdaptiveTape.SharedExecution.VisitDescent.walshW_pos k) hσk
  have hspan_eq : span k σ =
      2 ^ k + PhysicalWalsh.PaddingHeader.extra (A k) (W k) k σ := by
    show PhysicalWalsh.Pieces.extent (walshArity k) (walshBatchWidth k) k σ = _
    unfold PhysicalWalsh.Pieces.extent
    rw [← A_eq_walshArity]
    exact htot.symm
  have hspan_le : span k σ ≤ 2 * 2 ^ k := by
    rw [hspan_eq]
    have hocc := hextra σ hσ
    omega
  -- arena ≤ 1000 * Odd.volume k
  have hcb : componentBits k = 96 * k + 4 := rfl
  have hvolpos : 1 ≤ Odd.volume k := by
    unfold Odd.volume
    exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos k)
  have harena_vol : arena k σ ≤ 1000 * Odd.volume k := by
    have hstep : span k σ * (4 * (componentBits k + 1) + 4) ≤
        999 * Odd.volume k := by
      calc span k σ * (4 * (componentBits k + 1) + 4)
          ≤ (2 * 2 ^ k) * (4 * (componentBits k + 1) + 4) :=
            Nat.mul_le_mul_right _ hspan_le
        _ ≤ 999 * Odd.volume k := by
            unfold Odd.volume
            rw [hcb]
            have e1 : (2 * 2 ^ k) * (4 * (96 * k + 4 + 1) + 4) =
                2 ^ k * (768 * k + 48) := by ring
            have e2 : 999 * (2 ^ k * (k + 1)) = 2 ^ k * (999 * k + 999) := by ring
            rw [e1, e2]
            exact Nat.mul_le_mul_left _ (by omega)
    unfold arena
    omega
  -- Odd.volume k ≤ walshGroupedRoom … v
  have hvol_le_room : Odd.volume k ≤
      walshGroupedRoom p padC padDeg repairC repairDeg stackPow v := by
    unfold walshGroupedRoom
    dsimp only
    have hstack : 1 ≤ (Nat.log 2 k + 1) * walshBatchWidth k ^ stackPow :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (AdaptiveTape.walshBatchWidth_pos k))
    calc Odd.volume k
        ≤ 1 * (permutationArena p v + walshScheduleScanSpace k +
            walshSpectralRepairCost repairC repairDeg k +
            padC * (walshBatchWidth k + k + 1) ^ padDeg + Odd.volume k) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hstack
  exact harena_vol.trans (Nat.mul_le_mul_left 1000 hvol_le_room)

#print axioms root_arena_le_groupedRoom
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
