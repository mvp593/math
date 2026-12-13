/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootRoom
import AdaptiveMultiplierWorkDraft

/-! # Guarded root arena for all selectors, and agreement at actual Walsh roots

`guardedArena k σ` is `arena k σ` inside the half-selector domain
`σ ≤ k / 2` and `0` outside it (the all-selector convention of
`emittedWalshGrouped_of_residuals`: `clockAt/arena = 0` outside the
half-selector domain, completion-proof §07).  Hence:

* eventually in `v`, for **every** selector `t : Fin (addressBits v + 1)`,
  `guardedArena (addressBits v) t.val ≤ C * walshGroupedRoom … v`
  (inside the guard this is `root_arena_le_groupedRoom`; outside it is `0`);
* at every actual root `z : WalshRoot extra crt` the guard is discharged:
  `z.selector.val ≤ addressBits z.width / 2` by
  `FixedLayer.walshBits_card_le_half` (the proof route of
  `WalshRoot.padding` in `AdaptiveMultiplierWorkDraft`), so
  `guardedArena (addressBits z.width) z.selector.val =
   arena (addressBits z.width) z.selector.val`, and the padding bound
  `PaddingHeader.extra … ≤ 2 ^ addressBits z.width` holds via
  `WalshRoot.padding`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
open AdaptiveTape.MultiplierWorkDraft DigitPacking Filter
noncomputable section

/-- The guarded root arena: plain `arena` under the half selector, `0` else. -/
def guardedArena (k σ : ℕ) : ℕ :=
  if σ ≤ k / 2 then arena k σ else 0

/-- Inside the half-selector domain the guarded arena is the plain arena. -/
theorem guardedArena_of_le {k σ : ℕ} (h : σ ≤ k / 2) :
    guardedArena k σ = arena k σ := by
  unfold guardedArena
  rw [if_pos h]

/-- Outside the half-selector domain the guarded arena is `0`. -/
theorem guardedArena_of_not_le {k σ : ℕ} (h : ¬ σ ≤ k / 2) :
    guardedArena k σ = 0 := by
  unfold guardedArena
  rw [if_neg h]

/-- **Eventual room bound for all selectors.**  For every
program/constants there is `C` such that eventually in `v`, for every
`t : Fin (addressBits v + 1)` (no half-selector hypothesis on `t`),
`guardedArena (addressBits v) t.val ≤ C * walshGroupedRoom … v`. -/
theorem guardedArena_le_groupedRoom_all_selectors (p : InterchangeProgram)
    (padC padDeg repairC repairDeg stackPow : ℕ) :
    ∃ C : ℕ, ∀ᶠ v : ℕ in atTop, ∀ t : Fin (addressBits v + 1),
      guardedArena (addressBits v) t.val ≤
        C * walshGroupedRoom p padC padDeg repairC repairDeg stackPow v := by
  obtain ⟨C, hC⟩ := root_arena_le_groupedRoom p padC padDeg repairC repairDeg stackPow
  refine ⟨C, hC.mono fun v hv t => ?_⟩
  by_cases h : t.val ≤ addressBits v / 2
  · rw [guardedArena_of_le h]
    exact hv t.val h
  · rw [guardedArena_of_not_le h]
    exact Nat.zero_le _

/-- An actual Walsh root selector is a half selector
(`FixedLayer.walshBits_card_le_half`; the route used by
`WalshRoot.padding`). -/
theorem WalshRoot_selector_le_half {extra : ℕ} {crt : ℕ → ℕ}
    (z : WalshRoot extra crt) :
    z.selector.val ≤ addressBits z.width / 2 := by
  have hk : 2 ≤ addressBits z.width :=
    (by decide : 2 ≤ 1024).trans
      ((rawParameters extra crt (fun _ => 0) (fun _ => 0)).address_ge
        z.2.val.instanceIndex)
  exact OAI.Computability.NearSquareRoot.FixedLayer.walshBits_card_le_half
    ((rawParameters extra crt (fun _ => 0) (fun _ => 0)).directory
      z.2.val.instanceIndex) hk z.1 z.2.val.position.val
      z.2.val.position.isLt

/-- **Agreement at actual Walsh roots:** the guarded arena at a root
selector equals the plain arena. -/
theorem guardedArena_walshRoot_eq_arena {extra : ℕ} {crt : ℕ → ℕ}
    (z : WalshRoot extra crt) :
    guardedArena (addressBits z.width) z.selector.val =
      arena (addressBits z.width) z.selector.val :=
  guardedArena_of_le (WalshRoot_selector_le_half z)

/-- Agreement at actual Walsh roots **via padding**: under the padding
hypothesis `pad` and `padFrom ≤ extra`, at every root the guarded arena
equals the plain arena and the padding bound
`PaddingHeader.extra … ≤ 2 ^ addressBits z.width` holds
(`WalshRoot.padding`). -/
theorem guardedArena_walshRoot_eq_arena_of_padding {padFrom extra : ℕ} {crt : ℕ → ℕ}
    (pad : ∀ k ≥ padFrom, ∀ a s, 1 < a + 1 → s ≤ k / 2 →
      PhysicalWalsh.PaddingHeader.extra (a + 1) (walshBatchWidth k) k s ≤ 2 ^ k)
    (large : padFrom ≤ extra) (z : WalshRoot extra crt) :
    guardedArena (addressBits z.width) z.selector.val =
        arena (addressBits z.width) z.selector.val ∧
      PhysicalWalsh.PaddingHeader.extra (walshArity (addressBits z.width))
          (walshBatchWidth (addressBits z.width)) (addressBits z.width)
          z.selector.val ≤ 2 ^ addressBits z.width :=
  ⟨guardedArena_walshRoot_eq_arena z, WalshRoot.padding pad large z⟩

#print axioms guardedArena_of_le
#print axioms guardedArena_le_groupedRoom_all_selectors
#print axioms WalshRoot_selector_le_half
#print axioms guardedArena_walshRoot_eq_arena
#print axioms guardedArena_walshRoot_eq_arena_of_padding
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
