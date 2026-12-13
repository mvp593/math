/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveTape.NativePairLoop

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime] (a : Compiler l)

/-- **Phase-token semantics on an arbitrary vector.**  At the triple index
`(pr, jointIdx ii j', r)` — prefix, unchanged clock `ii`, basis `j'`, suffix —
the `phase id` token emitted by `a` acts by
`∑ j, wordValZ M (aw ii j' j) * y (pr, jointIdx ii j, r)`.
This is `operator_phaseOnlyControl_idx` transported along
`Compiler.emit`/`tokAct` for `(a.block id).phase`; no assumption on `aw`
beyond the `Block` fields (positivity, count, bounds, and the word-length
bound `short`) is used. -/
theorem tokAct_phase_idx (id t : ℕ) (y : Fin l.n → ZMod M)
    (pr : Fin (a.block id).P) (ii : Fin (a.block id).c)
    (j' : Fin (a.block id).d) (r : Fin (a.block id).S) :
    tokAct (M := M) a.emit t (.phase id) y
        (Fin.cast (a.block id).count
          (idx pr (AdaptiveNativeTilePhase.jointIdx ii j') r))
      = ∑ j : Fin (a.block id).d,
          wordValZ M ((a.block id).aw ii j' j)
            * y (Fin.cast (a.block id).count
                (idx pr (AdaptiveNativeTilePhase.jointIdx ii j) r)) := by
  haveI : NeZero (a.block id).c := ⟨(a.block id).hc.ne'⟩
  have h := operator_phaseOnlyControl_idx (M := M) (l := l)
    (a.block id).hp (Nat.mul_pos (a.block id).hc (a.block id).hd) (a.block id).hs
    (a.block id).count (a.block id).small (a.block id).steps
    (a.block id).aw (a.block id).short y t pr ii j' r
  show operator (M := M) ((a.block id).phase).1 (a.block id).phase.2 t y _ = _
  exact h

/-- **Pointwise supported specialization.**  If `y` is supported only on the
fixed clock `i0` (every entry at a joint index whose clock differs from
`i0` vanishes), then the phase-token action at destination clock `ii` is the
sum over the basis at `ii` when `ii = i0`, and `0` otherwise.  No assumption
on `aw` beyond the `Block` fields is used. -/
theorem tokAct_phase_idx_supported (id t : ℕ) (y : Fin l.n → ZMod M)
    (i0 : Fin (a.block id).c)
    (hsupp : ∀ (pr : Fin (a.block id).P) (i : Fin (a.block id).c)
      (j : Fin (a.block id).d) (r : Fin (a.block id).S), i ≠ i0 →
        y (Fin.cast (a.block id).count
          (idx pr (AdaptiveNativeTilePhase.jointIdx i j) r)) = 0)
    (pr : Fin (a.block id).P) (ii : Fin (a.block id).c)
    (j' : Fin (a.block id).d) (r : Fin (a.block id).S) :
    tokAct (M := M) a.emit t (.phase id) y
        (Fin.cast (a.block id).count
          (idx pr (AdaptiveNativeTilePhase.jointIdx ii j') r))
      = if ii = i0 then
          ∑ j : Fin (a.block id).d,
            wordValZ M ((a.block id).aw ii j' j)
              * y (Fin.cast (a.block id).count
                  (idx pr (AdaptiveNativeTilePhase.jointIdx ii j) r))
        else 0 := by
  rw [tokAct_phase_idx a id t y pr ii j' r]
  by_cases h : ii = i0
  · rw [if_pos h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [hsupp pr ii j r h, mul_zero]

/-- The supported specialization at the fixed clock itself. -/
theorem tokAct_phase_idx_of_supported (id t : ℕ) (y : Fin l.n → ZMod M)
    (i0 : Fin (a.block id).c)
    (hsupp : ∀ (pr : Fin (a.block id).P) (i : Fin (a.block id).c)
      (j : Fin (a.block id).d) (r : Fin (a.block id).S), i ≠ i0 →
        y (Fin.cast (a.block id).count
          (idx pr (AdaptiveNativeTilePhase.jointIdx i j) r)) = 0)
    (pr : Fin (a.block id).P) (j' : Fin (a.block id).d) (r : Fin (a.block id).S) :
    tokAct (M := M) a.emit t (.phase id) y
        (Fin.cast (a.block id).count
          (idx pr (AdaptiveNativeTilePhase.jointIdx i0 j') r))
      = ∑ j : Fin (a.block id).d,
          wordValZ M ((a.block id).aw i0 j' j)
            * y (Fin.cast (a.block id).count
                (idx pr (AdaptiveNativeTilePhase.jointIdx i0 j) r)) := by
  rw [tokAct_phase_idx_supported a id t y i0 hsupp pr i0 j' r, if_pos rfl]

#print axioms tokAct_phase_idx
#print axioms tokAct_phase_idx_supported
#print axioms tokAct_phase_idx_of_supported

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
