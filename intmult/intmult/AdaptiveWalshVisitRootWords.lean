/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie
import AdaptiveWalshEmittedSweep

/-! # Root words: finite marked records equal the `words` stream

`WalshPieceStepContract.runs` (in `AdaptiveWalshEmittedSweep`) speaks about
`words (m i) (state i j)`, i.e. `PhysicalWalsh.Pieces.words`.  A root call
carries only the finite family `x : Fin N → Record k`; when it agrees
pointwise with the ambient trajectory `state : ℕ → Record k`, its marked
`List.ofFn` bank is exactly the `words` stream of `state`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.FixedPoint

/-- The marked finite root bank equals the `words` stream of any ambient
state extending it pointwise.  This is the same `words` as in
`WalshPieceStepContract.runs`. -/
theorem ofFn_mark_state_eq_words {k N : ℕ} (x : Fin N → Record k)
    (state : ℕ → Record k) (hx : ∀ i, x i = state i.val) :
    List.ofFn (Dusk.mark ∘ x) = words N state := by
  rw [words_ofFn, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [hx i]

#print axioms ofFn_mark_state_eq_words

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
