/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveWalshVisitFundedTie
import AdaptiveWalshVisitAgendaGuard

/-! # Root count/width for the actual agenda, for every selector `σ`

`agenda_root_geometry` (AgendaGuard) gives, for every `root ∈ agenda k σ`
with no hypothesis on `σ` (in particular no `σ ≤ k / 2`):

* `root.w = componentBits k`;
* `count (A k) root = paddedRows (2^(k-σ)) (W k) (depth (A k) σ) * 2^σ`.

The right-hand side is definitionally
`PhysicalWalsh.Pieces.extent (A k) (W k) k σ`, and `A k = walshArity k`
(`A_eq_walshArity`), `W k = walshBatchWidth k` (definitionally), so rewriting
with `A_eq_walshArity` turns it into
`extent (walshArity k) (walshBatchWidth k) k σ`.  No bound on `σ` is used:
`get_geometry`/`count_shape` hold for arbitrary `k, σ, w`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical
open OAI.Computability.NearSquareRoot.FixedPoint

/-- For every `k, σ` and every actual agenda root, its count is the
`walshArity`/`walshBatchWidth` extent and its width is `componentBits k`.
No assumption on `σ` (in particular no `σ ≤ k / 2`) is made. -/
theorem agenda_root_count_eq_extent_and_width {k σ : ℕ} {root : Shape}
    (hroot : root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ) :
    count (A k) root =
        PhysicalWalsh.Pieces.extent (walshArity k) (walshBatchWidth k) k σ ∧
      root.w = componentBits k := by
  obtain ⟨hw, hcount, -⟩ :=
    AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_root_geometry hroot
  refine ⟨?_, hw⟩
  rw [hcount, A_eq_walshArity]

#print axioms agenda_root_count_eq_extent_and_width

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
