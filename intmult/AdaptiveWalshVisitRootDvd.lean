/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie
import AdaptiveWalshVisitAgendaGuard

/-! # Root divisibility for agenda roots

`AdaptiveWalshVisitAgendaGuard.agenda_root_geometry` already reads the
exact geometry off `PhysicalWalsh.Pieces.get_geometry`: for
`root ∈ agenda k σ`, the third component is precisely
`W k ^ root.level ∣ root.pref`, with no extra hypothesis on `k`, `σ`
or the root (the actual agenda is well-formed for every `k, σ`; the
selector bound `σ ≤ k / 2` is only needed for the count/grow guards,
not for this divisibility).  That divisibility is exactly the `hd`
field required to build a `VisitSplice.Node` at `k := k, s := root`
(`AdaptiveWalshVisitTie.Node.hd : W k ^ s.level ∣ s.pref`), so under
the funded tie it supplies the root node for `Node.funded_close`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section

/-- **Root `hd`.** Every root of the actual agenda `agenda k σ` satisfies
`W k ^ root.level ∣ root.pref`, the divisibility field of `Node`. -/
theorem root_dvd {k σ : ℕ} {root : Shape}
    (hroot : root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ) :
    W k ^ root.level ∣ root.pref :=
  (AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda_root_geometry hroot).2.2

/-- The root divisibility packages into an actual `Node` at any `k`
with shape `root` (given the input/output record functions), which is
the form `Node.funded_close` consumes. -/
theorem exists_node_of_agenda_root {k σ : ℕ} {root : Shape}
    (hroot : root ∈ AdaptiveTape.SharedExecution.VisitAgendaGuard.agenda k σ)
    (x y : Fin (count (A k) root) → Record k) :
    ∃ n : Node, n.k = k ∧ n.s = root :=
  ⟨⟨k, root, root_dvd hroot, x, y⟩, rfl, rfl⟩

#print axioms root_dvd
#print axioms exists_node_of_agenda_root
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
