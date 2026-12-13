/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeFrameExec
import AdaptiveNativeLedgerGeometry

/-! Match the reserve component of the sharp ledger to the emitted tape calls. -/

namespace AdaptiveTape.InterchangeFrameExec

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

noncomputable section

/-- The physical reserve schedule operates on the post-main records. Its list
agrees exactly with the ledger schedule instantiated on that same packet. -/
theorem reserveCalls_eq_nativeLedger (S : WideStageData) (i : WidePacket S.cutoff)
    (hreserve : S.reserve i = NativeLedger.frameReserve S.parameter i.1.n) :
    reserveCalls S i = NativeLedger.reserveCalls S.parameter
      (mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i))
      (S.fragment i) (S.fragmentFits i) := by
  unfold reserveCalls NativeLedger.reserveCalls NativeLedger.reserveCutList
  dsimp only
  congr 2
  have cuts_eq (n head main a b : ℕ) (h : a = b)
      (ha : head + (a + main + a) * slotWidth n head a main ≤ n)
      (hb : head + (b + main + b) * slotWidth n head b main ≤ n) :
      AdaptivePacketSlice.Cut.reserveCuts head a main (slotWidth n head a main) ha =
        AdaptivePacketSlice.Cut.reserveCuts head b main (slotWidth n head b main) hb := by
    subst b
    rfl
  congr 1
  exact cuts_eq i.1.n (S.fragment i) (interchangeArity S.parameter i.1.n)
    (S.reserve i) (NativeLedger.frameReserve S.parameter i.1.n) hreserve _ _

/-- Assemble exact call-list fidelity for the wide branch once the main calls,
fragment and reserve parent of the ledger are instantiated from the frame. -/
theorem compileWideFrame_calls_eq_ledger (S : WideStageData) (F : NativeLedger.FrameLedgerInputs)
    (hparameter : F.parameter = S.parameter)
    (p : Packet) (hp : S.cutoff < p.n)
    (hfragment : F.fragment p = S.fragment ⟨p, hp⟩)
    (hreserve : S.reserve ⟨p, hp⟩ = NativeLedger.frameReserve S.parameter p.n)
    (hparent : F.reserveParent p = mainRestored S.parameter p (S.fragment ⟨p, hp⟩)
      (S.reserve ⟨p, hp⟩) (S.fragmentFits ⟨p, hp⟩))
    (hedge : F.edgeCalls p = [])
    (hmain : F.mainCalls p = S.bankSplit.calls ⟨p, hp⟩ ++
      (S.sourceChart.calls ⟨p, hp⟩ ++ (S.predictorRepair.calls ⟨p, hp⟩ ++
        (S.pivotStage.calls ⟨p, hp⟩ ++ S.destChartRestore.calls ⟨p, hp⟩)))) :
    (compileWideFrame S).calls p = F.rates.calls p := by
  rw [compileWideFrame_calls_eq S p hp, F.rates_calls, hedge, List.append_nil, hmain]
  congr 1
  unfold NativeLedger.FrameLedgerInputs.reserveChildren
  have eq := reserveCalls_eq_nativeLedger S ⟨p, hp⟩ hreserve
  rw [eq]
  congr 1
  exacts [hparameter.symm, hparent.symm, hfragment.symm]

end

end AdaptiveTape.InterchangeFrameExec

#print axioms AdaptiveTape.InterchangeFrameExec.reserveCalls_eq_nativeLedger
#print axioms AdaptiveTape.InterchangeFrameExec.compileWideFrame_calls_eq_ledger
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
