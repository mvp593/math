/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMergePost

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

structure Measured {out : WidePacket cutoff → Tree}
    (r : FrameStage (WidePacket cutoff) D.entry.labels out) where
  contract : ∀ i q, q ∈ r.calls i → q.n * interchangeArity parameter i.val.n ≤ i.val.n
  degree : ℕ
  total : ℝ
  nonneg : 0 ≤ total
  sum : ∀ i, ((r.calls i).map (fun q => (packetVolume q : ℝ))).sum ≤
    total * (2 + packetLogWidth i.val)^degree * NativeLedger.frameTheta parameter i.val.n *
      (packetVolume i.val : ℝ)
  single : ℝ
  one : 1 ≤ single
  exp : ℕ
  each : ∀ i q, q ∈ r.calls i → (packetVolume q : ℝ) ≤
    single * (2 + packetLogWidth i.val)^exp * (packetVolume i.val : ℝ)
  ordinary : ∃ K : ℕ, ∀ i, r.localCost i ≤ K * Entry.allowance parameter i

theorem charge_loaded (r : D.Loaded) (h : D.Measured r) :
    Nonempty (D.Charge (D.entry.closeMarked (D.restore r))) := by
  refine ⟨⟨?_,h.degree,h.total,h.nonneg,?_,h.single,h.one,h.exp,?_,D.restore_cost r h.ordinary⟩⟩
  · intro i q; rw [D.restore_calls]; exact h.contract i q
  · intro i; rw [D.restore_calls]; exact h.sum i
  · intro i q; rw [D.restore_calls]; exact h.each i q

#print axioms charge_loaded
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
