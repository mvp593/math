/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose
import AdaptiveNativeRepairWidth
import AdaptiveNativeRepairPrice

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeRetarget NativeStrideGather
open AdaptiveTape.NativeLiveFrame AdaptiveTape.InterchangeFrameExec

noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ}

/-- Logarithmic-width repair price: if `B` represents the changed stride
labels and each `(B i).w` is at most `clog₂ (interchangeArity + 2) + 2`,
then `B` is repairable at `Repair.Data.exponent`.  The pow bound needed by
`repairable_of_paid_pow` is exactly `exists_pow_clog_add_le` with
`m = interchangeArity parameter i.1.n` (the `+5` shift in that lemma is
`1 + (· + 2) + 2`, i.e. the `1 + w + 2` in `Repair.Data.cost`). -/
theorem repairable_log (D : Radices cutoff parameter)
    (B : WidePacket cutoff → Repair.Data)
    (hreads : ∀ i, (B i).Represents (bits (strideLabels (D.changed i))))
    (hwidth : ∀ i, (B i).w ≤
      Nat.clog 2 (interchangeArity parameter i.1.n + 2) + 2) :
    D.Repairable Repair.Data.exponent B := by
  obtain ⟨K, hK⟩ :=
    AdaptiveTape.NativePairLoop.Path.exists_pow_clog_add_le Repair.Data.exponent
  refine AdaptiveTape.NativePairLoop.Path.repairable_of_paid_pow D hreads ⟨K, fun i => ?_⟩
  have hcomm : interchangeArity parameter i.1.n + 2
      = 2 + interchangeArity parameter i.1.n := by omega
  have hw := hwidth i
  rw [hcomm] at hw
  have hbound := hK (interchangeArity parameter i.1.n)
  rw [hcomm] at hbound
  have hmono : (1 + (B i).w + 2) ^ Repair.Data.exponent
      ≤ (1 + (Nat.clog 2 (2 + interchangeArity parameter i.1.n) + 2) + 2)
        ^ Repair.Data.exponent :=
    Nat.pow_le_pow_left (by omega) _
  exact hmono.trans hbound

#print axioms repairable_log

end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
