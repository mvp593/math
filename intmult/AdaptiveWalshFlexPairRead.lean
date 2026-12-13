/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChainRead
import AdaptiveWalshFlexPortNetwork

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix Film
noncomputable section
set_option maxHeartbeats 380000
variable {a k h : ℕ}

theorem free_action (f : Rect k) (i : Cross k)
    (hv : i.src ∈ bitSources f.val) (hw : i.dst ∈ bitTargets f.val) (x : Line k h) :
    (ports.last k f i.dst).act (spineQ (generatedTargetAxes f i.dst)
      ((ports.bridge k f i).act (spineQ (generatedSourceAxes f i.src)
        ((ports.first k f i.src).act x)))) = Port.action k i.1 i.dst i.src x := by
  exact Port.chain_read (ports.last k f i.dst) (ports.bridge k f i) (ports.first k f i.src)
    (generatedTargetAxes f i.dst) (generatedSourceAxes f i.src) (Film.Port.transfer k i.1 i.dst i.src)
    _ _ (Port.target_local f hw) (Port.source_local f hv) (ports_transfer f i hv hw) x

#print axioms free_action
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
