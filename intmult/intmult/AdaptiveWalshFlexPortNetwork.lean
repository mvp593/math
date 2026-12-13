/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexNetwork
import AdaptiveWalshFlexFreeTransfer
import AdaptiveWalshFlexGateAt
import AdaptiveWalshFlexChargeCharts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Film
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024
variable {k : ℕ}

def firstPort : WingsAt := fun k f v =>
  if h : v ∈ bitSources f.val then (Port.sourceEnd f h 0).front else blank (A k)

def lastPort : WingsAt := fun k f w =>
  if h : w ∈ bitTargets f.val then (Port.targetEnd f h 0).back else blank (A k)

def bridgePort : Free.Bridges := fun k f i =>
  if h : i.src ∈ bitSources f.val ∧ i.dst ∈ bitTargets f.val then
    FreeEnd.bridge (Port.targetEnd f h.2 i.1) (Port.sourceEnd f h.1 i.1) else blank (A k)

def ports : Network := ⟨Port.enter,Port.leave,firstPort,bridgePort,lastPort⟩

theorem ports_transfer (f : Rect k) (i : Cross k)
    (hv : i.src ∈ bitSources f.val) (hw : i.dst ∈ bitTargets f.val) :
    (ports.last k f i.dst).mat * ((Port.targetEnd f hw 0).fourier *
      ((ports.bridge k f i).mat * (Port.sourceEnd f hv 0).fourier)) *
      (ports.first k f i.src).mat = Film.Port.transfer k i.1 i.dst i.src := by
  simp only [ports,firstPort,lastPort,bridgePort,dif_pos hv,dif_pos hw,dif_pos (And.intro hv hw)]
  exact Port.free_transfer f hw hv i.1

#print axioms ports_transfer
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
