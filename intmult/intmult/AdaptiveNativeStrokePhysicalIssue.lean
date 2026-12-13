/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeSlotPlan
import AdaptiveNativeAstraPivotPhysical

namespace AdaptiveTape.StrokeMinor.PhysicalIssue
open NativeSite.AstraMint OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeFourier
open NativeAstraChart NativeAstraChart.Slab Walk Wing.Group Slice Wing
open NativeStrideGather AstraPivot.Physical ReadyMint StrokeMicro AdaptiveNativeStrokeSlotPlan
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

def widthOf (param : ℕ) (w : WidePacket cutoff) :=
  Interchange.hammingReserve (Mod (parameter := param) w) (AstraPivot.Physical.k param w)

theorem slotPlan_ordinal (g : Atom H i) :
    Slice.slotPlan H i g = g.calls.map (BasicWire.ordinal (widthOf parameter i)) := by
  rw [slotPlan_eq_calls_map_paidPair]
  have h : widthOf parameter i = Layout.a (Jb H i) := (reserve_eq H i).symm
  apply List.map_congr_left
  intro w _
  rw [h]
  cases w <;> rfl

def raw (g : Atom H i) : BasicWire.RawIssue :=
  (g.calls.map (BasicWire.ordinal (widthOf parameter i)),ScanRaw.rawScans g)

def process {X : Type} (rho : ScanRaw.Raw → X) (r : BasicWire.RawIssue) :=
  (((score H).context i,r.1),r.2.map rho)

/-- Decoding may depend on the current packet, which determines both radix and shape. -/
theorem map_issue {X : Type} [Codec X] (key : ∀ i, Micro H i → X) (rho : ScanRaw.Raw → X)
    (ok : ∀ s : Micro H i, rho (ScanRaw.rawScan s) = key i s) (gs : List (Atom H i)) :
    gs.map (Slice.issue H key i) = (gs.map (raw H i)).map (process H i rho) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  have eq : (scans g).map (key i) = (ScanRaw.rawScans g).map rho := by
    unfold ScanRaw.rawScans
    rw [List.map_map]
    exact List.map_congr_left (fun s _ => (ok s).symm)
  simp only [Function.comp_apply,Slice.issue,process,raw,slotPlan_ordinal,eq]

#print axioms slotPlan_ordinal
#print axioms map_issue
end
end AdaptiveTape.StrokeMinor.PhysicalIssue
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
