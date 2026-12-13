/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintTicks

/-! Outer stage schedule and sweep trace. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire
open NativeAstraChart.OpenFold NativeFourier InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 512
variable {I : Type} (A : Score I) (i : I) (x : A.Data i)

abbrev S := (A.b i).stages

def visit (s : Fin (A.S i)) : Stroke A := ⟨i,s,x⟩

def keep : SoloState := (A.context i,residueBuffer x)

def motions : NativeAstraChart.OpenFold.Path (@Stroke.initial _ A) Stroke.final where
  start := A.keep i x
  schedule := Track.line (A.visit i) ((A.b i).tick (p := A.p i) (A.size i)) x
  finish := A.keep i ((A.b i).sweep (A.size i) x)
  valid := Track.valid (A.visit i) ((A.b i).tick (p := A.p i) (A.size i)) x (A.keep i) (fun _ _ => rfl) (fun _ _ => rfl)

theorem scripts : (A.motions i x).schedule.map Stroke.tickets = (A.page i).stages :=
  Track.tickets (A.visit i) ((A.b i).tick (p := A.p i) (A.size i)) x Stroke.tickets
    (fun s => (A.visit i x s).tickets) (fun _ _ => rfl)

theorem parent {u : Stroke A} (hu : u ∈ (A.motions i x).schedule) : u.i = i := by
  obtain ⟨_,_,rfl⟩ := Track.from_line (A.visit i) ((A.b i).tick (p := A.p i) (A.size i)) x hu
  rfl

theorem count : (A.motions i x).schedule.length = (A.b i).stages :=
  Track.length (A.visit i) ((A.b i).tick (p := A.p i) (A.size i)) x

#print axioms motions
#print axioms scripts
#print axioms parent
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
