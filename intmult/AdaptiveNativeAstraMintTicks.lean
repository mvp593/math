/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintScore
import AdaptiveNativeAstraMintTrack

/-! The exact path of inner queries and its compact, data-independent
schedule. Live state consists of the meta stock and two canonical banks. -/
namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire
open NativeAstraChart NativeAstraChart.OpenFold NativeFourier InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 512
variable {I : Type} {A : Score I}

abbrev PairState := Radices.Meta × Buffer × Buffer
abbrev SoloState := Radices.Meta × Buffer

namespace Beat
variable (v : Beat A)

def source : PairState := (A.context v.i,v.start)
def target : PairState := (A.context v.i,v.finish)
end Beat

namespace Stroke
variable (u : Stroke A)

abbrev Q := (A.b u.i).m + 1
abbrev Data := A.Data u.i

def tag (z : u.Data) (q : Fin u.Q) : Beat A := ⟨u,q,z⟩

def add (z : u.Data) (q : ℕ) : u.Data := z +
  (A.b u.i).answer (A.size u.i) u.x u.s.val q

def store (z : u.Data) : PairState :=
  (A.context u.i,residueBuffer u.x,residueBuffer z)

def initial : SoloState := (A.context u.i,residueBuffer u.x)

def result : u.Data := (A.b u.i).tick (A.size u.i) u.x u.s.val

def final : SoloState := (A.context u.i,residueBuffer u.result)

def tickets := List.ofFn (fun q : Fin u.Q => (A.page u.i).ticket u.s.val q.val)

def path : NativeAstraChart.OpenFold.Path (@Beat.source _ A) Beat.target where
  start := u.store 0
  schedule := Track.line u.tag u.add 0
  finish := u.store u.result
  valid := Track.valid u.tag u.add 0 u.store (fun _ _ => rfl) (fun _ _ => rfl)

theorem script : u.path.schedule.map Beat.ticket = u.tickets :=
  Track.tickets u.tag u.add 0 Beat.ticket (fun q => (A.page u.i).ticket u.s.val q.val) (fun _ _ => rfl)

theorem length : u.path.schedule.length = u.Q := Track.length u.tag u.add 0

theorem parent {v : Beat A} (hv : v ∈ u.path.schedule) : v.i = u.i := by
  obtain ⟨_,_,rfl⟩ := Track.from_line u.tag u.add 0 hv
  rfl

#print axioms path
#print axioms script
#print axioms parent
end Stroke
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
