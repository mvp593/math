/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeColumnPrice
import AdaptiveNativeStrokeMixPort

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
noncomputable section
set_option maxHeartbeats 170000
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512

def Channel := Σ c : ℕ, Σ t : ℕ, Σ p : PLift (Ready c t), Σ s : Here p.down,
  Column p.down s.i × (Fin (m (Jb p.down s.i)) → Column p.down s.i)

namespace Channel
variable (v : Channel)
abbrev t := v.2.1
abbrev h := v.2.2.1.down
abbrev s := v.2.2.2.1
abbrev x := v.2.2.2.2.1
abbrev y := v.2.2.2.2.2
abbrev packet := BankJob.atPacket v.h v.s.i
abbrev R := W v.t v.s.i
abbrev V := workingVolume v.h v.s.i
abbrev num := m (Jb v.h v.s.i)
abbrev copies := cols (Jb v.h v.s.i)
abbrev task := mixWork v.h v.s v.x v.y

def seed := (register v.h v.s.i v.x).code
def row (j : Fin v.num) := (register v.h v.s.i (v.y j)).code
def result := (register v.h v.s.i (columnMix v.h v.s v.x v.y)).code

def input := (((score v.h).context v.s.i,v.s.tickets),v.seed,List.ofFn v.row)

theorem length : Dom R num := BankJob.arityDom.map packet
theorem width : Dom R copies := BankJob.colsDom.map packet

#print axioms length
#print axioms width
end Channel
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
