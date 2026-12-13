/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLoad
import AdaptiveNativeFlatRun

/-! Each bit is a separate field element. The original record width is
therefore a spectator, not a parameter of the arithmetic kernel. -/
namespace AdaptiveTape.NativeLabelWire
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativePacketSignedStage NativeTileInject NativeStrideGather NativeLiveFrame
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
noncomputable section

abbrev Marks := List ((Tally × Tally) × List Tally)
abbrev Buffer := List (List Word)
def marks (ls : List Label) : Marks := ls.map fun l => (l.1,l.2.map (fun r => tally r.length))
def bits (ls : List Label) : List Bool := (ls.map Prod.snd).flatten.flatten
def inject (bs : List Bool) : Buffer := bs.map (fun b => [bitWord b])
def wire (ls : List Label) := (marks ls,inject (bits ls))

theorem inject_easy : Easy inject := (Easy.finite _).mapping

theorem bits_easy : Easy bits := (Easy.snd.mapping.compose Easy.flatten).compose Easy.flatten

theorem marks_easy : Easy marks := by
  have h : Easy (fun r : List Bool => tally r.length) := by
    have e : Easy (fun r : List Bool => ruler r) := by fun_prop
    have he (r : List Bool) : ruler r = tally r.length := by simp [ruler,List.map_const',tally]
    simpa only [he] using e
  exact (Easy.fst.pair (Easy.snd.compose h.mapping)).mapping

theorem wire_easy : Easy wire := marks_easy.pair (bits_easy.compose inject_easy)

variable {cutoff parameter : ℕ}
def fieldTree (D : Radices cutoff parameter) (j : WidePacket cutoff → StrideStage cutoff parameter)
    (i : WidePacket cutoff) := Tree.fork (D.geometry.regime.header i)
      (send (wire (strideLabels (j i))))

#print axioms wire_easy
end
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
