/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLiveEdges
import AdaptiveNativeStrokeSeries

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {c t e : ℕ} {H : Ready c t} {I X M A : Type} [Codec X] [Codec M] [Codec A]
  {w : I → WidePacket c} {x : I → X} {ctx : I → M} {n : I → ℕ}
  {l r : I → List (List A)} {mark : I → Tally}

theorem Series.stitchPair
    (a : Series H w e x (fun i => (l i,ctx i,mark i)) n)
    (b : Series H w e x (fun i => (r i,ctx i,mark i)) n) :
    Series H w e x (fun i => (ctx i,(stitch (l i,r i,mark i)).flatten)) (fun i => n i + n i) := by
  have start : NativeAstraChart.Fits (fun i => budget t e (w i)) (fun i => size (x i)) := by
    obtain ⟨_,p,_⟩ := a; exact p.start
  obtain ⟨ps,p,h⟩ := a.pair b
  have q := p.pre (fun z => (z,z)) (by fun_prop) start (fun _ => rfl)
  refine ⟨ps, q.post (fun z => (z.1.2.1,(stitch (z.1.1,z.2.1,z.1.2.2)).flatten)) ?_,h⟩
  exact Easy.fst.sndCompose.fstCompose.pair (((Easy.fst.fstCompose.pair
    (Easy.snd.fstCompose.pair Easy.fst.sndCompose.sndCompose)).compose stitch_easy).compose Easy.flatten)

theorem Series.output {Y : Type} [Codec Y] {y z : I → Y} (p : Series H w e x y n)
    (h : ∀ i, y i = z i) : Series H w e x z n := funext h ▸ p

#print axioms Series.stitchPair
#print axioms Series.output
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
