/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCombineRun
import AdaptiveNativeStrokeFanMix

namespace AdaptiveTape.NativeSite.AstraMint.Score
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier NativeLabelWire
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 512
variable {I : Type} {J : I → Type} (A : ∀ i, Score (J i))

/-- One bias row and one row per query, supplied exactly once, without any
externally replicated bank or auxiliary clocks. -/
theorem portRun (s : ∀ i, Stroke (A i)) (x : ∀ i, (s i).Data)
    (y : ∀ i, Fin (s i).B.m → (s i).Data) {N n : I → ℕ}
    (hn : ∀ i, (A i).n (s i).i ≤ N i)
    (len : Dom (fun i => (s i).B.R) (fun i => (s i).B.m)) (width : Dom (fun i => (s i).B.R) n)
    (count : ∀ i, Code.ruler ((A i).context (s i).i).2 = tally (n i))
    (seed : I → Buffer) (row : ∀ i, Fin (s i).B.m → Buffer)
    (ctx : Fits (fun i => (s i).B.R) N (fun i => (A i).context (s i).i))
    (bias : Fits (fun i => (s i).B.R) N seed)
    (data : Fits (fun i => (s i).B.R) N (fun i => List.ofFn (row i)))
    (sx : ∀ i, residueBuffer (x i) = Fast.fan (n i) (seed i))
    (sy : ∀ i j, residueBuffer (y i j) = Fast.fan (n i) (row i j))
    (get : SoloState → Buffer) (eg : Easy get) (result : I → Buffer)
    (out : ∀ i, get ((A i).context (s i).i,residueBuffer ((s i).combine (x i) (y i)).output) = result i) :
    Fast (fun i => (s i).B.R) N
      (fun i => (((A i).context (s i).i,(s i).tickets),seed i,List.ofFn (row i))) result := by
  have task := combineRun A s x y hn
  have fit := (ctx.pair (task.start.easy Easy.snd.fstCompose)).pair (bias.pair data)
  have context := Fast.easy fit Easy.fst.fstCompose
  have size := (Fast.easy fit (Easy.ruler Easy.fst.fstCompose.sndCompose)).eq count
  have prep := Fast.fanMix (fun i => (s i).key) seed row len width size
    (Fast.easy fit Easy.fst.sndCompose) (Fast.easy fit Easy.snd.fstCompose) (Fast.easy fit Easy.snd.sndCompose)
  have full := context.pair ((prep.eq (y' := fun i => (List.ofFn (fun j : Fin (s i).B.m =>
    ((s i).key j.succ,residueBuffer (y i j))), (s i).tickets,residueBuffer (x i)))
    (fun i => by simp only [sx,sy]; rfl)).thenDo task)
  exact (full.thenDo (Fast.easy full.finish eg)).eq out

#print axioms portRun
end
end AdaptiveTape.NativeSite.AstraMint.Score
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
