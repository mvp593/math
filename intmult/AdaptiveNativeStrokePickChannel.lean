/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDenseDot
import AdaptiveNativeStrokeTaggedCall
import OAI.Computability.IntegerMultiplication.Code.Pace

namespace AdaptiveTape.NativeSite.AstraMint.Fast
open OAI.Computability.IntegerMultiplication Code Staff
open StrokeMinor.LinearRows NativeLabelWire
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

variable {I X : Type} [Codec X] {R N n : I → ℕ} {x : I → X}

theorem pullRows {bank : I → Banks} (idx : ∀ i, Fin (n i) → Tally)
    (len : Dom R n) (data : Fast R N x bank) (picks : Fast R N x (fun i => List.ofFn (idx i))) :
    Fast R N x (fun i => List.ofFn fun j => Iter.pick [] (bank i,idx i j)) := by
  have fit : Fits (fun u : Across n => R u.1) (fun u => N u.1)
      (fun u => (bank u.1,idx u.1 u.2)) :=
    (data.finish.pull Sigma.fst).pair ((Cost.mono (picks.finish.pull Sigma.fst))
      (fun u => (size_bel (List.mem_ofFn.mpr ⟨u.2,rfl⟩)).le))
  exact sharedStream (n := n) (x := fun u => idx u.1 u.2)
    (y := fun u => Iter.pick [] (bank u.1,idx u.1 u.2)) len data picks (Fast.easy fit (Iter.facile []))

def biasAt (q : Bool × Banks × Tally) := bif q.1 then Iter.pick [] q.2 else zeroSeed q.2.1

theorem biasAt_easy : Easy biasAt := Easy.ifst (Easy.fst.compose zeroSeed_easy) (Iter.facile [])

theorem pullChannel {bank : I → Banks} {H : Type} [Codec H] {header : I → H}
    (direct : I → Bool) (bias : I → Tally) (idx : ∀ i, Fin (n i) → Tally)
    (len : Dom R n) (data : Fast R N x bank) (head : Fast R N x header)
    (picks : Fast R N x (fun i => (direct i,bias i,List.ofFn (idx i)))) :
    Fast R N x (fun i => (header i,biasAt (direct i,bank i,bias i),
      List.ofFn fun j => Iter.pick [] (bank i,idx i j))) := by
  have a := picks.thenDo (Fast.easy picks.finish Easy.fst)
  have b := picks.thenDo (Fast.easy picks.finish Easy.snd.fstCompose)
  have q := a.pair (data.pair b)
  exact head.pair ((q.thenDo (Fast.easy q.finish biasAt_easy)).pair
    (pullRows idx len data (picks.thenDo (Fast.easy picks.finish Easy.snd.sndCompose))))

#print axioms pullChannel
end
end AdaptiveTape.NativeSite.AstraMint.Fast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
