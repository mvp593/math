/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSceneInputs
import AdaptiveNativeStageLeft
import AdaptiveNativeStageEasy
import AdaptiveNativeStageMeter

namespace AdaptiveTape.NativeLiveFrame.Radices.Stock
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeFrameExec
noncomputable section
variable {cutoff parameter : ℕ} {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
variable {x : Stock cutoff parameter X} {y : Stock cutoff parameter Y}

theorem route (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y)
    (f : X → Y) (hf : Easy f) (he : ∀ i, f (x.get i) = y.get i) : x.Acts y := by
  obtain ⟨r,⟨hr⟩⟩ := easyStage f hf _ x.paid
  exact ⟨r.castOutput (fun i => congrArg send (he i)),hr.park (fun _ => rfl)
    ⟨0,fun _ => Nat.le_add_right _ _⟩⟩

theorem Acts.keep (h : x.Acts y) (z : Stock cutoff parameter Z) :
    (x.pair z).Acts (y.pair z) := by
  obtain ⟨r,⟨hr⟩⟩ := h
  let t := r.onLeft (fun i => send (z.get i))
  refine ⟨t,hr.park (fun _ => rfl) ?_⟩
  obtain ⟨K,hK⟩ := x.paid
  obtain ⟨L,hL⟩ := y.paid
  obtain ⟨M,hM⟩ := z.paid
  refine ⟨K+L+M+100,fun i => (r.onLeft_localCost (fun j => send (z.get j)) i).trans ?_⟩
  change r.localCost i + size (z.get i) + size (x.get i) + size (y.get i) + 100 ≤ _
  have hp : 1 ≤ Entry.scale parameter i 100000 := Nat.mul_pos (by omega) (by positivity)
  have hx := hK i; have hy := hL i; have hz := hM i
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul K]; omega

#print axioms route
#print axioms Acts.keep
end
end AdaptiveTape.NativeLiveFrame.Radices.Stock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
