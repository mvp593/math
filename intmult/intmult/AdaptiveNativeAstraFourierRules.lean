/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierMeasuring
import AdaptiveNativeRoomDomain
import AdaptiveNativeAstraSolveUniform

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Staff
open OAI.Computability.NearSquareRoot Space
open NativeGood NativeStrideAssemblyPrice NativeLiveFragment InterchangeFrameExec.WideRectBridge
set_option maxHeartbeats 900000
variable {I X : Type} [Codec X] {R N : I → ℕ} {x : I → X}

theorem rooms {s : I → Tape} (h : Fast R N x (fun i => shape (s i)))
    (hs : ∀ i, ∀ y ∈ shape (s i), 2 ≤ y.length) (c : Cost R N (fun i => room (s i))) :
    Makes R N x (fun i => room (s i)) := by
  obtain ⟨t,r,ht,ht',hr'⟩ := roomTally_linear_bounded
  have d := (Cost.add h.finish c.unary).add (Cost.const _ _ 1)
  refine (h.thenDo (Fast.bounded ((d.times 430).mono ?_) ((d.times 435).mono ?_)
    (ht.on (fun i => shape (s i))))).eq (fun i => room_shape _)
  · intro i; simpa only [room_shape] using ht' _ (hs i)
  · intro i; simpa only [room_shape] using hr' _ (hs i)

theorem scales {m : I → ℕ} (h : Makes R N x m) (d : Dom R m) (e : ∀ i, R i = rows (m i)) :
    Makes R N x R := by
  let r : Regime I := {
    scale := overhead R N
    header := fun i => send (tally (m i))
    gauge := by
      have h' := d.sub (show Dom (overhead R N) R from (Dom.base _).mono (fun _ => Nat.le_add_right ..))
      simp only [show ∀ a : Tally, (send a).count = size a from fun a => rfl,size_tally,tally_length]
      exact ((Dom.const _ 2).mul h').add (Dom.const _ 1) }
  have hm : Realizes r m := Regime.self
  have hr : Dom r.scale (fun i => NativeLarge.largeR (m i)) :=
    (Dom.base _).mono (fun i => (e i).symm.le.trans (Nat.le_add_right ..))
  have out : r.Has (fun i => tally (NativeLarge.largeR (m i))) := largeRows hm hr
  have q : Makes R N (fun i => tally (m i)) (fun i => rows (m i)) := setup_task (r := r) rfl out
  exact (h.thenDo q).eq (fun i => congrArg tally (e i).symm)

theorem lens {l w : I → ℕ} (h : Fast R N x (fun i => List.replicate (l i) (tally (w i))))
    (hl : ∀ i, 0 < l i) : Makes R N x (fun i => l i*w i) ∧ Makes R N x w := by
  have count : Makes R N x l := by
    refine (h.thenDo (Fast.easy h.finish Easy.identity.ruler)).eq ?_
    intro i; simp [tally,ruler,List.map_const']
  have total : Makes R N x (fun i => l i*w i) := by
    refine (h.thenDo (Fast.easy h.finish Easy.flatten)).eq ?_
    intro i
    rw [← recover_tally (List.replicate (l i) (tally (w i))).flatten]
    congr 1
    rw [flat_length (w := w i) _,List.length_replicate]
    intro y hy; rw [(List.mem_replicate.mp hy).2,tally_length]
  exact ⟨total,(Makes.div total count).eq (fun i => congrArg tally (Nat.mul_div_cancel_left _ (hl i)))⟩

#print axioms rooms
#print axioms scales
#print axioms lens
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
