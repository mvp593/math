/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open InterchangeFrameExec
noncomputable section
variable {cutoff parameter : ℕ}

theorem easyStage {X Y : Type} [Codec X] [Codec Y] (f : X → Y) (hf : Easy f)
    (x : WidePacket cutoff → X)
    (h : ∃ K, ∀ i, size (x i) ≤ K * Entry.scale parameter i 100000) :
    ∃ r : FrameStage _ (fun i => send (x i)) (fun i => send (f (x i))),
      Nonempty (FieldMeter r parameter) := by
  obtain ⟨K, hK⟩ := h
  let task : BoundedTask (fun i => size (x i))
      (fun i => (send (x i)).count + size (x i))
      (fun i => send (x i)) (fun i => send (f (x i))) :=
    BoundedTask.of_time (hf.on x)
  let r : FrameStage _ (fun i => send (x i)) (fun i => send (f (x i))) :=
    FrameStage.ofBoundedTask task
  refine ⟨r, ⟨⟨?_, 0, 0, le_rfl, ?_, 1, le_rfl, 0, ?_, ?_⟩⟩⟩
  · intro i q hq
    have hc : r.calls i = [] := rfl
    rw [hc] at hq
    simp at hq
  · intro i
    have hc : r.calls i = [] := rfl
    rw [hc]
    simp
  · intro i q hq
    have hc : r.calls i = [] := rfl
    rw [hc] at hq
    simp at hq
  · obtain ⟨C, hC⟩ := FrameStage.ofBoundedTask_localCost task
    have key : ∀ a b : ℕ, (3 * a + 1) * b = a * b + a * b + a * b + b := by
      intro a b; ring
    refine ⟨C * (3 * K + 1), fun i => ?_⟩
    have hS : 1 ≤ Entry.scale parameter i 100000 := by
      unfold Entry.scale
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    have hs := hK i
    have hcount : (send (x i)).count = size (x i) := rfl
    have hbound : size (x i) + ((send (x i)).count + size (x i)) + 1
        ≤ (3 * K + 1) * Entry.scale parameter i 100000 := by
      rw [hcount, key K (Entry.scale parameter i 100000)]
      omega
    calc r.localCost i
        ≤ C * (size (x i) + ((send (x i)).count + size (x i)) + 1) := hC i
      _ ≤ C * ((3 * K + 1) * Entry.scale parameter i 100000) :=
          Nat.mul_le_mul_left C hbound
      _ = (C * (3 * K + 1)) * Entry.scale parameter i 100000 :=
          (Nat.mul_assoc C (3 * K + 1) _).symm
      _ ≤ (C * (3 * K + 1)) * Entry.allowance parameter i :=
          Nat.mul_le_mul_left _ (Entry.scale_le_allowance parameter i)

#print axioms easyStage
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
