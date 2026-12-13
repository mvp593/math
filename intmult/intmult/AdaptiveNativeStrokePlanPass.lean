/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePlanFee
import AdaptiveNativeStrokeBaseHeader
import AdaptiveNativeStrokeBaseRoom
import AdaptiveNativeStrokeMintedMinor
import AdaptiveNativeStrokeAllowance
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeStrokeHeader
import AdaptiveNativeAstraMintRequest

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code Filter
open OAI.Computability.NearSquareRoot Space
open NativeSite.AstraMint ReadyMint NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec
open NativeAstraChart NativeAstraChart.Layout NativeAstraChart.Slab.Setup NativeAstraChart.Slab.Wing
open NativeAstraChart.Slab.Wing.Group.Slice StrokeBaseRoomSlim44 StrokeBaseHeaderSlim45
noncomputable section
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

def fullJob (i : WidePacket cutoff) : StrokeRank.PlanJob :=
  { packetJob H i with f := f (Jb H i) }

theorem makePlan : NativeAstraChart.Pass (budget parameter 1) H.clock.radices.context
    (fun i => planHeader (fullJob H i)) := by
  have corePass : NativeAstraChart.Pass (budget parameter 1) H.clock.radices.context
      (fun i => smallPart (packetJob H i)) :=
    BoundedTask.mono (projection H) (ReadyMint.grow 1) (ReadyMint.grow 1)
  have arity : NativeAstraChart.Pass (budget parameter 1) H.clock.radices.context
      (fun i => tally (packetJob H i).m) := by
    have a := NativeAstraChart.Pass.easy (meta_paid H.clock.radices)
      (fun q : Radices.Meta => q.1.2.1) (by fun_prop)
    exact BoundedTask.mono a (ReadyMint.grow 1) (ReadyMint.grow 1)
  exact arity.pair ((base_pass H).pair corePass)

/-- No control string or numeric advice is supplied by the caller. -/
theorem planPass {Y : Type} [Codec Y] {g : Tally × Tally × Core → Y} (hg : Poly g) :
    ∃ e, ∀ᶠ t in atTop, ∀ᶠ c in atTop, ∀ h : Ready c t,
      NativeAstraChart.Pass (budget t e) h.clock.radices.context
        (fun i => g (planHeader (fullJob h i))) := by
  obtain ⟨d,price⟩ := planFee hg
  have run := price (id : StrokeRank.PlanJob → StrokeRank.PlanJob)
    (N := fun j => (2^j.f)^d) (fun _ => le_rfl)
  obtain ⟨e,req⟩ := ReadyMint.request run
  refine ⟨e+1,?_⟩
  filter_upwards [eventually_pow_le_T d] with t ht
  filter_upwards [ht] with c hc
  intro h
  have r := req h id (fullJob h) (fun _ => le_rfl) (fun i =>
    (hc h i).trans ((Nat.le_mul_of_pos_left _ (blocks_pos (Jb h i)).1).trans
      (StrokeAllowance.PT_le_NN h i)))
  exact (NativeAstraChart.Pass.promote (w := id) (makePlan h) (Nat.le_add_left 1 e)).trans
    (NativeAstraChart.Pass.promote (w := id) r (Nat.le_succ e))

#print axioms makePlan
#print axioms planPass
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
