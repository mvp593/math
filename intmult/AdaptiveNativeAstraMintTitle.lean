/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMeta
import AdaptiveNativeAstraMintSheet
import AdaptiveNativePhysicalWire

/-! Specialize the entire schedule to the production clock, fetching all
geometric data and prime from the same physical stride-stage context. -/
namespace AdaptiveTape.NativeSite.AstraMint.ReadyMint
open OAI.Computability.IntegerMultiplication Code Bits Carry
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open NativeAstraChart.Slab.Setup NativeAstraChart
open NativeFourier InterchangeFrameExec AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

abbrev plan := physicalPlan H

def page (i : WidePacket cutoff) : Page where
  m := (plan H i).B.m
  arity := (plan H i).B.arity
  p := Batch.modulus parameter i
  prime := (modulus_spec parameter i).1
  small := by rw [Nat.add_comm]; exact physical_prime H i
  P := (plan H i).B.P
  S := (plan H i).B.S
  pre := (plan H i).B.pre
  post := (plan H i).B.post

theorem title : Makes H.clock.radices (fun i => (page H i).title) := by
  let D := H.clock.radices
  let f := fun z : Radices.Meta => (z.1.2.2.1,z.1.2.1)
  have h : Makes D (fun i => f (D.context i)) := Pass.easy (meta_paid D) f (by unfold f; fun_prop)
  refine ((Meta.widths D).pair h).eq ?_
  intro i
  unfold Page.title page
  dsimp only
  rw [Batch.modulus,value_stagePrimeWord]
  rfl

theorem size (i : WidePacket cutoff) : (page H i).N = Meta.N H.clock.radices i := by
  change (plan H i).B.N = _
  rw [(plan H i).size,← (plan H i).length]
  exact NativeAstraChart.Layout.length _

theorem sizePaid : NativeAstraChart.Fits (scale (parameter := parameter))
    (fun i => (page H i).N) :=
  (Meta.slotsFits H.clock.radices).mono (fun i => (size H i).le)

#print axioms title
#print axioms sizePaid
end
end AdaptiveTape.NativeSite.AstraMint.ReadyMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
