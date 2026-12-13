/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSeries

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice.Series
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 512
variable {c t e f : ℕ} {H : Ready c t} {I X Y C M : Type}
  [Codec X] [Codec Y] [Codec C] [Codec M] {w : I → WidePacket c}
  {x : I → X} {y : I → Y} {n : I → ℕ}

theorem promote (a : Series H w e x y n) (h : e ≤ f) : Series H w f x y n := by
  obtain ⟨ps,r,k⟩ := a
  refine ⟨ps,r.reprice ?_,k⟩
  apply (NativeAstraChart.Fits.budget _).mono
  intro i
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) h)

theorem finish (a : Series H w e x y n) :
    NativeAstraChart.Fits (fun i => budget t e (w i)) (fun i => size (y i)) := by
  obtain ⟨_,r,_⟩ := a
  exact r.finish

/-- The clock stored alongside the previous output can be read by the next
route while remaining on tape for all following tables and routes. -/
theorem nextInput {ctx : I → M} {carry : I → C}
    (a : Series H w e x (fun i => (y i,ctx i,carry i)) n) :
    NativeAstraChart.Pass (fun i => budget t e (w i)) (fun i => (y i,ctx i,carry i))
      (fun i => (ctx i,y i,ctx i,carry i)) :=
  NativeAstraChart.Pass.easy a.finish (fun z : Y × M × C => (z.2.1,z)) (by fun_prop)

#print axioms promote
#print axioms finish
#print axioms nextInput
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice.Series
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
