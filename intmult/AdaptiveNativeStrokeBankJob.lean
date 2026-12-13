/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeContextPrice
import AdaptiveNativeStrokeReadyWidth
import AdaptiveNativeStrokeAllowance

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot.Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open ReadyMint StrokeReadyWidth
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512

/-- A packet, before either asymptotic parameter has been fixed. -/
def BankJob := Σ c : ℕ, Σ t : ℕ, PLift (Ready c t) × WidePacket c
namespace BankJob
variable (u : BankJob)
abbrev H := u.2.2.1.down
abbrev i := u.2.2.2
abbrev j := Jb u.H u.i
abbrev R := W u.2.1 u.i
abbrev V := workingVolume u.H u.i
abbrev prime := Mod (parameter := u.2.1) u.i
abbrev exponent := AstraPivot.Physical.k u.2.1 u.i
abbrev width := hammingReserve u.prime u.exponent
abbrev ctx := u.H.clock.radices.context u.i
abbrev atom := Atom u.H u.i
abbrev op := Instr u.H u.i
abbrev script := explicit u.H u.i

theorem pt : P u.j * T u.j ≤ u.V :=
  (StrokeAllowance.PT_le_NN u.H u.i).trans (Nat.le_add_right _ _)

theorem contextFits : Fits R V ctx :=
  (Cost.vol R V).mono (fun _ => Nat.le_add_left _ _)

theorem widthDom : Dom R width := by
  obtain ⟨C,d,h⟩ := width_le_readyW
  refine ⟨d,C,fun v => ?_⟩
  unfold width
  rw [← StrokePrefixDom.card_axis]
  exact h v.H v.i

theorem arityDom : Dom R (fun v => m v.j) := by
  refine ⟨1,1,fun v => ?_⟩
  simp only [pow_one,one_mul]
  exact (NativePrice.le_largeR (physicalArity v.H v.i)).trans (Nat.le_succ _)

theorem spanDom : Dom (fun z : Sigma atom => z.1.R)
    (fun z => (StrokeMicro.scans z.2).length) := by
  obtain ⟨C,d,h⟩ := scans_length_le_readyW
  exact ⟨d,C,fun z => h z.1.H z.1.i z.2⟩

theorem scriptDom : Dom (fun z : Sigma op => z.1.R)
    (fun z => (z.1.script z.2).length) := by
  obtain ⟨C,d,h⟩ := explicit_length_le_readyW
  exact ⟨d,C,fun z => h z.1.H z.1.i z.2⟩

#print axioms pt
#print axioms contextFits
#print axioms widthDom
#print axioms arityDom
#print axioms spanDom
#print axioms scriptDom
end BankJob
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
