/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPass
import AdaptiveNativeThinParams
import AdaptiveNativeSlimBanks
import AdaptiveNativeAstraFourierPlan
import AdaptiveNativeAstraFourierSweep

namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {c : Clock cutoff parameter}

local instance packet (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

theorem physical_prime (H : Ready cutoff parameter) (i : WidePacket cutoff) :
    Batch.modulus parameter i ≤ (physicalPlan H i).B.m + 2 := by
  rw [Batch.modulus,value_stagePrimeWord]
  exact framePrime_le_two_add_arity (clock_arity_ge_fourteen H.clock i)

namespace Plan
variable (l : (i : WidePacket cutoff) → Plan c i)

def swept (x : Family c) (i : WidePacket cutoff) : Buffer :=
  residueBuffer ((l i).B.sweep (p := Batch.modulus parameter i) (l i).size (x i))

def repaired (i : WidePacket cutoff) : Buffer × Buffer :=
  (l i).B.solveBanks (p := Batch.modulus parameter i) (l i).size (predict l (input l) i) (input l i)

theorem swept_eq (x : Family c) (i : WidePacket cutoff) :
    swept l x i = (stored l (predict l x)).get i := by
  simp only [swept,Batch.sweep_eq,stored,Values.stored,predict]

theorem repaired_eq (i : WidePacket cutoff) (hs : Batch.modulus parameter i ≤ (l i).B.m + 2) :
    repaired l i = ((run l).z.pair (run l).fz).get i := by
  unfold repaired predict
  rw [Batch.solveBanks_eq _ _ (l i).generated (modulus_spec parameter i).2 hs]
  simp only [Stock.pair,run,Values.projectedRun,Values.runData,Values.stored,RunData.fz,
    RunData.part,Values.banks,buildBanks,values,Batch.values,setup,input]

#print axioms physical_prime
#print axioms swept_eq
#print axioms repaired_eq
end Plan
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
