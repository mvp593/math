/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFourierMint
import AdaptiveNativeAstraFourierModel

namespace AdaptiveTape.NativeFourier
open NativeLiveFrame NativeLiveFrame.Radices InterchangeFrameExec NativeLabelWire NativeStrideGather
open AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (c : Clock cutoff parameter) (i : WidePacket cutoff)

theorem modulus_spec (parameter : ℕ) (i : WidePacket cutoff) :
    (Batch.modulus parameter i).Prime ∧ 2 < Batch.modulus parameter i := by
  rw [Batch.modulus,value_stagePrimeWord]
  exact framePrime_prime_gt_two _ _

local instance packetPrime (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

def srcBits := bits (strideLabels (c.radices.job i))

def source (h : (srcBits c i).length = (destBits c i).length) : Bank c i :=
  Batch.digits (Batch.modulus parameter i) (srcBits c i) ∘ finCongr h.symm

/-- The packet geometry need prove only the physical target permutation.
There are no predictor, solver, correction or spectral-law fields. -/
structure Plan where
  B : Batch
  length : (srcBits c i).length = (destBits c i).length
  size : B.N = (destBits c i).length
  dest : Batch.digits (Batch.modulus parameter i) (destBits c i) = B.target size (source c i length)

namespace Plan
variable {c i} (L : Plan c i)

def generated : Generated (Batch.modulus parameter i) L.B.m :=
  Classical.choice (Generated.exists_of_arity _ L.B.arity)

def setup := L.generated.setup (modulus_spec parameter i).2

def values : Values c i := L.B.values c i L.setup L.size (source c i L.length)

theorem projected : Values.ProjectedReads L.values :=
  L.B.values_projected c i L.setup L.size (source c i L.length) L.dest

def run (l : (i : WidePacket cutoff) → Plan c i) :=
  Values.projectedRun (fun i => (l i).values) (fun i => (l i).projected)

#print axioms generated
#print axioms projected
#print axioms run
end Plan
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
