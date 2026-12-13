/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMakeRun
import AdaptiveNativeGoodField
import AdaptiveNativePhysicalMod

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec
open AdaptiveNativeStagePrime NativeGood
noncomputable section
set_option maxHeartbeats 1200000

/-- Use the very polynomial returned by the shift tape. -/
def packetSlice {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (sign : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) :
    Repair.Data.Slice (Extension p m) (rows m) := by
  have h := q_spec hm
  letI : Fact (Irreducible (binaryWordPolynomial (NativeGood.q m))) := ⟨h.2.1⟩
  exact fieldSlice hm hζ h.1 h.2.2.1 sign x

namespace Values
variable {cutoff parameter : ℕ} {c : Clock cutoff parameter}

/-- Checked equality of the spectral action, including the physical target
bit bank. No conclusion about the corrected residues occurs in this input. -/
def Reads {i : WidePacket cutoff} (v : Values c i) : Prop :=
  ∃ (K : Type) (_ : Field K) (A : Type) (R : ℕ)
    (ι : ZMod (value v.banks.p) →+* K),
    Nonempty (SpectralModel (A := A) (R := R) v.banks (destBits c i) ι)

theorem reads_correct {i : WidePacket cutoff} (v : Values c i) (h : Reads v) :
    v.banks.Represents (destBits c i) := by
  obtain ⟨K,inst,A,R,ι,⟨spec⟩⟩ := h
  exact spec.represents

def measured (v : (i : WidePacket cutoff) → Values c i) (h : ∀ i, Reads (v i)) :
    RunData c.radices := runData v (fun i => reads_correct (v i) (h i))

#print axioms packetSlice
#print axioms measured
end Values
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
