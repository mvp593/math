/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMakeBanks
import AdaptiveNativeMakeWidth
import AdaptiveNativeMakeArity
import AdaptiveNativeStageBanks
import AdaptiveNativePassChain
import AdaptiveNativeMakeSlices

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec
open AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 1500000
variable {cutoff parameter : ℕ} (c : Clock cutoff parameter)

def destBits (i : WidePacket cutoff) := bits (strideLabels (c.radices.changed i))
abbrev Bank (i : WidePacket cutoff) := Fin (destBits c i).length →
    ZMod (value (stagePrimeWord parameter i.val.n))

theorem bankWidth (i : WidePacket cutoff) (x : Bank c i) :
    ∀ r ∈ residueBuffer x, ∀ z ∈ r, z.length ≤ stageMintWidth parameter i.val.n := by
  intro r hr z hz
  exact residueBuffer_word_length_le (m := interchangeArity parameter i.val.n) x
    (by rw [value_stagePrimeWord]; exact framePrime_le_two_add_arity (clock_arity_ge_fourteen c i)) hr hz

/-- Intermediate arrays are indexed by the physical bit ordinal, not by a
set of live cells. They include every spectator and every padded record. -/
structure Six (X : Type) where
  px : X
  square : X
  cube : X
  z : X
  pz : X
  fz : X

abbrev Values (i : WidePacket cutoff) := Six (Bank c i)

namespace Values
variable {c} {i : WidePacket cutoff}

def banks (v : Values c i) : Repair.Data :=
  buildBanks (parameter := parameter) i (le_trans (by decide : 14 ≤ 40000) c.large)
    (clock_arity_ge_fourteen c i) v.px v.cube v.pz v.fz (bankWidth c i)

theorem length (v : Values c i) : v.banks.px.length = (destBits c i).length :=
  buildBanks_px_length (parameter := parameter) i (le_trans (by decide : 14 ≤ 40000) c.large)
    (clock_arity_ge_fourteen c i) v.px v.cube v.pz v.fz (bankWidth c i)

variable (v : (i : WidePacket cutoff) → Values c i)
    (h : ∀ i, (v i).banks.Represents (destBits c i))
include h in
theorem valid : c.radices.Repairable Repair.Data.exponent (fun i => (v i).banks) :=
  c.radices.repairable_log _ h (fun _ => le_rfl)

def stored (proof : ∀ i, (v i).banks.Represents (destBits c i))
    (x : (i : WidePacket cutoff) → Bank c i) : Stock cutoff parameter Buffer where
  get i := residueBuffer (x i)
  paid := c.radices.buffer_bound (valid v proof) _
    (fun i => (residueBuffer_length (x i)).trans (v i).length.symm)
    (fun i _ hr => residueBuffer_record_length (x i) hr) (fun i => bankWidth c i (x i))

def runData (proof : ∀ i, (v i).banks.Represents (destBits c i)) : RunData c.radices where
  b i := (v i).banks
  square := stored v proof (fun i => (v i).square)
  z := stored v proof (fun i => (v i).z)
  valid := valid v proof

#print axioms banks
#print axioms runData
end Values
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
