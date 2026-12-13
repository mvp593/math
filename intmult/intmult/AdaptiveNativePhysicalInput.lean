/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFourierPlan
import AdaptiveNativeBatchCanon
import AdaptiveNativeStockRoute

namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

private theorem uniform_canon (p : ℕ) [Fact p.Prime] (bs : List Bool) :
    Batch.canonBuffer 2 (inject bs) = residueBuffer (Batch.digits p bs) := by
  rw [← Batch.canonBuffer_inject]
  unfold Batch.canonBuffer
  apply List.map_congr_left
  intro r _
  unfold Batch.canonRecord
  cases NativeTileInject.lowBit (r.headD []) <;> simp only [Batch.canonBit_false,Batch.canonBit_true]

private theorem residue_reindex {p n m : ℕ} [NeZero p] (h : n = m) (x : Fin n → ZMod p) :
    residueBuffer (x ∘ finCongr h.symm) = residueBuffer x := by
  subst m
  rfl

namespace Plan
variable {c : Clock cutoff parameter} (l : (i : WidePacket cutoff) → Plan c i)
abbrev Family (c : Clock cutoff parameter) := (i : WidePacket cutoff) → Bank c i

def stored (x : Family c) := Values.stored (fun i => (l i).values)
  (fun i => Values.projected_correct _ (l i).projected) x

def input : Family c := fun i => source c i (l i).length

def predict (x : Family c) : Family c := fun i =>
  letI : Fact (Batch.modulus parameter i).Prime := ⟨(modulus_spec parameter i).1⟩
  (l i).B.predict (p := Batch.modulus parameter i) (l i).size (x i)

theorem initial_read (i : WidePacket cutoff) :
    Batch.canonBuffer 2 (c.radices.xStock.get i) = (stored l (input l)).get i := by
  letI : Fact (Batch.modulus parameter i).Prime := ⟨(modulus_spec parameter i).1⟩
  simp only [stored,Values.stored,input,source,xStock,initial]
  rw [residue_reindex (l i).length]
  exact uniform_canon (Batch.modulus parameter i) (srcBits c i)

#print axioms initial_read
end Plan
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
