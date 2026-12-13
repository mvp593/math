/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierStreams
import AdaptiveNativeThinInterface
import AdaptiveNativeThinRecords

/-! Specialization to `ThinRun.Case` and all arbitrary reached-prefix
states. The payload goes in and out once; this module neither builds
nor invokes the chart. -/
namespace AdaptiveTape.NativeFourier.ThinRun.SkinnyPass
open NativeSite.AstraMint Wire.Skinny
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
variable (v : Case) (b : Bool) (prev : List (Slot v.H v.i)) (k : Slot v.H v.i)

abbrev Fits (w : ℕ) := FitsWord (job v.H v.i) (physicalArity v.H v.i)
  (after v.H v.i b prev) Batch.encodePair w

def transfer (w : ℕ) (h : Fits v b prev w) : Transfer where
  cutoff := v.cutoff
  parameter := v.parameter
  j := job v.H v.i
  hm := physicalArity v.H v.i
  hJ := physicalStride v.H v.i
  k := k
  a := after v.H v.i b prev
  ha := Batch.rectangular_after v.H v.i b prev
  enc := Batch.encodePair
  w := w
  hw := h

def moved := records v.batch (fun r d => after v.H v.i b prev r (v.batch.swaps.Q k d))

section
variable {I : Type} (c : I → Case) (dir : Bool)
    (past : (i : I) → List (Slot (c i).H (c i).i))
    (next : (i : I) → Slot (c i).H (c i).i) (width : I → ℕ)
    (bound : ∀ i, Fits (c i) dir (past i) (width i))

def sheets (i : I) := (transfer (c i) dir (past i) (next i) (width i) (bound i)).panelJob.sheet

theorem both (hw : Dom (fun i => (c i).batch.thin) width) :
    Fast (Case.R ∘ c) (Case.N ∘ c)
      (fun i => (tally (c i).batch.thin, records (c i).batch (after (c i).H (c i).i dir (past i))))
      (fun i => (sheets c dir past next width bound i).raw.2.2.2.2) ∧
    Fast (Case.R ∘ c) (Case.N ∘ c)
      (fun i => ((tally (c i).batch.thin,tally (c i).count),(sheets c dir past next width bound i).result))
      (fun i => moved (c i) dir (past i) (next i)) := by
  let q := fun i => transfer (c i) dir (past i) (next i) (width i) (bound i)
  exact ⟨Transfer.prepare q hw (fun _ => rfl),Transfer.restore q hw (fun _ => rfl)⟩

include next bound dir past in
theorem dom (h : ∃ C, ∀ i, width i ≤ C * (Nat.clog 2 (c i).batch.m + 2)^3) :
    Dom (fun i => (c i).batch.thin) width :=
  Transfer.dominated (fun i => transfer (c i) dir (past i) (next i) (width i) (bound i)) h
end

#print axioms transfer
#print axioms both
#print axioms dom
end
end AdaptiveTape.NativeFourier.ThinRun.SkinnyPass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
