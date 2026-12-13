/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinPath

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeAstraChart OpenFold
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {H : Ready cutoff parameter} {b : Bool}

abbrev Gate (H : Ready cutoff parameter) (b : Bool) := FrameStage (Edge H b)
  (fun e => send (e.ticket,e.input)) (fun e => send e.output)

def start (H : Ready cutoff parameter) (b : Bool) (i : WidePacket cutoff) :=
  ((indices H i b).map (fun k => tally k.val),state H i (seed H i b))

def finish (H : Ready cutoff parameter) (b : Bool) (i : WidePacket cutoff) :=
  state H i (after H i b (indices H i b))

theorem start_eq (H : Ready cutoff parameter) (b : Bool) (i : WidePacket cutoff) :
    ((path H i b).schedule.map Edge.ticket,(path H i b).start) = start H b i :=
  congrArg (fun t => (t,state H i (seed H i b))) (tickets H i b [] _)

theorem path_length (H : Ready cutoff parameter) (b : Bool) (i : WidePacket cutoff) :
    (path H i b).schedule.length = (B H i).m := by
  have h := congrArg List.length (tickets H i b [] (indices H i b))
  rw [List.length_map,List.length_map] at h
  exact h.trans (by cases b <;> simp [indices])

theorem parent_eq (i : WidePacket cutoff) (e : Edge H b) (h : e ∈ (path H i b).schedule) :
    e.packet = i := by
  suffices ∀ ks l, e ∈ trace H i b ks l → e.packet = i from this _ _ h
  intro ks l
  induction l generalizing ks with
  | nil => simp [trace]
  | cons k l ih =>
    rw [trace,List.mem_cons]
    rintro (rfl|ht)
    · rfl
    · exact ih _ ht

variable (s : Gate H b)

def loop : FrameStage (WidePacket cutoff) (fun i => send (start H b i)) (fun i => send (finish H b i)) where
  cmd := (foldStage s).cmd
  calls i := (foldStage s).calls (path H i b)
  work i := (foldStage s).work (path H i b)
  cells i := (foldStage s).cells (path H i b)
  stack i := (foldStage s).stack (path H i b)
  run i := by rw [← start_eq H b i]; exact (foldStage s).run (path H i b)

theorem trace_loop (i : WidePacket cutoff) : (loop s).calls i = (path H i b).schedule.flatMap s.calls := rfl

theorem cost_loop (i : WidePacket cutoff) : (loop s).localCost i =
    50 * (10 + size (finish H b i) + ((path H i b).schedule.map (bill s)).sum) :=
  cost s (path H i b)

/-- No extra multiplicative constant on recursive costs. Only local tape work
and stored rows enter `ordinary`; child volume and contraction are independent. -/
structure Paid : Prop where
  contract : ∀ e q, q ∈ s.calls e → q.n * interchangeArity parameter e.packet.val.n ≤ e.packet.val.n
  volume : ∃ K : ℝ, 1 ≤ K ∧ ∀ e,
    ((B H e.packet).m : ℝ) * ((s.calls e).map (fun q => (packetVolume q : ℝ))).sum ≤
      K * (packetVolume e.packet.val : ℝ)
  ordinary : ∃ K : ℕ, ∀ e, (B H e.packet).m * (bill s e + 10 + size e.output) ≤
    K * Entry.allowance parameter e.packet

#print axioms loop
#print axioms cost_loop
#print axioms path_length
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
