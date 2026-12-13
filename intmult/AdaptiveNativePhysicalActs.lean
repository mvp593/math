/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalWire

namespace AdaptiveTape.NativeFourier
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {c : Clock cutoff parameter}

/-- A metered frame on concrete input and output streams. -/
def Executes {X Y : Type} [Codec X] [Codec Y] (x : Stock cutoff parameter X)
    (y : WidePacket cutoff → Y) : Prop :=
  ∃ r : FrameStage (WidePacket cutoff) (fun i => send (x.get i)) (fun i => send (y i)),
    Nonempty (FieldMeter r parameter)

private theorem acts_of_executes {X Y : Type} [Codec X] [Codec Y] {x : Stock cutoff parameter X}
    {y : WidePacket cutoff → Y} {z : Stock cutoff parameter Y}
    (h : Executes x y) (e : ∀ i, y i = z.get i) : x.Acts z := by
  rw [funext e] at h
  exact h

private theorem fork {X Y Z W : Type} [Codec X] [Codec Y] [Codec Z] [Codec W]
    {x : Stock cutoff parameter X} {y : Stock cutoff parameter Y}
    {z : Stock cutoff parameter Z} {w : Stock cutoff parameter W}
    (a : x.Acts z) (b : (x.pair y).Acts w) : (x.pair y).Acts (z.pair w) := by
  have f : (x.pair y).Acts ((x.pair y).pair x) :=
    Stock.route _ _ (fun t => (t,t.1)) (by fun_prop) (fun _ => rfl)
  have g : (w.pair x).Acts (x.pair w) :=
    Stock.route _ _ (fun t => (t.2,t.1)) (by fun_prop) (fun _ => rfl)
  exact ((f.thenDo (b.keep x)).thenDo g).thenDo (a.keep w)

namespace Plan
variable (l : (i : WidePacket cutoff) → Plan c i)

def RunsSweep : Prop := ∀ x : Family c,
  Executes (c.radices.metaStock.pair (stored l x)) (swept l x)

def RunsRepair : Prop := Executes
  (c.radices.metaStock.pair ((stored l (predict l (input l))).pair (stored l (input l)))) (repaired l)

theorem predicts_of_sweep (h : RunsSweep l) : Predicts l :=
  fun x => acts_of_executes (h x) (swept_eq l x)

theorem solves_of_repair (h : RunsRepair l)
    (hs : ∀ i, Batch.modulus parameter i ≤ (l i).B.m + 2) : Solves l := by
  unfold Solves
  rw [px_read]
  exact fork (Batch.params_acts l) (acts_of_executes h (fun i => repaired_eq l i (hs i)))

#print axioms predicts_of_sweep
#print axioms solves_of_repair
end Plan
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
