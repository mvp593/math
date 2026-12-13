/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairSpectrum
import AdaptiveNativeRepairWidth
import AdaptiveNativeRepairPrice

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec InterchangePivotHeader
noncomputable section
set_option maxHeartbeats 1400000
variable {cutoff parameter : ℕ} {X Y : Type} [Codec X] [Codec Y]

/-- A packet-indexed live stock, including its actual tape size. -/
structure Stock (cutoff parameter : ℕ) (X : Type) [Codec X] where
  get : WidePacket cutoff → X
  paid : ∃ K : ℕ, ∀ i, size (get i) ≤ K * Entry.scale parameter i 100000

namespace Stock
variable (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y)

def pair : Stock cutoff parameter (X × Y) where
  get i := (x.get i,y.get i)
  paid := by
    obtain ⟨K,hK⟩ := x.paid
    obtain ⟨L,hL⟩ := y.paid
    refine ⟨K+L+1,fun i => ?_⟩
    have he : 1 ≤ Entry.scale parameter i 100000 := Nat.mul_pos (by omega) (by positivity)
    have hx := hK i; have hy := hL i
    rw [size_prod,Nat.add_mul,Nat.add_mul K]; dsimp only; omega

def Acts := ∃ r : FrameStage (WidePacket cutoff) (fun i => send (x.get i))
    (fun i => send (y.get i)), Nonempty (FieldMeter r parameter)

end Stock

variable (D : Radices cutoff parameter) (B : WidePacket cutoff → Repair.Data)

abbrev Meta := StageHeader × Marks

def context (i : WidePacket cutoff) : Meta := (hdrVal D i,marks (strideLabels (D.job i)))
def initial (i : WidePacket cutoff) : Buffer := inject (bits (strideLabels (D.job i)))

/-- PX, P²X, P³X and PZ require four invocations. The solve, between the
first and second, gets the unmodified X and PX and produces Z and FZ. -/
structure RunData (D : Radices cutoff parameter) where
  b : WidePacket cutoff → Repair.Data
  square : Stock cutoff parameter Buffer
  z : Stock cutoff parameter Buffer
  valid : D.Repairable Repair.Data.exponent b

namespace RunData
variable {D} (a : RunData D)

theorem wire_paid : ∃ K : ℕ, ∀ i, size (a.b i).wire ≤ K * Entry.scale parameter i 100000 := by
  obtain ⟨K,h⟩ := a.valid.paid
  exact ⟨500*K,fun i => ((a.b i).sizes Repair.Data.passes.choose_spec.1).1.trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 500 (h i))⟩

def part {T : Type} [Codec T] (f : Repair.Data → T) (hf : ∀ x, size (f x) ≤ size x.wire) :
    Stock cutoff parameter T :=
  ⟨fun i => f (a.b i),by obtain ⟨K,h⟩ := a.wire_paid; exact ⟨K,fun i => (hf _).trans (h i)⟩⟩

def px := a.part Repair.Data.px (fun x => by simp only [Repair.Data.wire,size_prod]; omega)
def cube := a.part Repair.Data.cube (fun x => by simp only [Repair.Data.wire,size_prod]; omega)
def pz := a.part Repair.Data.pz (fun x => by simp only [Repair.Data.wire,size_prod]; omega)
def fz := a.part Repair.Data.fz (fun x => by simp only [Repair.Data.wire,size_prod]; omega)
def params := a.part (fun x => (x.p,x.half)) (fun x => by simp only [Repair.Data.wire,size_prod]; omega)

end RunData
#print axioms Stock.pair
#print axioms RunData.wire_paid
#print axioms RunData.params
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
