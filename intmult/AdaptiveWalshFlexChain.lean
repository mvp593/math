/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBalance
import OAI.Computability.NearSquareRoot.BoundedProduct

namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Space PhysicalWalshGrid PhysicalWalshNode
open _root_.AdaptiveTape.PositionSharpRate _root_.AdaptiveTape.MultiplierWorkDraft
noncomputable section

variable {I : Type} {T U : I → ℕ} {k x y z : I → Tree}

def Shared (T U : I → ℕ) (k x y : I → Tree) :=
  BoundedTask T U (fun i => .fork (k i) (x i)) y

theorem Shared.thenDo (f : Shared T U k x y) (g : Shared T U k y z) (fits : ∀ i, U i ≤ T i) :
    Shared T U k x z := by
  obtain ⟨A,ha⟩ := BoundedTask.endpointSize f
  simp only [Tree.count,max_le_iff] at ha
  have dup : Easy (fun p : Tree × Tree => (p.1,p)) := Easy.fst.pair Easy.identity
  have start := easyWithin U dup (fun i => (k i,x i)) A (fun i => (ha i).1)
  have run := (start.compose (BoundedTask.right f k)).compose g
  apply run.bound (A+4) (A+4)
  · intro i
    change U i + ((k i).count + T i) + T i + 1 ≤ (A+4)*(T i+1)
    have := (ha i).1.trans (Nat.mul_le_mul_left A (Nat.add_le_add_right (fits i) 1))
    have := fits i
    rw [Nat.add_mul]; omega
  · intro i
    change max (max (U i) (U i + (k i).count)) (U i) + 1 ≤ (A+4)*(U i+1)
    have := (ha i).1
    rw [Nat.add_mul]; omega

def gateRate (p : InterchangeProgram) (L : ℕ) := swapRate p L + table p.packetTimeConstant (3*L)

theorem wing_mono {u v : ℕ} (h : u ≤ v) : wingRoom u ≤ wingRoom v := by
  unfold wingRoom
  gcongr

theorem swap_le (p : InterchangeProgram) {u v : ℕ} (h : u ≤ v) : swapRate p u ≤ gateRate p v := by
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.add_le_add (opcode_mono p.packetTimeConstant_pos.le h) (wing_mono h)

theorem rectangle_cap {a : ℕ} (i j : Fin (a+1)) (s : Shape) :
    (rectangle i j s).wing ≤ spanBits a s := by
  unfold rectangle
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

#print axioms Shared.thenDo
#print axioms swap_le
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
