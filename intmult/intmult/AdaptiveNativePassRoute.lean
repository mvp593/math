/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStockRoute
import AdaptiveNativeStageHeader

namespace AdaptiveTape.NativeLiveFrame.Radices.RunData
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec InterchangePivotHeader
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} {D : Radices cutoff parameter} (a : RunData D)

def front (D : Radices cutoff parameter) : Stock cutoff parameter (StageHeader × Marks × Buffer) where
  get i := (hdrVal D i, marks (strideLabels (D.job i)), D.initial i)
  paid := by
    obtain ⟨K,h⟩ := D.fieldIn_packed_size_le
    exact ⟨K,fun i => (h i).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))⟩

def back : Stock cutoff parameter
    (StageHeader × Marks × Word × Word × Buffer × Buffer × Buffer × Buffer) where
  get i := (hdrVal D i, marks (strideLabels (D.job i)),(a.b i).wire)
  paid := by
    obtain ⟨K,h⟩ := (D.metaStock.pair (⟨fun i => (a.b i).wire,a.wire_paid⟩ :
      Stock cutoff parameter (Word × Word × Buffer × Buffer × Buffer × Buffer))).paid
    refine ⟨K,fun i => ?_⟩
    have H := h i
    simp only [Stock.pair,metaStock,context,size_prod] at H ⊢
    omega

/-- Shared bank and coefficient bundles preserved across a parent execution. -/
def inputX := D.metaStock.pair D.xStock
def forSolve := D.metaStock.pair (a.px.pair D.xStock)
def lifted := a.params.pair (a.z.pair a.fz)
def later := D.metaStock.pair (a.px.pair a.lifted)
def last := D.metaStock.pair (a.params.pair (a.px.pair (a.cube.pair a.fz)))

theorem forkX (D : Radices cutoff parameter) :
    (front D).Acts ((inputX (D := D)).pair (inputX (D := D))) :=
  Stock.route _ _ (fun z => (((z.1,z.2.1),z.2.2),((z.1,z.2.1),z.2.2))) (by fun_prop) (fun _ => rfl)

private theorem solveRoute {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    (x : Stock cutoff parameter X) (y : Stock cutoff parameter Y) (z : Stock cutoff parameter Z) :
    (x.pair (y.pair z)).Acts ((y.pair (x.pair z)).pair (y.pair x)) :=
  Stock.route _ _ (fun t => ((t.2.1,t.1,t.2.2),(t.2.1,t.1))) (by fun_prop) (fun _ => rfl)

theorem toSolve : (a.px.pair (inputX (D := D))).Acts
    (a.forSolve.pair (D.metaStock.pair a.px)) :=
  solveRoute a.px D.metaStock D.xStock

theorem toSquare : (a.lifted.pair (D.metaStock.pair a.px)).Acts
    ((D.metaStock.pair a.px).pair a.later) :=
  Stock.route _ _ (fun z => (z.2,z.2.1,z.2.2,z.1)) (by fun_prop) (fun _ => rfl)

theorem toCube : (a.square.pair a.later).Acts ((D.metaStock.pair a.square).pair a.later) :=
  Stock.route _ _ (fun z => ((z.2.1,z.1),z.2)) (by fun_prop) (fun _ => rfl)

theorem toPz : (a.cube.pair a.later).Acts ((D.metaStock.pair a.z).pair a.last) :=
  Stock.route _ _ (fun z => ((z.2.1,z.2.2.2.2.1),z.2.1,z.2.2.2.1,z.2.2.1,z.1,z.2.2.2.2.2))
    (by fun_prop) (fun _ => rfl)

theorem toBack : (a.pz.pair a.last).Acts a.back :=
  Stock.route _ _ (fun z => (z.2.1.1,z.2.1.2,z.2.2.1.1,z.2.2.1.2,z.2.2.2.1,z.2.2.2.2.1,z.1,z.2.2.2.2.2))
    (by fun_prop) (fun _ => rfl)

#print axioms forkX
#print axioms toSolve
#print axioms toSquare
#print axioms toCube
#print axioms toPz
#print axioms toBack
end
end AdaptiveTape.NativeLiveFrame.Radices.RunData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
