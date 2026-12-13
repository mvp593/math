/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectPrice
import AdaptiveNativeStrokeQueryColumn
import AdaptiveNativeStrokePickBank

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec ReadyMint
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor StrokeMinor.Control StrokeMinor.LinearRows
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 690000
attribute [local instance] partialPrime

abbrev Draw := Σ u : BankJob, Fin ((score u.H).b u.i).stages × u.signal (Undone u)

namespace Draw
variable (v : Draw)
abbrev tick : Here v.1.H := ⟨v.1.i,v.2.1,0⟩
abbrev rect := nodeRectangles v.1.prime v.1.exponent
abbrev cells := v.2.2
abbrev dest := Collected v.1

def combined := queryGrid v.1.H v.tick v.rect v.cells

def bias (d : v.dest) := queryBias v.1.H v.tick v.rect v.cells d
def feeds (d : v.dest) := queryFeed v.1.H v.tick v.rect v.cells d

def words (a : Undone v.1) := (diagonal v.1.H v.1.i v.cells a).code

def data (o : RectOrder) := (o.undoneRows v.1).map v.words

theorem result (d : v.dest) :
    (register v.1.H v.1.i (columnMix v.1.H v.tick (v.bias d) (v.feeds d))).code =
      (diagonal v.1.H v.1.i v.combined d).code :=
  congrArg (fun a : Cell v.1.H v.1.i => a.code) (queryColumn v.1.H v.tick v.rect v.cells d)

theorem pickFeed (o : RectOrder) (d : v.dest) (j : Fin (m v.1.j)) :
    Iter.pick [] (v.data o,o.position v.1 (querySource d j)) =
      (register v.1.H v.1.i (v.feeds d j)).code :=
  pickBank (o.undonePerm v.1) v.words (querySource d j)

theorem pickBias (o : RectOrder) (d : v.dest) :
    Fast.biasAt ((o.selector v.1 d).1,v.data o,(o.selector v.1 d).2.1) =
      (register v.1.H v.1.i (v.bias d)).code := by
  cases d with
  | inl a => exact pickBank (o.undonePerm v.1) v.words (.inl (.inl a))
  | inr e =>
    let _ : Nonempty (Undone v.1) := ⟨.inl (.inl (fun _ _ => 0))⟩
    exact zeroBank (o.undonePerm v.1) (fun a => readGrid v.1.H v.1.i
      (readColumn v.1.H v.tick v.cells a))

#print axioms result
#print axioms pickFeed
#print axioms pickBias
end Draw
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
