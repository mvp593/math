/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeColumnMix
import AdaptiveNativeStrokeDiagonal

namespace AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec Layout Walk NativeSite.AstraMint ReadyMint
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
variable {c t : ℕ} (H : Ready c t) (s : Here H)
attribute [local instance] Slice.prime
variable {L K : Type} [DecidableEq L] [Fintype L] [Fintype K] (rect : K → Rectangle L)

abbrev QueryBank (L D : Type) (m : ℕ) := (L ⊕ Fin m × L) ⊕ Fin m × D

def readColumn {A : Type} (x : Fin (B H s.i).R → A → Cell H s.i) (a : A) : Column H s.i :=
  fun u r => deck H s.i u r (x r) a

variable (x : Fin (B H s.i).R → QueryBank L (Endpoint rect true) (m (Jb H s.i)) → Cell H s.i)

def queryBias (d : L ⊕ Endpoint rect true) : Column H s.i :=
  d.elim (fun v => readColumn H s x (.inl (.inl v))) (fun _ => 0)

def queryFeed (d : L ⊕ Endpoint rect true) (j : Fin (m (Jb H s.i))) : Column H s.i :=
  readColumn H s x (d.elim (fun v => .inl (.inr (j,v))) (fun e => .inr (j,e)))

def queryGrid (r : Fin (B H s.i).R) :=
  tableHandler H s.i (sumQueries rect (clockBias H s r) (clockMove H s r)) (x r)

theorem queryColumn (d : L ⊕ Endpoint rect true) :
    register H s.i (columnMix H s (queryBias H s rect x d) (queryFeed H s rect x d)) =
      diagonal H s.i (queryGrid H s rect x) d := by
  refine Eq.trans ?_ (diagonal_table H s.i
    (fun r => sumQueries rect (clockBias H s r) (clockMove H s r)) x d)
  unfold gridTable
  apply congrArg (register H s.i)
  funext u r z
  rw [read_diagonal]
  cases d with
  | inl v => rfl
  | inr e =>
    change clockBias H s r 0 + _ = _
    rw [map_zero,zero_add]
    rfl

#print axioms queryColumn
end
end AdaptiveTape.NativeAstraChart.Slab.Wing.Group.Slice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
