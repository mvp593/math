/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWaveRun
import AdaptiveWalshFlexPool

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private p from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
variable {k h : ℕ} {P : Parent}

/-- A middle term keeps the shift and changes the label. All entries are
visited in query-major, source-major order, including repeated terms. -/
abbrev Cross (k : ℕ) := Fin (p k+1) × WalshFilmLabel k × WalshFilmLabel k × Shift k

namespace Cross
abbrev src (i : Cross k) := i.2.1
abbrev dst (i : Cross k) := i.2.2.1
abbrev shift (i : Cross k) := i.2.2.2

def program (f : Rect k) : List (Cross k) :=
  (List.finRange (p k+1)).product (((Gather.labels k).filter (fun v => decide (v ∈ bitSources f.val))).product
    (((Gather.labels k).filter (fun w => decide (w ∈ bitTargets f.val))).product (List.finRange (walshShiftCount k))))

def wave (q : Cross k → HermiteFraction) (c : Cross k → Signed (A k)) (i : Cross k) : Wave k :=
  (fun _ => c i,[(q i,(i.src,i.shift),(i.dst,i.shift))])

def step (q : Cross k → HermiteFraction) (c : Cross k → Signed (A k)) (x a : Rows k h) (i : Cross k) : Rows k h :=
  fun w b z => if (w,b) = (i.dst,i.shift) then
    walshGrainMulAdd (q i) ((c i).act (x i.src i.shift) z) (a w b z) else a w b z

theorem read_step (q : Cross P.k → HermiteFraction) (c : Cross P.k → Signed (A P.k)) (x a : P.Bank)
    (i : Cross P.k) (g : Group P) (t : Fin P.s.suff) :
    read (perform x a (wave q c i)) g t = step q c (read x g t) (read a g t) i := by
  funext w b z
  change read (sendEdge (routeBank (fun _ => c i) x) a (q i,(i.src,i.shift),(i.dst,i.shift))) g t w b z = _
  rw [edge_read,routeBank,liftRows,read_write]
  rfl

theorem read_program (q : Cross P.k → HermiteFraction) (c : Cross P.k → Signed (A P.k)) (x a : P.Bank)
    (l : List (Cross P.k)) (g : Group P) (t : Fin P.s.suff) :
    read (waves (wave q c) l x a) g t = l.foldl (step q c (read x g t)) (read a g t) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,← read_step]
    exact ih _

#print axioms program
#print axioms read_program
end Cross
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
