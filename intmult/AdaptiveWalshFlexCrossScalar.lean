/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCrossFocus

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private queryWeight queries_eq from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {k h : ℕ} {P : Parent} (f : Rect k) (c : Cross k → Signed (A k))
    (x : Rows k h) (w : WalshFilmLabel k) (b : Shift k) (z : Addr (A k) h)

def coeff (f : Rect k) (b : Shift k) (d : Pairing k) :=
  queryWeight k b (d.1.cast (queries_eq k)) * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inr f))

def scalar (a : Record k) (d : Pairing k) :=
  if d.2 ∈ bitSources f.val ∧ w ∈ bitTargets f.val then
    walshGrainMulAdd (exactFraction (coeff f b d)) ((c (d.1,d.2,w,b)).act (x d.2 b) z) a else a

private theorem point (l : List (Cross k)) (a : Rows k h) :
    l.foldl (step (factor f) c x) a w b z = l.foldl (fun t i =>
      if (w,b) = (i.dst,i.shift) then walshGrainMulAdd (factor f i)
        ((c i).act (x i.src i.shift) z) t else t) (a w b z) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons,List.foldl_cons,ih]; rfl

theorem scalar_read (g : Rect P.k) (s : Cross P.k → Signed (A P.k)) (y : P.Bank)
    (u : Group P) (t : Fin P.s.suff) (v : WalshFilmLabel P.k) (r : Shift P.k) (j : AstraWeighted.Address P) :
    read (mix (u:=P) g s y) u t v r j =
      (pairs P.k).foldl (scalar g s (read y u t) v r j) 0 := by
  rw [mix,read_program,point,focus g v r (fun a i => walshGrainMulAdd (factor g i)
    ((s i).act (read y u t i.src i.shift) j) a)]
  simp only [factor_mac,scalar,coeff,src,shift]
  rfl

#print axioms scalar_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
