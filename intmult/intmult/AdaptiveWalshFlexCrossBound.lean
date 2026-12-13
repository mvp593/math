/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexMacFold
import AdaptiveWalshFlexCrossScalar

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 380000
variable {k h : ℕ} {P : Parent} {U ε : ℝ}

def summand (f : Rect k) (c : Cross k → Signed (A k)) (y : RationalRows k h)
    (w : WalshFilmLabel k) (b : Shift k) (z : Addr (A k) h) (d : Pairing k) :=
  if d.2 ∈ bitSources f.val ∧ w ∈ bitTargets f.val then
    coeff f b d * (c (d.1,d.2,w,b)).act (y d.2 b) z else 0

def ideal (f : Rect k) (c : Cross k → Signed (A k)) (y : RationalRows k h) : RationalRows k h :=
  fun w b z => ((pairs k).map (summand f c y w b z)).sum

theorem mix_bound (v : View P) (f : Rect P.k) (c : Cross P.k → Signed (A P.k))
    (x : P.Bank) (y : Sheet P) (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : SmallRows (read x v.g v.t) U)
    (hy : Near v.part (read x v.g v.t) y ε) (cap : mixRange P.k U ≤ limit P.k) :
    SmallRows (read (mix (u:=P) f c x) v.g v.t) (mixRange P.k U) ∧
    Near v.part (read (mix (u:=P) f c x) v.g v.t) (ideal f c y) (mixCost P.k (massBound P.k) ε) := by
  have both (w : WalshFilmLabel P.k) (b : Shift P.k) (z : AstraWeighted.Address P) :=
    mac_fold v.part (fun d : Pairing P.k => d.2 ∈ bitSources f.val ∧ w ∈ bitTargets f.val)
      (coeff f b) (fun d => (c (d.1,d.2,w,b)).act (read x v.g v.t d.2 b) z)
      (fun d => (c (d.1,d.2,w,b)).act (y d.2 b) z) hu
      (by unfold massBound; positivity : 0 ≤ massBound P.k) he
      (fun d => scaled_le (.inr f) b _) (by intro d; rw [act_norm]; exact hx _ _ _)
      (by intro d; rw [signed_gap]; exact hy _ _ _) (pairs P.k) cap
  constructor
  · intro w b z; rw [scalar_read]; exact (both w b z).1
  · intro w b z; rw [scalar_read]; exact (both w b z).2

#print axioms mix_bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
