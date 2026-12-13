/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGain
import AdaptiveWalshStrokePanel

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private numeratorCoeff predictorScale from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 730000
set_option synthInstance.maxSize 1024

structure View (P : Parent) where
  g : Group P
  t : Fin P.s.suff
  part : Bool
  w : WalshFilmLabel P.k
  b : Fin (walshShiftCount P.k)

variable {P : Parent} (v : View P)
abbrev Sheet (P : Parent) := RationalRows P.k (H P.k P.s)

def extract (x : Panel P) : Sheet P := fun w b z =>
  WalshGeneratedPhysical.component (k := P.k) v.part (x v.g v.t w b z)

def gap (x : Panel P) (y : Sheet P) := ‖vec (extract v x) v.w v.b - vec y v.w v.b‖

def stepQ (saved x : Sheet P) (n : ℕ) : Sheet P := fun w b z =>
  pencilQ x w b z + numeratorCoeff P.k n * saved w b z

theorem step_gap (saved : Sheet P) (x a : Panel P) (y : Sheet P) (n : ℕ) :
    gap v a (stepQ saved y n) ≤ (walshQueryCount P.k : ℝ) * gap v x y +
      gap v a (stepQ saved (extract v x) n) := by
  have e : vec (stepQ saved (extract v x) n) v.w v.b - vec (stepQ saved y n) v.w v.b =
      vec (pencilQ (extract v x)) v.w v.b - vec (pencilQ y) v.w v.b := by
    ext1 i
    simp only [vec,PiLp.sub_apply,up,stepQ,Rat.cast_add,add_sub_add_right_eq_sub]
  unfold gap
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vec (stepQ saved (extract v x) n) v.w v.b) _).trans
    (add_le_add le_rfl ?_)
  rw [e]; exact pencil_gain _ _ _ _

variable (c : Calls P) (src : CoreSource) (s : Panel P)

def stepR (x : Panel P) (n : ℕ) := injectR s n (sweep c src x n)

def Defects (x : Panel P) (ns : List ℕ) (δ : ℝ) :=
  ∀ l n r, ns = l ++ n :: r →
    let a := l.foldl (stepR c src s) x
    gap v (stepR c src s a n) (stepQ (extract v s) (extract v a) n) ≤ δ

theorem propagate (ns : List ℕ) (x : Panel P) (y : Sheet P) (δ E : ℝ)
    (h : Defects v c src s x ns δ) (e : gap v x y ≤ E) :
    gap v (ns.foldl (stepR c src s) x) (ns.foldl (stepQ (extract v s)) y) ≤
      scheduledHornerBudget (walshQueryCount P.k) δ ns E := by
  induction ns generalizing x y E with
  | nil => exact e
  | cons n ns ih =>
    refine ih _ _ ((walshQueryCount P.k : ℝ) * E + δ) ?_ ?_
    · exact fun l i r hl => h (n :: l) i r (by rw [hl]; rfl)
    · exact (step_gap v _ x _ y n).trans (add_le_add
        (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)) (h [] n ns rfl))

def seedR := injectR s (walshWindowDegree P.k) 0

def seedQ : Sheet P := fun w b z => numeratorCoeff P.k (walshWindowDegree P.k) * extract v s w b z

theorem numerator_gap (δ E : ℝ)
    (h : Defects v c src s (seedR s) (scheduledDescending (walshWindowDegree P.k)) δ)
    (e : gap v (seedR s) (seedQ v s) ≤ E) :
    gap v (numeratorR c src s) (numeratorQ (extract v s) (numeratorCoeff P.k) (walshWindowDegree P.k)) ≤
      scheduledHornerBudget (walshQueryCount P.k) δ (scheduledDescending (walshWindowDegree P.k)) E :=
  propagate v c src s _ _ _ δ E h e

#print axioms numerator_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
