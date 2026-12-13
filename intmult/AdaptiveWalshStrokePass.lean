/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeInject

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 1024
variable {P : Parent} (c : Calls P) (src : CoreSource) (s : Panel P)

/-- Only the sweeps actually reached in the descending word list enter
this test. Each compares to the pencil on its own current input. -/
def PassBound (v : View P) (ε : ℝ) :=
  Fits v s (walshWindowDegree P.k) 0 ∧
  ∀ l n r, scheduledDescending (walshWindowDegree P.k) = l ++ n :: r →
    let x := l.foldl (stepR c src s) (seedR s)
    Fits v s n (sweep c src x n) ∧ gap v (sweep c src x n) (pencilQ (extract v x)) ≤ ε

theorem PassBound.fenced {v : View P} {ε : ℝ} (h : PassBound c src s v ε) :
    Fenced c src s v (unitError P + ε) (unitError P) := by
  refine ⟨?_,seed_gap v s h.1⟩
  intro l n r e
  obtain ⟨fit,err⟩ := h.2 l n r e
  exact (one_step v s c src _ n fit).trans (add_le_add le_rfl err)

def radius (P : Parent) (ε : ℝ) :=
  1 / (2:ℝ)^(70*P.k) + 2 * rad P.k (unitError P + ε) (unitError P)

/-- Complex output error on the reached physical bank, relative to the
same rational predictor used by the normalized repaired core. -/
theorem pass_error (x : P.Bank) {ε : ℝ}
    (h : ∀ v, PassBound c src (read x) v ε)
    (fit : ∀ g t w b z, ‖value P.k (numeratorR c src (read x) g t w b z)‖ ≤ (2:ℝ)^(24*P.k))
    (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Fin (walshShiftCount P.k))
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖value P.k (read (predict c src x (ops P)) g t w b z) -
      ((idealAt (read x) g t w b z false : ℂ) + Complex.I * (idealAt (read x) g t w b z true : ℂ))‖ ≤
      radius P ε := by
  rw [radius,two_mul]
  exact predictor_error c src g t w b z x (fun i => PassBound.fenced c src _ (h _)) (fit g t w b z)

#print axioms pass_error
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
