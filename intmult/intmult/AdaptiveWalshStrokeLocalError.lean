/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFreeBound

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource)

/-- Local conditions only on operands of the emitted pass. The two chain
conditions refer to the actual axis children, never to an ideal substitute. -/
structure SweepReady (x : Panel P) (n : ℕ) (B L ε : ℝ) : Prop where
  init : StartFits v x
  charged : ∀ l i r, List.finRange (chargedRectCount P.k) = l ++ i :: r →
    ∀ p q s, scheduledChargedEntries P.k = p ++ q :: s →
      let a := l.foldl (chargeR c src x n) (startR x)
      let t := p.foldl (visits c src x n i) a
      GatherFits v x i q ∧ CommonChain v c src x n i q ε ∧
      ScatterFits v c src x n i q t ∧ ‖(factor i q : ℂ)‖ ≤ B
  freePart : ∀ l f r, freeList P.k = l ++ f :: r →
    FreeReady v c src x n f (l.foldl (free c src n x) (halfway c src x n)) B L ε

def localCost (P : Parent) (B L ε : ℝ) :=
  unitError P + sweepCost P.k (chargedCost P B ε) (freeCost P B L ε)

variable {B L ε : ℝ}

theorem local_gap (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (x : Panel P) (n : ℕ) (h : SweepReady v c src x n B L ε) :
    gap v (sweep c src x n) (pencilQ (extract v x)) ≤ localCost P B L ε := by
  apply sweep_gap v c src x n h.init
  · intro l i r hr p q s hs
    obtain ⟨g,u,f,b⟩ := h.charged l i r hr p q s hs
    exact charged_gap v c src x n i q _ he g u f b
  · intro l f r hr
    exact free_gap v c src x n f _ hb hl he (h.freePart l f r hr)

structure PredictorReady (s : Panel P) (B L ε : ℝ) : Prop where
  seed : Fits v s (walshWindowDegree P.k) 0
  pass : ∀ l n r, scheduledDescending (walshWindowDegree P.k) = l ++ n :: r →
    let x := l.foldl (stepR c src s) (seedR s)
    Fits v s n (sweep c src x n) ∧ SweepReady v c src x n B L ε
  finish : ∀ z, ‖value P.k (atView v (numeratorR c src s) z)‖ ≤ (2:ℝ)^(24*P.k)

theorem predictor_local (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ ε) (x : P.Bank)
    (h : ∀ v, PredictorReady v c src (read x) B L ε)
    (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Fin (walshShiftCount P.k))
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖value P.k (read (predict c src x (ops P)) g t w b z) -
      ((idealAt (read x) g t w b z false : ℂ) + Complex.I * (idealAt (read x) g t w b z true : ℂ))‖ ≤
      radius P (localCost P B L ε) := by
  refine pass_error c src x (ε := localCost P B L ε) ?_ ?_ g t w b z
  case refine_2 =>
    intro g' t' w' b' z'
    have finish := (h ⟨g',t',false,w',b'⟩).finish z'
    simp only [atView] at finish
    exact finish
  intro u
  refine ⟨(h u).seed,?_⟩
  intro l n r e
  obtain ⟨fit,ready⟩ := (h u).pass l n r e
  exact ⟨fit,local_gap u c src hb hl he _ n ready⟩

#print axioms predictor_local
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
