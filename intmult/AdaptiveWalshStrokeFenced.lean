/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeFence

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
variable {P : Parent} {S C ε F : ℝ} (c : Calls P) (src : CoreSource) (s : Panel P)

def stageR (l : List ℕ) := l.foldl (stepR c src s) (seedR s)

def PredictorReplies (ε : ℝ) := ∀ l n r, degreeWord P.k = l ++ n :: r →
  SweepReplies c src (stageR c src s l) n ε

variable (h : Fence P S C ε F)
include h

theorem prefix_strong (hs : Strong s S) (rep : PredictorReplies c src s ε)
    (l r : List ℕ) (eq : degreeWord P.k = l ++ r) :
    Strong (stageR c src s l) (prefixPeak P S C ε l.length) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    have seed := (seed_strength s hs h.coeff h.initial).2
    intro v
    refine (seed v).trans ?_
    simp only [prefixPeak,List.length_nil,pow_zero,mul_one,intercept]
    exact add_le_add le_rfl (le_add_of_nonneg_right h.positive.2.1)
  | append_singleton l n ih =>
    rw [List.append_assoc,List.singleton_append] at eq
    have len : l.length ≤ (degreeWord P.k).length := by rw [eq,List.length_append]; omega
    have step := (h.turn c src s hs _ n _ len (ih (n :: r) eq) (rep l n r eq)).2
    rw [stageR,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    exact step

theorem all_ready (hs : Strong s S) (rep : PredictorReplies c src s ε) (v : View P) :
    PredictorReady v c src s (massBound P.k) (axisBound P.k) ε := by
  refine ⟨(seed_strength s hs h.coeff h.initial).1 v,?_,?_⟩
  · intro l n r eq
    have len : l.length ≤ (degreeWord P.k).length := by
      change degreeWord P.k = _ at eq
      rw [eq,List.length_append]; omega
    exact (h.turn c src s hs _ n _ len (prefix_strong c src s h hs rep l (n :: r) eq) (rep l n r eq)).1 v
  · have out : Strong (numeratorR c src s) F := fun w =>
      (prefix_strong c src s h hs rep (degreeWord P.k) [] (List.append_nil _).symm w).trans h.peak
    intro z
    unfold atView
    exact (Strong.small v (numeratorR c src s) out v.w v.b z).trans h.finish

theorem fenced_error (x : P.Bank) (hs : Strong (read x) S) (rep : PredictorReplies c src (read x) ε)
    (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Fin (walshShiftCount P.k))
    (z : Addr (A P.k) (H P.k P.s)) :
    ‖value P.k (read (predict c src x (ops P)) g t w b z) -
      ((idealAt (read x) g t w b z false : ℂ) + Complex.I * (idealAt (read x) g t w b z true : ℂ))‖ ≤
      radius P (errorPer P ε) :=
  predictor_local c src (B := massBound P.k) (L := axisBound P.k)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg _))
    h.eps x (all_ready c src _ h hs rep) g t w b z

#print axioms fenced_error
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
