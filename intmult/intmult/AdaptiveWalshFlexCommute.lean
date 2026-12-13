/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSymmetry
import AdaptiveWalshSharedPencil

namespace AdaptiveTape.SharedExecution.Gauge
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery Matrix
open OAI.LinearAlgebra.FiniteFourier
open private G from AdaptiveWalshGeneratedQueryFilm
open private p axes_eq Banks horner queryWeight queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 460000
variable {k h : ℕ}

def switch (w : WalshFilmLabel k) (h : ℕ) : Equiv.Perm (Addr (WalshFilmAxes k (p k)) h) :=
  perm (walshGeneratedLabelCharts _ _ w) ((G k).labelCharts w) (p k) h

def reindex (w : WalshFilmLabel k) (h : ℕ) : Equiv.Perm (Addr (WalshGeneratedAxes k) h) :=
  let e := Equiv.cast (congrArg (fun n => Addr n h) (axes_eq k))
  e.symm.trans ((switch w h).trans e)

def changeRows (x : Banks k h) : Banks k h := fun w b y => x w b (reindex w h y)

private theorem shared (w : WalshFilmLabel k) (f : Fin (p k+1) → ℚ)
    (x : WalshFilmLabel k → Addr (WalshFilmAxes k (p k)) h → ℚ) (y : Addr (WalshFilmAxes k (p k)) h) :
    walshSharedQuerySum k (p k) h f (fun v => x v ∘ switch v h) w y =
    walshSharedQuerySum k (p k) h f x w (switch w h y) := by
  rw [walshSharedQuerySum_eq,walshSharedQuerySum_eq,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : ℚ => f j • z) (commute (walshGeneratedLabelCharts _ _ w) ((G k).labelCharts w)
    j (x w) y)

theorem pencil (x : Banks k h) : walshSharedShiftedCount (changeRows x) =
    changeRows (walshSharedShiftedCount x) := by
  funext w b y
  let e := Equiv.cast (congrArg (fun n => Addr n h) (axes_eq k))
  let f := fun j : Fin (p k+1) => queryWeight k b (j.cast (queries_eq k))
  have eq : (fun v t => changeRows x v b (e t)) = (fun v => (fun t => x v b (e t)) ∘ switch v h) := by
    funext v t
    exact congrArg (fun z => x v b (e (switch v h z))) (e.symm_apply_apply t)
  have ey : e.symm (reindex w h y) = switch w h (e.symm y) := e.symm_apply_apply _
  exact congrArg ((walshQueryCount k : ℚ) / 2 * changeRows x w b y + ·) <|
    (congrArg (fun z => walshSharedQuerySum k (p k) h f z w (e.symm y)) eq).trans
    ((shared w f (fun v t => x v b (e t)) (e.symm y)).trans
      (congrArg (walshSharedQuerySum k (p k) h f (fun v t => x v b (e t)) w) ey.symm))

theorem eval (x : Banks k h) (f : ℕ → ℚ) (n : ℕ) :
    horner (changeRows x) f n = changeRows (horner x f n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [horner,ih,pencil]; rfl

theorem predictor (x : Banks k h) : walshFilmPredictor (changeRows x) = changeRows (walshFilmPredictor x) := by
  unfold walshFilmPredictor
  rw [eval]; rfl

#print axioms predictor
end
end AdaptiveTape.SharedExecution.Gauge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
