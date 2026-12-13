/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeProjection
import AdaptiveWalshStrokeSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
open private commonOpsAt from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

variable {P : Parent} (c : Calls P) (src : CoreSource) (n : ℕ)

abbrev Panel (P : Parent) := Group P → Fin P.s.suff → Rows P.k (H P.k P.s)

def lane (x : Panel P) (w : WalshFilmLabel P.k) (s : AstraWeighted.Shift P.k) : ChartBank P :=
  fun u => x u.1 u.2.2 w s u.2.1

def run (b : Block P.k) (axes : WalshFilmLabel P.k → List (Fin (A P.k))) (x : Panel P) : Panel P :=
  fun g t w s z => advance (c b) src (axes w) (w,s) (lane x w s) (g,z,t)

def free (x a : Panel P) (f : Rect P.k) : Panel P :=
  let u := run c src (n,.source f) (generatedSourceAxes f) (fun g t => front f (x g t))
  let v := run c src (n,.deliver f) (generatedTargetAxes f) (fun g t => middle f (u g t))
  fun g t => back f (v g t) (a g t)

theorem free_reached (x a : P.Bank) (f : Rect P.k) :
    read (freeOne (ops P) c src x n a f) = free c src n (read x) (read a) f := by
  have one (y : P.Bank) : read (fire c src (n,.source f) y) =
      run c src (n,.source f) (generatedSourceAxes f) (read y) := by
    funext g t w s z
    exact congrFun (source_fire src w s c y n f) (g,z,t)
  have two (y : P.Bank) : read (fire c src (n,.deliver f) y) =
      run c src (n,.deliver f) (generatedTargetAxes f) (read y) := by
    funext g t w s z
    exact congrFun (target_fire src w s c y n f) (g,z,t)
  have undo (u : Panel P) : read (write P u) = u := funext fun g => funext (read_write u g)
  simp only [freeOne,ops,undo,one,two,free]

def charged (x a : Panel P) (i : ℕ) (hi : i < chargedRectCount P.k) (q : Query P.k) : Panel P :=
  let r := (chargedList P.k)[i]'hi
  let u := fun g t => collect r q.1 q.2 (x g t)
  let v := advance (c (n,.prepare i q.1.val q.2)) src (sourceAxes (commonOpsAt P.k))
    (scratchLabel P.k,q.2) (lane u (scratchLabel P.k) q.2)
  fun g t => scatter r q.1 q.2 (fun _ _ z => v (g,z,t)) (a g t)

theorem charged_reached (x a : P.Bank) (i : ℕ) (hi : i < chargedRectCount P.k) (q : Query P.k) :
    read (chargedOne (ops P) c src x n i a q) = charged c src n (read x) (read a) i hi q := by
  let w := scratchLabel P.k
  let y := (ops P).gather i q.1.val q.2 x
  have init : selectedChart P y w q.2 = lane (P := P)
      (fun g t => collect ((chargedList P.k)[i]'hi) q.1 q.2 (read x g t)) w q.2 := by
    funext ⟨g,z,t⟩
    exact congrFun (congrFun (congrFun (gather_slot i hi q.1 q.2 x g t) w) q.2) z
  have e := charged_fire src q.2 c y n i q.1.val
  rw [init] at e
  funext g t
  rw [chargedOne,scatter_slot i hi]
  have pick : read (fire c src (n,.prepare i q.1.val q.2) y) g t w q.2 =
      fun z => advance (c (n,.prepare i q.1.val q.2)) src (sourceAxes (commonOpsAt P.k)) (w,q.2)
        (lane (P := P) (fun g t => collect ((chargedList P.k)[i]'hi) q.1 q.2 (read x g t)) w q.2) (g,z,t) :=
    funext fun z => congrFun e (g,z,t)
  dsimp only [y,w] at pick
  simp only [charged,scatter,pick]

#print axioms free_reached
#print axioms charged_reached
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
