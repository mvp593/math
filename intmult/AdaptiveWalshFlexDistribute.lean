/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWaveRun
import AdaptiveWalshFlexScatter

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open private p queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 430000
variable {k : ℕ} {P : Parent}

def dispatch (q : HermiteFraction) (c : Chart k) (s : Shift k) (v : WalshFilmLabel k) : Wave k :=
  (fun _ => c v,[(q,(scratchLabel k,s),(v,s))])

/-- Read scratch through the target's chart. This gives exactly the same
updates as routing an entire broadcast bank, without building that bank. -/
theorem dispatch_eq (q : HermiteFraction) (c : Chart P.k) (s : Shift P.k)
    (l : List (WalshFilmLabel P.k)) (x a : P.Bank) :
    waves (dispatch q c s) l x a = edges (routeBank c (liftRows (broadcast s) x)) a
      (fanOut q id (l.map (fun v => (v,s)))) := by
  induction l generalizing a with
  | nil => rfl
  | cons v l ih =>
    have eq : sendEdge (routeBank (fun _ => c v) x) a (q,(scratchLabel P.k,s),(v,s)) =
        sendEdge (routeBank c (liftRows (broadcast s) x)) a (q,(v,s),(v,s)) := by
      apply Film.ext
      intro g t
      funext w b z
      rw [edge_read,edge_read]
      simp only [routeBank,liftRows,read_write,shuffle,broadcast]
    exact (ih _).trans (congrArg (fun a' => edges (routeBank c (liftRows (broadcast s) x)) a'
      (fanOut q id (l.map (fun v => (v,s))))) eq)

theorem dispatch_credits (r : Lookup.ChargedRow P.k) (j : Fin (p P.k+1)) (s : Shift P.k)
    (c : Chart P.k) (x a : P.Bank) :
    waves (dispatch (Lookup.chargedWord r (j.cast (queries_eq P.k)) s) c s) (Gather.destinations r) x a =
      mergeRows (addAt r j s) (routeBank c (liftRows (broadcast s) x)) a := by
  rw [dispatch_eq,← credits_eq]; rfl

#print axioms dispatch_eq
#print axioms dispatch_credits
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
