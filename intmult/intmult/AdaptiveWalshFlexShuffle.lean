/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRoute

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 370000
variable {P : Parent}

abbrev Slice (P : Parent) := Rows P.k (H P.k P.s)

def liftRows (f : Slice P → Slice P) (x : P.Bank) := write P fun g t => f (read x g t)
def mergeRows (f : Slice P → Slice P → Slice P) (x y : P.Bank) :=
  write P fun g t => f (read x g t) (read y g t)

def routeBank (s : Chart P.k) (x : P.Bank) := liftRows (shuffle s) x

theorem gather_bank (i : ℕ) (hi : i < chargedRectCount P.k) (j : Fin (p P.k+1))
    (s : Shift P.k) (x : P.Bank) :
    (ops P).gather i j.val s x = liftRows (pool ((chargedList P.k)[i]'hi) s) (routeBank (into j) x) := by
  apply Film.ext
  intro g t
  rw [gather_slot i hi j,collect_eq]
  simp only [liftRows,routeBank,read_write]

theorem scatter_bank (i : ℕ) (hi : i < chargedRectCount P.k) (j : Fin (p P.k+1))
    (s : Shift P.k) (x a : P.Bank) :
    (ops P).scatter i j.val s x a = mergeRows (addAt ((chargedList P.k)[i]'hi) j s)
      (routeBank (away j) (liftRows (broadcast s) x)) a := by
  apply Film.ext
  intro g t
  rw [scatter_slot i hi j,scatter_eq]
  simp only [mergeRows,liftRows,routeBank,read_write]

theorem front_bank (f : Rect P.k) (x : P.Bank) :
    (ops P).front f x = routeBank (fun v => (source_split f v).wings.right.chart) x := rfl

theorem back_bank (f : Rect P.k) (x a : P.Bank) :
    (ops P).back f x a = mergeRows (fun u w => u + w)
      (routeBank (fun v => (target_split f v).wings.left.chart) x) a := by
  apply Film.ext
  intro g t
  simp only [ops,mergeRows,routeBank,liftRows,read_write]
  rfl

theorem middle_bank (f : Rect P.k) (x : P.Bank) :
    (ops P).middle f x = routeBank (fun w => (target_split f w).wings.right.chart)
      (liftRows (distribute f) (routeBank (fun v => (source_split f v).wings.left.chart) x)) := by
  apply Film.ext
  intro g t
  simp only [ops,routeBank,liftRows,read_write]
  rfl

#print axioms gather_bank
#print axioms scatter_bank
#print axioms front_bank
#print axioms back_bank
#print axioms middle_bank
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
