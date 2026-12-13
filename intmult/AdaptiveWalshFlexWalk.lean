/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
open private turns_append from AdaptiveWalshAstraPredictReady
noncomputable section
set_option maxHeartbeats 350000
variable {P : Parent}

abbrev Check := Mark → Tree → Tree → Prop

structure Walk (d : Driver P) (src : CoreSource) (R : Check) (ls : List (Block P.k)) (x y : State P) : Prop where
  out : ls.foldl (Tape.next P d src) x = y
  live : ∀ u ∈ turns P d src ls x, R (mark P u.1) (packed P u.2) (packed P (d.work u.1 u.2))

namespace Walk
variable {d : Driver P} {src : CoreSource} {R : Check} {x y z : State P} {bs cs : List (Block P.k)}

theorem add (a : Walk d src R bs x y) (b : Walk d src R cs y z) : Walk d src R (bs++cs) x z := by
  refine ⟨by rw [List.foldl_append,a.out,b.out],?_⟩
  rw [turns_append,a.out]
  exact fun u hu => (List.mem_append.mp hu).elim (a.live u) (b.live u)

theorem one {b : Block P.k} (hv : req (scheduledFreeRoles P.k) b = [])
    (h : d.work b x = y) (r : R (mark P b) (packed P x) (packed P y)) : Walk d src R [b] x y := by
  refine ⟨by simp only [List.foldl_cons,List.foldl_nil,Tape.next,visits,hv,List.map_nil,h,Prod.mk.eta],?_⟩
  intro u hu
  simp only [turns,List.mem_singleton] at hu
  subst u
  simpa only [h] using r

theorem many {α : Type} (ls : List α) (blocks : α → List (Block P.k)) (frame : P.Bank → State P)
    (step : P.Bank → α → P.Bank)
    (h : ∀ i ∈ ls, ∀ a, Walk d src R (blocks i) (frame a) (frame (step a i))) (a : P.Bank) :
    Walk d src R (ls.flatMap blocks) (frame a) (frame (ls.foldl step a)) := by
  induction ls generalizing a with
  | nil => exact ⟨rfl,by simp [turns]⟩
  | cons i ls ih =>
    rw [List.flatMap_cons,List.foldl_cons]
    exact (h i List.mem_cons_self a).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)

#print axioms many
#print axioms one
end Walk
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
