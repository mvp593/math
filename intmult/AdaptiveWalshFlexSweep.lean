/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWalk

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 1024
variable {P : Parent} (o : Ops P) (R : Check) (saved x : P.Bank) (n : ℕ)

def hit (b : Block P.k) (u : State P) := R (mark P b) (packed P u) (packed P (work o b u))

structure Sweep : Prop where
  enter : ∀ i < chargedRectCount P.k, ∀ q : Query P.k, ∀ a,
    hit o R (n,.prepare i q.1.val q.2) (base saved x a)
  leave : ∀ i < chargedRectCount P.k, ∀ q : Query P.k, ∀ a y,
    hit o R (n,.collect i q.1.val q.2) (exposed saved x a y)
  load : ∀ f ∈ freeList P.k, ∀ a, hit o R (n,.source f) (base saved x a)
  route : ∀ f ∈ freeList P.k, ∀ a y, hit o R (n,.deliver f) (exposed saved x a y)
  store : ∀ f ∈ freeList P.k, ∀ a y, hit o R (n,.commit f) (exposed saved x a y)

variable {o R saved x n}

theorem Sweep.walk (h : Sweep o R saved x n) (c : Calls P) (src : CoreSource) (a : P.Bank) :
    Walk (Forecast.wrap P saved (driver o c)) src R (Forecast.body P.k n) (base saved x a)
      (base saved x (total o c src x n a)) := by
  have eq : Tape.next P (Forecast.wrap P saved (driver o c)) src = step o c src saved := rfl
  unfold Forecast.body total
  refine Walk.add (Walk.many _ _ (base saved x) (fun t i =>
    (scheduledChargedEntries P.k).foldl (chargedOne o c src x n i) t) ?_ a)
    (Walk.many _ _ (base saved x) _ ?_ _)
  · intro i hi
    refine Walk.many _ _ (base saved x) _ ?_
    intro q _ z
    constructor
    · simp only [common,List.foldl_cons,List.foldl_nil,eq,prepare,collect,chargedOne]
    · simp only [common,turns,List.mem_cons,List.not_mem_nil,or_false,eq,prepare]
      rintro _ (rfl|rfl)
      · exact h.enter i (List.mem_range.mp hi) q z
      · exact h.leave i (List.mem_range.mp hi) q z _
  · intro f hf z
    constructor
    · simp only [sides,List.foldl_cons,List.foldl_nil,eq,source,deliver,commit,freeOne]
    · simp only [sides,turns,List.mem_cons,List.not_mem_nil,or_false,eq,source,deliver]
      rintro _ (rfl|rfl|rfl)
      · exact h.load f hf z
      · exact h.route f hf z _
      · exact h.store f hf z _

#print axioms Sweep.walk
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
