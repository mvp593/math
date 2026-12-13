/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeDriver

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape
open private turns_append from AdaptiveWalshAstraPredictReady
open private p from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 1024

variable {P : Parent} (o : Ops P) (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ)

abbrev Query (k : ℕ) := Fin (p k+1) × Fin (walshShiftCount k)

def chargedOne (i : ℕ) (a : P.Bank) (q : Query P.k) :=
  o.scatter i q.1.val q.2 (fire c src (n,.prepare i q.1.val q.2) (o.gather i q.1.val q.2 x)) a

def freeOne (a : P.Bank) (f : Rect P.k) :=
  o.back f (fire c src (n,.deliver f) (o.middle f (fire c src (n,.source f) (o.front f x)))) a

def total (a : P.Bank) :=
  let z := (List.range (chargedRectCount P.k)).foldl (fun t i =>
    (scheduledChargedEntries P.k).foldl (chargedOne o c src x n i) t) a
  (freeList P.k).foldl (freeOne o c src x n) z

variable (op : Cmd) (L : ℕ)

def atMark (b : Block P.k) (u : State P) :=
  Routes.Local op L P b (packed P u) (packed P (work o b u))

structure Boundaries : Prop where
  enter : ∀ i < chargedRectCount P.k, ∀ q : Query P.k, ∀ a,
    atMark o op L (n,.prepare i q.1.val q.2) (base saved x a)
  leave : ∀ i < chargedRectCount P.k, ∀ q : Query P.k, ∀ a y,
    atMark o op L (n,.collect i q.1.val q.2) (exposed saved x a y)
  load : ∀ f ∈ freeList P.k, ∀ a, atMark o op L (n,.source f) (base saved x a)
  route : ∀ f ∈ freeList P.k, ∀ a y, atMark o op L (n,.deliver f) (exposed saved x a y)
  store : ∀ f ∈ freeList P.k, ∀ a y, atMark o op L (n,.commit f) (exposed saved x a y)

structure Pass (bs : List (Block P.k)) (a z : P.Bank) : Prop where
  out : bs.foldl (step o c src saved) (base saved x a) = base saved x z
  localRun : ∀ u ∈ turns P (Forecast.wrap P saved (driver o c)) src bs (base saved x a),
    atMark o op L u.1 u.2

variable {o c src saved x n op L}

theorem Pass.append {bs ds : List (Block P.k)} {a b z : P.Bank}
    (h : Pass o c src saved x op L bs a b) (g : Pass o c src saved x op L ds b z) :
    Pass o c src saved x op L (bs ++ ds) a z := by
  refine ⟨by rw [List.foldl_append,h.out,g.out],?_⟩
  rw [turns_append,← step,h.out]
  exact fun u hu => (List.mem_append.mp hu).elim (h.localRun u) (g.localRun u)

theorem many {α : Type} (ls : List α) (blocks : α → List (Block P.k)) (next : P.Bank → α → P.Bank)
    (h : ∀ i ∈ ls, ∀ a, Pass o c src saved x op L (blocks i) a (next a i)) (a : P.Bank) :
    Pass o c src saved x op L (ls.flatMap blocks) a (ls.foldl next a) := by
  induction ls generalizing a with
  | nil => exact ⟨rfl,by simp [turns]⟩
  | cons i ls ih =>
    rw [List.flatMap_cons,List.foldl_cons]
    exact (h i List.mem_cons_self a).append (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)

variable (c src)

theorem body (h : Boundaries o saved x n op L) (a : P.Bank) :
    Pass o c src saved x op L (Forecast.body P.k n) a (total o c src x n a) := by
  unfold Forecast.body total
  refine Pass.append (many _ _ (fun t i =>
    (scheduledChargedEntries P.k).foldl (chargedOne o c src x n i) t) ?_ a) (many _ _ _ ?_ _)
  · intro i hi
    refine many _ _ _ ?_
    intro q _ z
    constructor
    · simp only [common,List.foldl_cons,List.foldl_nil,prepare,collect,chargedOne]
    · simp only [common,turns,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact h.enter i (List.mem_range.mp hi) q z
      · exact h.leave i (List.mem_range.mp hi) q z _
  · intro f hf z
    constructor
    · simp only [sides,List.foldl_cons,List.foldl_nil,source,deliver,commit,freeOne]
    · simp only [sides,turns,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl|rfl)
      · exact h.load f hf z
      · exact h.route f hf z _
      · exact h.store f hf z _

theorem legal (h : ∀ w ∈ Lookup.stages P (driver o c) src saved, Boundaries o saved w.2 w.1 op L) :
    Routes.Legal P (driver o c) src saved op L := by
  constructor
  · intro w hw
    exact congrArg Prod.snd (body c src (h w hw) (Forecast.init P w.2)).out
  · intro w hw
    exact (body c src (h w hw) (Forecast.init P w.2)).localRun

theorem reached (h : Boundaries o saved x n op L) :
    Lookup.advance P (driver o c) src saved x n = Forecast.inject P n saved
      (total o c src x n (Forecast.init P x)) :=
  congrArg (Forecast.inject P n saved) (congrArg Prod.fst (body c src h (Forecast.init P x)).out)

#print axioms reached
#print axioms legal
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
