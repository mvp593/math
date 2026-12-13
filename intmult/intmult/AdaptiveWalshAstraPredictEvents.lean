/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictScript
import AdaptiveWalshAstraPredictPort

/-! Thread the actual reached bank through the mixed schedule. The state
is one exposed bank and one parked context tree (e.g. immutable input,
Horner and pending pencil banks). Ordinary work may change both; a child
can only change its physical lane in the exposed bank. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

abbrev State (p : Parent) := p.Bank × Tree

def packed (p : Parent) (s : State p) := Tree.fork (send (p.words s.1)) s.2

structure Driver (p : Parent) where
  work : Block p.k → State p → State p
  prog : Block p.k → p.Programs

inductive Event where
  | work (m : Mark) (input output : Tree)
  | child (j : Job) (parked : Tree)

namespace Event

def header : Event → Op
  | .work m _ _ => .inl m
  | .child j _ => .inr j.instruction

def input : Event → Tree
  | .work _ x _ => x
  | .child j z => .fork (send j.row) z

def output : Event → Tree
  | .work _ _ y => y
  | .child j z => .fork (send j.next) z

def bill (price : Job → ℕ) : Event → ℕ
  | .work .. => 0
  | .child j _ => price j

end Event

variable (p : Parent) (d : Driver p) (src : CoreSource)

abbrev Turn (p : Parent) := Block p.k × State p

def next (x : State p) (b : Block p.k) : State p :=
  let a := d.work b x
  ((visits src (scheduledFreeRoles p.k) b).foldl (p.advance (d.prog b)) a.1,a.2)

def turns : List (Block p.k) → State p → List (Turn p)
  | [],_ => []
  | b :: bs,x => (b,x) :: turns bs (next p d src x b)

def log (x : State p) := turns p d src (plan p.k) x

def result (x : State p) := (plan p.k).foldl (next p d src) x

def calls (rs : List (Lane p.k)) (u : Turn p) :=
  p.jobs (d.prog u.1) (visits src rs u.1) (d.work u.1 u.2).1

def reachedJobs (x : State p) := (log p d src x).flatMap (calls p d src (scheduledFreeRoles p.k))

def span (u : Turn p) :=
  let a := d.work u.1 u.2
  Event.work (mark p u.1) (packed p u.2) (packed p a) ::
    (calls p d src (canonical p.k) u).map fun j => Event.child j a.2

def events (x : State p) := (log p d src x).flatMap (span p d src)

theorem project (bs : List (Block p.k)) (x : State p) : (turns p d src bs x).map Prod.fst = bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [turns,List.map_cons,ih]

theorem orderedJobs (x : State p) :
    (reachedJobs p d src x).map Job.p = (p.predictorVisits src).map p.site := by
  have e := plan_visits p src
  rw [← project p d src (plan p.k) x,List.flatMap_map] at e
  simp only [reachedJobs,log,← e,List.map_flatMap,calls,p.jobs_visits]

private theorem jobInstructions (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    (p.jobs prog vs x).map Job.instruction = vs.map p.ins := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [Parent.jobs,List.map_cons,ih]; rfl

theorem span_headers (u : Turn p) :
    (span p d src u).map Event.header = chunk p src (canonical p.k) u.1 := by
  simp only [span,List.map_cons,Event.header,chunk,calls,List.map_map,Function.comp_def]
  rw [show (fun j : Job => Sum.inr (α := Mark) j.instruction) = Sum.inr ∘ Job.instruction from rfl,
    ← List.map_map,jobInstructions,List.map_map]; rfl

theorem event_headers (x : State p) :
    (events p d src x).map Event.header = script p src (canonical p.k) := by
  unfold script
  rw [← project p d src (plan p.k) x,List.flatMap_map]
  simp only [events,log,List.map_flatMap,span_headers]

private theorem extend (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) (z : Tree)
    {es : List Event} {y : Tree}
    (h : Chain Event.input Event.output (packed p (vs.foldl (p.advance prog) x,z)) es y) :
    Chain Event.input Event.output (packed p (x,z))
      (((p.jobs prog vs x).map (fun j => Event.child j z)) ++ es) y := by
  induction vs generalizing x with
  | nil => exact h
  | cons v vs ih => exact .cons (Event.child (p.job prog v x) z) (ih _ h)

theorem chain (x : State p) : Chain Event.input Event.output (packed p x)
    (events p d src x) (packed p (result p d src x)) := by
  unfold events log result
  induction plan p.k generalizing x with
  | nil => exact .nil _
  | cons b bs ih =>
    simp only [turns,List.flatMap_cons,span,List.cons_append,List.foldl_cons]
    refine Chain.cons (payload := Event.input) (reply := Event.output) (Event.work (mark p b) (packed p x) (packed p (d.work b x))) ?_
    apply extend p (d.prog b) (visits src (canonical p.k) b) (d.work b x).1 (d.work b x).2
    rw [((same p (d.prog b) src b) (d.work b x).1).1]
    exact ih _

theorem bill (time : Projected → ℕ) (x : State p) :
    ((events p d src x).map (Event.bill (time ∘ reached))).sum =
      ((reachedJobs p d src x).map (time ∘ reached)).sum := by
  unfold events reachedJobs
  induction log p d src x with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih]
    have h := (((same p (d.prog u.1) src u.1) (d.work u.1 u.2).1).2.map time).sum_eq
    simp only [List.map_map] at h
    simp only [span,List.map_cons,List.map_map,Function.comp_def,Event.bill,List.sum_cons,zero_add,calls]
    exact congrArg (· + _) h

#print axioms orderedJobs
#print axioms event_headers
#print axioms chain
#print axioms bill
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
