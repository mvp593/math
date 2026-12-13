/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeGraph
import AdaptiveWalshStrokeChips

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice VisitSplice.Root Tape AstraWeighted
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

variable {P : Parent} {o : Ops P} {op : Cmd} {L : ℕ}

def Uniform (o : Ops P) (op : Cmd) (L : ℕ) := ∀ n ∈ scheduledDescending (walshWindowDegree P.k),
  ∀ saved x, Boundaries o saved x n op L

variable (c : Calls P) (src : CoreSource) (saved : P.Bank)

def update (o : Ops P) (x : P.Bank) (n : ℕ) :=
  Forecast.inject P n saved (total o c src x n (Forecast.init P x))

def predict (o : Ops P) := Phase.scale P ((scheduledDescending (walshWindowDegree P.k)).foldl
  (update c src saved o) (Forecast.seed P saved))

private theorem foldEq {α : Type} (f g : α → ℕ → α) (ns : List ℕ) (x : α)
    (h : ∀ n ∈ ns, ∀ y, f y n = g y n) : ns.foldl f x = ns.foldl g x := by
  induction ns generalizing x with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons,List.foldl_cons,h _ List.mem_cons_self]
    exact ih _ fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem Uniform.eval (h : Uniform o op L) :
    Lookup.evaluate P (driver o c) src saved = predict c src saved o :=
  congrArg (Phase.scale P) (foldEq (Lookup.advance P (driver o c) src saved)
    (update c src saved o) (scheduledDescending (walshWindowDegree P.k)) (Forecast.seed P saved)
    (fun n hn x => reached c src (h n hn saved x)))

theorem Uniform.run (h : Uniform o op L) : Routes.Legal P (driver o c) src saved op L := by
  apply legal
  suffices ∀ ns : List ℕ, (∀ n ∈ ns, n ∈ scheduledDescending (walshWindowDegree P.k)) →
      ∀ x w, w ∈ Lookup.occurs P (driver o c) src saved ns x → Boundaries o saved w.2 w.1 op L from
    this _ (fun _ hn => hn) _
  intro ns
  induction ns with
  | nil => simp [Lookup.occurs]
  | cons n ns ih =>
    intro hn x w hw
    rw [Lookup.occurs,List.mem_cons] at hw
    rcases hw with rfl|hw
    · exact h n (hn _ List.mem_cons_self) saved x
    · exact ih (fun j hj => hn j (List.mem_cons_of_mem _ hj)) _ _ hw

structure Casts (P : Parent) where
  input : Calls P
  px : Calls P
  ppx : Calls P
  z : Calls P
  checks : Programs P

def wire (o : Ops P) (a : Casts P) : Wiring P :=
  ⟨driver o a.input,driver o a.px,driver o a.ppx,driver o a.z,a.checks⟩

theorem Uniform.valid (h : Uniform o op L) (a : Casts P) (x : P.Bank) :
    Routes.Valid ((wire o a).circuit x) x op L :=
  ⟨h.run a.input .input x,h.run a.px .px _,h.run a.ppx .ppx _,h.run a.z .z _⟩

theorem play (u : Uniform o op L) (a : Casts P) (x : P.Bank) (g : Route.Good P P.k)
    (children : ∀ j ∈ ((wire o a).circuit x).ordered x, Played op L j.node) :
    Played op L ⟨P.k,P.s,P.hd,x,((wire o a).circuit x).answer x⟩ := by
  refine Played.branch _ P.hl (wire o a) g (u.valid a x) rfl ?_
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((Routes.exact_nodes _ _).mem_iff.mp hm)
  exact children j hj

/-- A single dispatch command for the five routed kernels, including the
source and target changes of coordinates outside the two free spines. -/
theorem compiled (g s l m t : Cmd) (G S L₀ M T : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ P : Parent, ∀ o : Ops P, Chips P o g s l m t G S L₀ M T →
    ∀ a : Casts P, ∀ x : P.Bank,
    (∀ j ∈ ((wire o a).circuit x).ordered x, Played cmd K j.node) →
    Played cmd K ⟨P.k,P.s,P.hd,x,((wire o a).circuit x).answer x⟩ := by
  obtain ⟨cmd,K,run⟩ := compile g s l m t G S L₀ M T
  exact ⟨cmd,K,fun P o h a x => play (run P o h) a x h.good⟩

#print axioms compiled
#print axioms Uniform.eval
#print axioms play
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
