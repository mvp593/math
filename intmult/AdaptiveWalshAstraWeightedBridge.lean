/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedExtract

/-! Contextual composition around the dispatching pair of calls. Only the
local clocks are rescaled; the middle call is charged once at its original
clock and original peak plus a *single* parked header. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 1100000

def Executes (env : Env) (cmd : Cmd) (input output : Tree) (T S : ℕ) :=
  ∀ r b, DeckCap b r → BoundedFits env cmd (pile 0 input r) (pile 0 output r) T (b+S) S

def beside (cmd : Cmd) := splitRoot 0 (fun _ => .pass) (cmd.join (Code.pack 0))

variable {env : Env} {cmd cmd' : Cmd} {x y z : Tree} {t s u v : ℕ}

theorem Executes.beside (h : Executes env cmd x y t s) (w : Tree) :
    Executes env (AstraWeighted.beside cmd) (.fork x w) (.fork y w) (t+8) (s+w.count+2) := by
  intro r b hr
  have sub := h (pile 0 w r) _ (hr.pile 0 w)
  let cap := b+(s+w.count+2)
  let depth := s+w.count+2
  have headroom : b+w.count+s+1 ≤ cap := by unfold cap; omega
  have first := sub.mono le_rfl (by omega : b+w.count+s ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have initial : DeckCap (b+w.count+s) (pile 0 x (pile 0 w r)) := run.start
  have finalCap : DeckCap (b+w.count+s) (pile 0 y (pile 0 w r)) := run.finish
  have last := BoundedFits.pack y w r 0 env (depth := depth) (finalCap.coverFork.mono headroom)
  have both := BoundedFits.pair (c := fun _ => .pass) (first.join last (by unfold depth; omega))
    (initial.coverFork.mono headroom) (by unfold depth; omega)
  exact both.mono (by omega) le_rfl le_rfl

theorem Executes.seq (h : Executes env cmd x y t s) (f : Executes env cmd' y z u v) :
    Executes env (cmd.join cmd') x z (t+u+2) (max (s+1) v) := by
  intro r b hr
  have hs : s ≤ max (s+1) v := (Nat.le_succ _).trans (le_max_left _ _)
  have hv : v ≤ max (s+1) v := le_max_right _ _
  exact ((h r b hr).mono le_rfl (Nat.add_le_add_left hs b) le_rfl).join
    ((f r b hr).mono le_rfl (Nat.add_le_add_left hv b) hv) (le_max_left _ _)

theorem Executes.mono (h : Executes env cmd x y t s) (ht : t ≤ u) (hs : s ≤ v) : Executes env cmd x y u v :=
  fun r b hr => (h r b hr).mono ht (Nat.add_le_add_left hs b) hs

structure Bill where
  form : SweepRate
  solve : SolveRate
  first : ℕ
  last : ℕ

variable {p : Parent}

def Bill.clock (b : Bill) (a c : p.Bank) :=
    b.first*(routePrice p+(b.form.budget p).1+1) +
    b.last*((costs b.solve a c).1+1) + 12

def Bill.arena (b : Bill) (a c : p.Bank) :=
    max (b.first*(p.volume+(b.form.budget p).2+1))
      (b.last*((costs b.solve a c).2+1)) + p.volume + 4

def Raw (env : Env) (cmd : Cmd) (px x a c : p.Bank) (T S : ℕ) :=
  Executes env cmd (send (pairInput px x)) (send (p.words a,p.words c)) T S

def Whole (env : Env) (cmd : Cmd) (b : Bill) (px x a c : p.Bank) (T S : ℕ) :=
  Executes env cmd (send (pair px x)) (send (results a c)) (T + b.clock a c) (S + b.arena a c)

theorem bridge (core : Cmd) : ∃ cmd : Cmd, ∃ b : Bill, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → ∀ σ, Path p σ →
    ∀ (px x a c : p.Bank) env T S, Raw env core px x a c T S → Whole env cmd b px x a c T S := by
  obtain ⟨cut,m⟩ := minted_exists
  let J := {p : Parent // WireReady cut p ∧ 4076863488 ≤ Nat.clog 2 (2+p.k)}
  let I := (q : J) × q.val.Bank × q.val.Bank
  let P (i : I) := i.1.val
  have hr (i : I) : WireReady cut (P i) := i.1.property.1
  let X (i : I) : (P i).Bank := i.2.1
  let Y (i : I) : (P i).Bank := i.2.2
  obtain ⟨f,pre,C,hpre⟩ := prepare m P hr X Y (fun i => i.1.property.2)
  obtain ⟨g,finish,D,hpost⟩ := extract m P hr X Y
  refine ⟨pre.join ((beside core).join finish),⟨f,g,C,D⟩,?_⟩
  filter_upwards [eventually_ge_atTop cut,Root.agenda_descendant_guards_eventually,
    eventually_clog_ge 4076863488] with k hk hg hc p hpk σ path px x a c env T S h
  subst k
  obtain ⟨hσ,root,t,hm,hd⟩ := path
  obtain ⟨hw,hlo,hhi⟩ := hg _ hσ _ _ _ hm hd
  have hP : WireReady cut p := ⟨hk,hw,hlo,hhi⟩
  let q : J := ⟨p,hP,hc⟩
  have prep : Executes env pre (send (pair px x)) (send (pairInput px x,wire p))
      (C*(routePrice p+(f.budget p).1+1)) (C*(p.volume+(f.budget p).2+1)) :=
    hpre ⟨q,px,x⟩ env
  have fin : Executes env finish (send (post a c)) (send (results a c))
      (D*((costs g a c).1+1)) (D*((costs g a c).2+1)) := hpost ⟨q,a,c⟩ env
  refine (prep.seq (((Executes.beside h (send (wire p))).seq fin))).mono ?_ ?_
  · simp only [Bill.clock]; omega
  · have hw' : (send (wire p)).count ≤ p.volume := (m.sizes _ hP).1
    simp only [Bill.arena]; omega

#print axioms Executes.beside
#print axioms bridge
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
