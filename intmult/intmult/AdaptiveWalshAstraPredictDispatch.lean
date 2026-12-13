/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictEvents

/-! One physical interpreter command for a mixed predictor event. Ordinary
operations run on a mark and the whole state; recursive instructions park
the outer context, call the existing single-job splice, and reattach the
context. The recursive call remains lexical index *one*, not a nested
batch. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

def Ordinary (op : Cmd) (U : ℕ) (m : Mark) (x y : Tree) : Prop :=
  ∀ (env : Env) (r : Deck) (b : ℕ), DeckCap b r →
    BoundedFits env op (pile 0 (.fork (send m) x) r) (pile 0 y r) U (b+U) U

def Ready (op body : Cmd) (env : Env) (time : Projected → ℕ) (d C K U S : ℕ) : Event → Prop
  | .work m x y => Ordinary op U m x y
  | .child j _ => overhead d C K j ≤ 15*K*U ∧ size j.side ≤ 2*U ∧ Port.Permit body env time S (reached j)

private def route (l r : Cmd) :=
  splitRoot 0 (fun _ => .pass) (decodeBit ((pack 0).join l) ((pack 0).join r))

private theorem route_fit {env : Env} {l r : Cmd} {flag : Bool} {x y h : Tree} {a : Deck}
    {t b s : ℕ} (ha : DeckCap b a) (cap : h.count+x.count+4 ≤ s)
    (run : BoundedFits env (bif flag then r else l) (pile 0 (.fork h x) a) (pile 0 y a) t (b+s) s) :
    BoundedFits env (route l r) (pile 0 (.fork (.fork (.atom flag) h) x) a)
      (pile 0 y a) (t+15) (b+s) s := by
  have start := (ha.pile 0 (.fork (.fork (.atom flag) h) x)).mono (show _ ≤ b+s by simp only [Tree.count]; omega)
  have hpack := BoundedFits.pack h x a 0 env (depth := 0)
    ((ha.pile 0 (.fork h x)).mono (show _ ≤ b+s by simp only [Tree.count]; omega))
  have join := hpack.join run (by omega)
  have k : BoundedFits env (bif flag then (pack 0).join r else (pack 0).join l)
      (pile 0 h (pile 0 x a)) (pile 0 y a) (1 + t + 2) (b+s) s := by
    cases flag <;> exact join
  exact (BoundedFits.pair (c := fun _ => .pass)
    (BoundedFits.decodeBit k start.exposeFork (by omega)) start (by omega)).mono (by omega) le_rfl le_rfl

private def keep (c : Cmd) := splitRoot 0 (fun _ => .pass) (c.join (pack 0))

private theorem keep_fit {env : Env} {c : Cmd} {x y z : Tree} {a : Deck} {t b s : ℕ}
    (h : BoundedFits env c (pile 0 x (pile 0 z a)) (pile 0 y (pile 0 z a)) t b s) :
    BoundedFits env (keep c) (pile 0 (.fork x z) a) (pile 0 (.fork y z) a) (t+7) (b+1) (s+1) := by
  have u := h.mono le_rfl (Nat.le_succ b) le_rfl
  obtain ⟨n,hn,r⟩ := h
  have hs : DeckCap b (pile 0 x (pile 0 z a)) := r.start
  have hf : DeckCap b (pile 0 y (pile 0 z a)) := r.finish
  have q := BoundedFits.pack y z a 0 env (depth := s+1) hf.coverFork
  exact (BoundedFits.pair (c := fun _ => .pass) (u.join q le_rfl) hs.coverFork
    (by omega)).mono (by omega) le_rfl le_rfl

private def rotate (x : Tree × Tree × Tree) := ((x.1,x.2.1),x.2.2)

private theorem align : ∃ c : Cmd, ∃ A : ℕ, ∀ env (x y z : Tree) (U : ℕ),
    1 ≤ U → x.count ≤ U → (Tree.fork y z).count ≤ U → ∀ a b, DeckCap b a →
    BoundedFits env c (pile 0 (.fork x (.fork y z)) a) (pile 0 (.fork (.fork x y) z) a)
      (A*U) (b+A*U) (A*U) := by
  have h : Easy rotate := by unfold rotate; fun_prop
  obtain ⟨c,B,w⟩ := BoundedTask.of_time h
  refine ⟨c,7*B,?_⟩
  intro env x y z U pos hx hy a b ha
  have hs : size (x,y,z) ≤ 3*U := by
    change (Tree.fork x (.fork y z)).count ≤ _
    rw [Tree.count]; omega
  have ht : B*(size (x,y,z)+size (x,y,z)+1) ≤ 7*B*U := by
    apply (Nat.mul_le_mul_left B (show size (x,y,z)+size (x,y,z)+1 ≤ 7*U by omega)).trans
    exact le_of_eq (by ring)
  have hu := (Nat.mul_le_mul_left B (show size (x,y,z)+1 ≤ size (x,y,z)+size (x,y,z)+1 by omega)).trans ht
  exact (w (x,y,z) env a b ha).mono hu (Nat.add_le_add_left ht _) ht

/-- Dispatch one event in the physical loop. The parked context is data,
not a factor on the child time or on either child peak. -/
theorem dispatch (op : Cmd) : ∃ d C K B : ℕ, ∃ cmd : Cmd,
    ∀ (loop body : Cmd) (env : Env) (time : Projected → ℕ) (U S : ℕ), 1 ≤ U →
    ∀ e : Event, size e.header ≤ U → e.input.count ≤ U → Ready op body env time d C K U S e →
    ∀ a b, DeckCap b a → BoundedFits (loop :: body :: env) cmd
      (pile 0 (.fork (send e.header) e.input) a) (pile 0 e.output a)
      (B*U + e.bill (time ∘ reached)) (b+(S+B*U)) (S+B*U) := by
  obtain ⟨d,C,K,c,run⟩ := Job.invoke
  obtain ⟨r,A,runs⟩ := align
  let B := A + 15*K + 40
  refine ⟨d,C,K,B,route op (r.join (keep c)),?_⟩
  intro loop body env time U S hU e hh hx ready a b ha
  have scale : B*U = A*U + 15*K*U + 40*U := by unfold B; ring
  cases e with
  | work m x y =>
    change size (Sum.inl (β := Child) m) ≤ U at hh
    rw [size_inl] at hh
    change x.count ≤ U at hx
    have cap : (send m).count + x.count + 4 ≤ S+B*U := by change size m + x.count + 4 ≤ _; omega
    have z := (ready (loop :: body :: env) a b ha).mono le_rfl (show _ ≤ b+(S+B*U) by omega)
      (show _ ≤ S+B*U by omega)
    exact (route_fit (flag := false) (l := op) (r := r.join (keep c)) ha cap z).mono
      (by simp only [Event.bill]; omega) le_rfl le_rfl
  | child j z =>
    change size (Sum.inr (α := Mark) j.instruction) ≤ U at hh
    rw [size_inr] at hh
    change (Tree.fork (send j.row) z).count ≤ U at hx
    obtain ⟨ho,hs,permit⟩ := ready
    unfold overhead at ho
    change (send j.side).count ≤ 2*U at hs
    have hz : z.count ≤ U := by simp only [Tree.count] at hx; omega
    have cap : (send j.instruction).count + (Tree.fork (send j.row) z).count + 4 ≤ S+B*U := by
      change size j.instruction + _ + 4 ≤ _; omega
    have f := runs (loop :: body :: env) (send j.instruction) (send j.row) z U hU
      (show size j.instruction ≤ U by omega) hx a b ha
    have q := run j loop body env (time (reached j)) S permit _ _ (ha.pile 0 z)
    have saved := keep_fit q
    have first := f.mono le_rfl (show _ ≤ b+(S+B*U) by omega) le_rfl
    have last := saved.mono le_rfl (show _ ≤ b+(S+B*U) by omega) (show _ ≤ S+B*U by omega)
    have both := first.join last (by omega)
    exact (route_fit (flag := true) (l := op) (r := r.join (keep c)) ha cap both).mono
      (by simp only [Event.bill,Function.comp_def]; omega) le_rfl le_rfl

#print axioms dispatch
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
