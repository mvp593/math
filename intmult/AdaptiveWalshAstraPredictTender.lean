/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictDispatch
import AdaptiveWalshAstraPredictCredit

/-! One physical interpreter command for a mixed predictor event. Ordinary
operations run on a mark and the whole state; recursive instructions park
the outer context, call the existing single-job splice, and reattach the
context. The recursive call remains lexical index *one*, not a nested
batch. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable (p : Parent)

open private route route_fit keep keep_fit align from AdaptiveWalshAstraPredictDispatch

def Ticket (op : Cmd) (U : ℕ) (m : Mark) (x y : Tree) : Prop :=
  ∀ (env : Env) (r : Deck) (b : ℕ), DeckCap b r →
    BoundedFits env op (pile 0 (.fork (send m) x) r) (pile 0 y r) ((extra p m+1)*U) (b+U) U

def Valid (op body : Cmd) (env : Env) (time : Projected → ℕ) (d C K U S : ℕ) : Event → Prop
  | .work m x y => Ticket p op U m x y
  | .child j _ => overhead d C K j ≤ 15*K*U ∧ size j.side ≤ 2*U ∧ Port.Permit body env time S (reached j)

/-- Dispatch one event in the physical loop. The parked context is data,
not a factor on the child time or on either child peak. -/
theorem dispatch (op : Cmd) : ∃ d C K B : ℕ, ∃ cmd : Cmd,
    ∀ (loop body : Cmd) (env : Env) (time : Projected → ℕ) (U S : ℕ), 1 ≤ U →
    ∀ p : Parent, ∀ e : Event, size e.header ≤ U → e.input.count ≤ U → Valid p op body env time d C K U S e →
    ∀ a b, DeckCap b a → BoundedFits (loop :: body :: env) cmd
      (pile 0 (.fork (send e.header) e.input) a) (pile 0 e.output a)
      (B*U + (fee p e*U + e.bill (time ∘ reached))) (b+(S+B*U)) (S+B*U) := by
  obtain ⟨d,C,K,c,run⟩ := Job.invoke
  obtain ⟨r,A,runs⟩ := align
  let B := A + 15*K + 40
  refine ⟨d,C,K,B,route op (r.join (keep c)),?_⟩
  intro loop body env time U S hU p e hh hx ready a b ha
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
      (by simp only [Event.bill,fee,Nat.add_mul]; omega) le_rfl le_rfl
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
      (by simp only [Event.bill,fee,Function.comp_def,zero_mul]; omega) le_rfl le_rfl

#print axioms dispatch
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
