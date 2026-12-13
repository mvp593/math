/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexReady
import AdaptiveWalshAstraPredictSelect

namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice Credit
open private test test_easy test_eq from AdaptiveWalshAstraPredictSelect
open private route_fit route from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 1024

private theorem starts {p : Parent} {op : Cmd} {T U : ℕ} {m : Mark} {x y : Tree}
    (h : Ticket p op T U m x y) : size (m,x) ≤ U := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0
  rw [letters_here] at a
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add] at a
  exact a

theorem gate (n : ℕ) (no yes : Cmd) : ∃ u : Cmd, ∃ A : ℕ,
    ∀ p : Parent, ∀ T U : ℕ, U ≤ T → ∀ m : Mark, ∀ x y : Tree,
    Ticket p (if opcode m = n then yes else no) T U m x y → Ticket p u (A*T) (A*U) m x y := by
  have h : Easy (fun a : Mark × Tree => ((test n a.1,a.1),a.2)) :=
    ((Easy.fst.compose (test_easy n)).pair Easy.fst).pair Easy.snd
  obtain ⟨c,B,r⟩ := BoundedTask.of_time h
  let A := 3*B + 21
  refine ⟨c.join (route no yes),A,?_⟩
  intro p T U ht m x y ok env a b ha
  have l := starts ok
  have z : (send m).count+x.count+1 ≤ U := by
    change (Tree.fork (send m) x).count ≤ U at l
    rw [Tree.count] at l; omega
  have u : B*(size (m,x)+size (m,x)+1) ≤ 3*B*U := by
    have h := Nat.mul_le_mul_left B (show size (m,x)+size (m,x)+1 ≤ 3*U by omega)
    ring_nf at h ⊢; exact h
  have t := (Nat.mul_le_mul_left B (show size (m,x)+1 ≤ size (m,x)+size (m,x)+1 by omega)).trans u
  have eq : (bif test n m then yes else no) = if opcode m = n then yes else no := by
    rw [test_eq]; by_cases e : opcode m = n <;> simp [e]
  rw [← eq] at ok
  have ca : A*U = 3*B*U+21*U := by unfold A; ring
  have ca' := show U ≤ A*U by omega
  have first := (r (m,x) env a b ha).mono t (Nat.add_le_add_left (u.trans (show 3*B*U ≤ A*U by omega)) b) u
  have last := (ok env a b ha).mono le_rfl (Nat.add_le_add_left ca' b) ca'
  have both := first.join (route_fit (l := no) (r := yes) (flag := test n m) ha
    (show (send m).count+x.count+4 ≤ A*U by omega) last) (by omega)
  refine both.mono ?_ le_rfl le_rfl
  have ct : A*T = 3*B*T+21*T := by unfold A; ring
  have v := Nat.mul_le_mul_left (extra p m) (show T ≤ A*T by omega)
  have := Nat.mul_le_mul_left (3*B) ht
  simp only [Nat.add_mul,one_mul]
  omega

#print axioms gate
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
