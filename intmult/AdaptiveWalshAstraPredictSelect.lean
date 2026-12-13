/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCash

/-! A fixed three-way scalar decoder plus fallback to the other ordinary
markers. The opcode is read from the generated wire, not by an oracle. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice
open private route_fit route from AdaptiveWalshAstraPredictDispatch
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

def opcode (m : Mark) := m.2.2.1.length

private def test (n : ℕ) (m : Mark) :=
  Iter.small (m.2.2.1,tally (n+1)) && !(Iter.small (m.2.2.1,tally n))

private theorem test_eq (n : ℕ) (m : Mark) : test n m = decide (opcode m = n) := by
  simp only [test,Iter.small,opcode,tally_length]
  rcases lt_trichotomy m.2.2.1.length n with a|a|a
  · simp [a,a.ne]
  · simp [a]
  · simp [a.ne',show ¬ m.2.2.1.length < n+1 by omega]

private theorem test_easy (n : ℕ) : Easy (test n) := by
  have h (i : ℕ) : Easy (fun m : Mark => Iter.small (m.2.2.1,tally i)) := by fun_prop
  exact ((h (n+1)).pair (h n)).compose (Easy.finite (fun x : Bool × Bool => x.1 && !x.2))

private theorem starts {p : Parent} {op : Cmd} {U : ℕ} {m : Mark} {x y : Tree}
    (h : Ticket p op U m x y) : size (m,x) ≤ U := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0
  rw [letters_here] at a
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add] at a
  exact a

theorem gate (n : ℕ) (no yes : Cmd) : ∃ u : Cmd, ∃ A : ℕ,
    ∀ p : Parent, ∀ U : ℕ, ∀ m : Mark, ∀ x y : Tree,
    Ticket p (if opcode m = n then yes else no) U m x y → Ticket p u (A*U) m x y := by
  have h : Easy (fun a : Mark × Tree => ((test n a.1,a.1),a.2)) :=
    ((Easy.fst.compose (test_easy n)).pair Easy.fst).pair Easy.snd
  obtain ⟨c,B,r⟩ := BoundedTask.of_time h
  let A := 3*B + 21
  refine ⟨c.join (route no yes),A,?_⟩
  intro p U m x y ok env a b ha
  have l := starts ok
  have z : (send m).count+x.count+1 ≤ U := by change (Tree.fork (send m) x).count ≤ U at l; simpa [Tree.count,add_comm,add_left_comm,add_assoc] using l
  have pos : 1 ≤ U := by omega
  have u : B*(size (m,x)+size (m,x)+1) ≤ 3*B*U := by
    have h := Nat.mul_le_mul_left B (show size (m,x)+size (m,x)+1 ≤ 3*U by omega)
    ring_nf at h ⊢; exact h
  have t : B*(size (m,x)+1) ≤ 3*B*U := by
    exact (Nat.mul_le_mul_left B (show size (m,x)+1 ≤ size (m,x)+size (m,x)+1 by omega)).trans u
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
  have v := Nat.mul_le_mul_left (extra p m) ca'
  simp only [Nat.add_mul,one_mul]
  omega

def choose (fallback init half add : Cmd) (m : Mark) :=
  if opcode m = 0 then init else if opcode m = 1 then half else if opcode m = 7 then add else fallback

theorem mux (fallback init half add : Cmd) : ∃ u : Cmd, ∃ A : ℕ,
    ∀ p : Parent, ∀ U : ℕ, ∀ m : Mark, ∀ x y : Tree,
    Ticket p (choose fallback init half add m) U m x y → Ticket p u (A*U) m x y := by
  obtain ⟨c,C,g₇⟩ := gate 7 fallback add
  obtain ⟨d,D,g₁⟩ := gate 1 c half
  obtain ⟨e,E,g₀⟩ := gate 0 d init
  refine ⟨e,E*(D*(C+1)+1),?_⟩
  intro p U m x y h
  unfold choose at h
  rw [Nat.mul_assoc]
  apply g₀
  by_cases n : opcode m = 0
  · rw [ite_eq_left n] at h ⊢
    exact h.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [ite_eq_right n] at h ⊢
  apply Ticket.mono (V := (D*(C+1)+1)*U) (U := D*((C+1)*U)) _ (by ring_nf; omega)
  apply g₁
  by_cases l : opcode m = 1
  · rw [ite_eq_left l] at h ⊢
    exact h.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [ite_eq_right l] at h ⊢
  exact (g₇ p U m x y h).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms gate
#print axioms mux
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.Credit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
