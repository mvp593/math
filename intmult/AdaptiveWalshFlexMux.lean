/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGate

namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice Credit
noncomputable section
set_option maxHeartbeats 350000

/-- Decode the finite opcode on the actual marked packet, with one shared
constant for the time and storage multipliers, independent of the parent. -/
theorem mux (f : ℕ → Cmd) (n : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ,
    ∀ p : Parent, ∀ T U : ℕ, U ≤ T → ∀ m : Mark, opcode m ≤ n → ∀ x y : Tree,
      Ticket p (f (opcode m)) T U m x y → Ticket p cmd (K*T) (K*U) m x y := by
  induction n with
  | zero =>
    refine ⟨f 0,1,?_⟩
    intro p T U _ m e x y h
    rw [Nat.eq_zero_of_le_zero e] at h
    simpa only [one_mul] using h
  | succ n ih =>
    obtain ⟨c,B,r⟩ := ih
    obtain ⟨u,A,g⟩ := gate (n+1) c (f (n+1))
    refine ⟨u,A*(B+1),?_⟩
    intro p T U h m e x y z
    rw [Nat.mul_assoc,Nat.mul_assoc A]
    apply g _ _ _ (Nat.mul_le_mul_left _ h)
    split
    · next eq =>
      rw [eq] at z
      exact z.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact (r p T U h m (by omega) x y z).mono
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem bound (p : Parent) (b : Block p.k) : opcode (mark p b) ≤ 8 := by
  rcases b with ⟨n,t⟩
  cases t <;> simp [opcode,mark,pin]

#print axioms mux
#print axioms bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
