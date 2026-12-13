/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPipe

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AdaptiveWalshVisitSpace AstraPredict Route
noncomputable section
set_option maxHeartbeats 390000

def Covers (d : Budget) (T U : Parent → ℕ) := ∃ C : ℕ, ∀ᶠ k : ℕ in atTop,
  ∀ p : Parent, Good p k → T p + 1 ≤ C * d.scan p ∧ U p + 1 ≤ C * d.store p

theorem closed {d : Budget} {T U : Parent → ℕ} (rate : d.Covers T U)
    {I X Y : Type} [Codec X] [Codec Y] {P : I → Parent} {x : I → X} {y : I → Y}
    (N : ℕ) (run : ∀ {J : Type} (j : J → I) (_ : ∀ i, Good (P (j i)) (P (j i)).k)
      (_ : ∀ i, N ≤ (P (j i)).k), BoundedTask (fun i => T (P (j i))) (fun i => U (P (j i)))
        (fun i => send (x (j i))) (fun i => send (y (j i)))) : d.Pipe P x y (fun _ => []) := by
  let J := {i : I // Good (P i) (P i).k ∧ N ≤ (P i).k}
  obtain ⟨cmd,B,h⟩ := run (fun i : J => i.val) (fun i => i.property.1) (fun i => i.property.2)
  obtain ⟨C,hc⟩ := rate
  refine ⟨cmd,B*C,?_⟩
  filter_upwards [hc,eventually_ge_atTop N] with k cost big i hi body env time S _ r base hr
  let j : J := ⟨i,by rw [hi.eq]; exact ⟨hi,big⟩⟩
  obtain ⟨ht,hs⟩ := cost (P i) hi
  have room := Nat.mul_le_mul_left B hs
  rw [← Nat.mul_assoc] at room
  have space := room.trans (Nat.le_add_left _ S)
  refine (h j _ _ base hr).mono ?_ (Nat.add_le_add_left space base) space
  apply (Nat.mul_le_mul_left B ht).trans
  rw [← Nat.mul_assoc]
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

#print axioms closed
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
