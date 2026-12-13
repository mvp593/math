/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTurns
import AdaptiveWalshFlexMux

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Filter
open private grant from AdaptiveWalshAstraPredictInstall
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 1024

def checksAt (f : ℕ → Cmd) (T U : Parent → ℕ) (L : ℕ) (p : Parent) : Check := fun m =>
  SplitCost.Ticket p (f (Credit.opcode m)) (L*T p) (L*U p) m

private theorem upgrade {p : Parent} {m : Mark} {x y : Tree} {op : Cmd} {T U L K : ℕ}
    (z : Credit.Ticket p op (K*p.volume) m x y) (le : K ≤ L) (a : p.volume ≤ T) (b : p.volume ≤ U) :
    SplitCost.Ticket p op (L*T) (L*U) m x y :=
  SplitCost.Ticket.mono (T := K*p.volume) (U := K*p.volume) z (Nat.mul_le_mul le a) (Nat.mul_le_mul le b)

def overlay (rect : ℕ → Cmd) (init half add finish : Cmd) : ℕ → Cmd
  | 0 => init
  | 1 => half
  | 7 => add
  | 8 => finish
  | n => rect n

theorem scalarTable (rect : ℕ → Cmd) (T U : Parent → ℕ) (L : ℕ)
    (ht : ∀ p, p.volume ≤ T p) (hu : ∀ p, p.volume ≤ U p) :
    ∃ (f : ℕ → Cmd) (B : ℕ), L ≤ B ∧ (∀ n, 2 ≤ n → n ≤ 6 → f n = rect n) ∧
      ∀ᶠ k : ℕ in atTop, Scalars (checksAt f T U B) k := by
  obtain ⟨i,I,seed⟩ := grant .seed
  obtain ⟨h,H,beg⟩ := grant .beginPass
  obtain ⟨a,J,inj⟩ := grant .inject
  obtain ⟨z,Z,last⟩ := Phase.grant
  let B := L+I+H+J+Z
  refine ⟨overlay rect i h a z,B,by unfold B; omega,?_,?_⟩
  · intro n lo hi; interval_cases n <;> rfl
  filter_upwards [seed,beg,inj,last] with k run₀ run₁ run₇ run₈
  constructor
  · intro mode v g
    cases mode
    · exact upgrade (run₀ v g) (show I ≤ B by unfold B; omega) (ht _) (hu _)
    · exact upgrade (run₁ v g) (show H ≤ B by unfold B; omega) (ht _) (hu _)
    · exact upgrade (run₇ v g) (show J ≤ B by unfold B; omega) (ht _) (hu _)
  · intro v g
    exact upgrade (run₈ v g) (show Z ≤ B by unfold B; omega) (ht _) (hu _)

#print axioms scalarTable
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
