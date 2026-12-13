/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankTask

namespace AdaptiveTape.MultiplierWorkDraft.BankTask
open Filter OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedCandidate DigitPacking FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalshNode
noncomputable section
set_option maxHeartbeats 450000

theorem width (p : InterchangeProgram) {I : Type} (n : I → ℕ)
    (s : (i : I) → Fin (addressBits (n i) + 1))
    (x : (i : I) → ℕ → Record (addressBits (n i)))
    (state : (i : I) → ℕ → ℕ → Record (addressBits (n i)))
    (start : ∀ i, state i 0 = zeroAfter (2 ^ addressBits (n i)) (x i))
    (occ : ∀ i, PaddingHeader.extra (walshArity (addressBits (n i)))
      (walshBatchWidth (addressBits (n i))) (addressBits (n i)) (s i).val ≤ 2 ^ addressBits (n i))
    (clock : (v : ℕ) → Fin (addressBits v + 1) → ℕ → ℕ)
    (room : (v : ℕ) → Fin (addressBits v + 1) → ℕ)
    (vol : ∀ i, let k := addressBits (n i)
      extent (walshArity k) (walshBatchWidth k) k (s i).val * (4 * (componentBits k + 1) + 4) + 1 ≤
        room (n i) (s i))
    (run : Runs (addressBits ∘ n) (fun i => (s i).val) state
      (fun i => clock (n i) (s i)) (fun i => room (n i) (s i)))
    (ht : ∀ᶠ v : ℕ in atTop, ∀ t j, clock v t j ≤ walshGroupedTick p 1 1 1 1 1 v)
    {D : ℕ} (hs : ∀ᶠ v : ℕ in atTop, ∀ t, room v t ≤ D * walshGroupedRoom p 1 1 1 1 1 v) :
    ∃ tick arena : ℕ → ℕ, BoundedTask (tick ∘ n) (arena ∘ n)
      (fun i => send ((tally (addressBits (n i)),tally (s i).val),words (2^addressBits (n i)) (x i)))
      (fun i => send (Odd.words (output (s i).val (state i)))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, (tick v : ℝ) ≤ sharpTime C v) ∧
      ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ v : ℕ in atTop, (arena v : ℝ) ≤
        S * (v : ℝ) * (sampleLogWidth v : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨gd,gc,d,C,J,pd,pc,build⟩ := wrapper (I := I)
  let T v (t : Fin (addressBits v + 1)) :=
    walshWrapperTick gd gc d C J pd pc (addressBits v) t (clock v t) (room v t)
  let R v (t : Fin (addressBits v + 1)) :=
    walshWrapperRoom gd gc d C J pd pc (addressBits v) t (room v t)
  have rates := emittedWalshGroupedRunTask_width_rates p gd gc d C J pd pc 1 1 1 1 1 1 D clock room
    (by simpa only [one_mul] using ht) hs
  refine ⟨widthBudget addressBits T,widthBudget addressBits R,?_,rates⟩
  exact (build (addressBits ∘ n) (fun i => (s i).val) x state _ _ start
    (fun i => Nat.le_of_lt_succ (s i).isLt) occ vol run).mono
    (fun i => le_widthBudget addressBits T (n i) (s i)) (fun i => le_widthBudget addressBits R (n i) (s i))

#print axioms width
end
end AdaptiveTape.MultiplierWorkDraft.BankTask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
