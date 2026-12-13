/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceNode

/-! Run the grouped command directly on an executed sequence of banks. This
uses the same agenda, geometry, output and width budgets as the in-place
wrapper, but does not need to encode scratch banks as in-place instructions. -/
namespace AdaptiveTape.MultiplierWorkDraft.BankTask
open Filter OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedCandidate DigitPacking FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalshNode
open private attachWalshGeometry_easy from AdaptiveWalshEmittedSweep
noncomputable section
set_option maxHeartbeats 630000

def steps (k s : ℕ) := schedule (walshArity k) (walshBatchWidth k) (walshBatchWidth_pos k)
  k s (componentBits k)

def output {k : ℕ} (s : ℕ) (state : ℕ → ℕ → Record k) :=
  Odd.finish s (fun j => state (steps k s).length j.val)

variable {I : Type}

def Runs (k s : I → ℕ) (state : (i : I) → ℕ → ℕ → Record (k i)) (clock : I → ℕ → ℕ)
    (room : I → ℕ) :=
  let m i := extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i)
  let L i := steps (k i) (s i)
  BoundedTask (fun z : (i : I) × Fin (L i).length => clock z.1 ((L z.1).get z.2).level)
    (fun z => room z.1)
    (fun z => send (Header.wire (walshArity (k z.1)) ((L z.1).get z.2),words (m z.1) (state z.1 z.2)))
    (fun z => send (Header.wire (walshArity (k z.1)) ((L z.1).get z.2),words (m z.1) (state z.1 (z.2.val+1))))

theorem wrapper : ∃ gd gc d C J pd pc : ℕ, ∀ (k s : I → ℕ) (x : (i : I) → ℕ → Record (k i))
    (state : (i : I) → ℕ → ℕ → Record (k i)) (clock : I → ℕ → ℕ) (room : I → ℕ),
    (∀ i, state i 0 = zeroAfter (2 ^ k i) (x i)) → (∀ i, s i ≤ k i) →
    (∀ i, PaddingHeader.extra (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) ≤ 2 ^ k i) →
    (∀ i, extent (walshArity (k i)) (walshBatchWidth (k i)) (k i) (s i) *
      (4 * (componentBits (k i) + 1) + 4) + 1 ≤ room i) → Runs k s state clock room →
    BoundedTask (fun i => walshWrapperTick gd gc d C J pd pc (k i) (s i) (clock i) (room i))
      (fun i => walshWrapperRoom gd gc d C J pd pc (k i) (s i) (room i))
      (fun i => send ((tally (k i),tally (s i)),words (2^k i) (x i)))
      (fun i => send (Odd.words (output (s i) (state i)))) := by
  obtain ⟨gd,gc,setup⟩ := walshGeometrySetup_bounded
  obtain ⟨_,d,C,J,pd,pc,run⟩ := uniformGroupedAgenda_general
  refine ⟨gd,gc,d,C,J,pd,pc,?_⟩
  rintro k s x state clock room start sel occ vol ⟨cmd,hcmd⟩
  let A i := walshArity (k i)
  let W i := walshBatchWidth (k i)
  let film i := words (2 ^ k i) (x i)
  let args i := (((tally (A i),tally (W i)),(tally (k i),tally (s i))),film i)
  have group := run A W k s (fun i => walshArity_ge_two (k i)) (fun i => walshBatchWidth_pos (k i))
    cmd x state start sel occ clock room vol hcmd
  have prep := (setup.on (fun i => (k i,s i))).left (fun i => send (film i))
  have attach := BoundedTask.of_time (attachWalshGeometry_easy.on args)
  refine ((prep.compose attach).compose group.task).conform ?_ ?_ (fun _ => rfl) (fun _ => rfl)
  · intro i
    simp only [args,film,size_prod,size_tally,tally_length,words_size,walshWrapperTick]
    rfl
  · intro i
    rw [show (send (film i)).count = size (film i) from rfl,
      show (send (args i)).count = size (args i) from rfl]
    simp only [args,film,size_prod,size_tally,tally_length,words_size,walshWrapperRoom]
    rfl

#print axioms wrapper
end
end AdaptiveTape.MultiplierWorkDraft.BankTask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
