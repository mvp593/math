/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartCharge
import AdaptiveNativePassChain

/-! Meter the complete open command including its varying positive-length
batch of calls, in their reached order. Empty batches are also legal. -/
namespace AdaptiveTape.NativeAstraChart.Slab
open OAI.Computability.IntegerMultiplication.Code (send size tally Tally Codec)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open InterchangeFrameExec InterchangeStepLedger Layout
noncomputable section
set_option maxHeartbeats 640000
variable {cutoff parameter : ℕ}

structure Plan (D : Radices cutoff parameter) where
  ask : (i : WidePacket cutoff) → List (Demand (D.job i))
  bound : ∀ i, (ask i).length ≤ 2 * N D i

namespace Plan
variable {D : Radices cutoff parameter} (p : Plan D)

abbrev E := Setup.scale (cutoff := cutoff) (parameter := parameter)
abbrev requests (i : WidePacket cutoff) := (p.ask i).map Demand.request
abbrev wire (i : WidePacket cutoff) := Batch.wire (job_slack D i) (p.ask i)
abbrev results (i : WidePacket cutoff) := Batch.responses (job_slack D i) (p.ask i)
abbrev calls (i : WidePacket cutoff) := Batch.calls (job_slack D i) (p.ask i)

def run : FrameStage (WidePacket cutoff) (fun i => send (p.wire i)) (fun i => send (p.results i)) where
  cmd := (Stream.mapStage (Batch.one (cutoff := cutoff) (parameter := parameter))).cmd
  calls i := (Batch.execute (job_slack D i)).calls (p.ask i)
  work i := (Batch.execute (job_slack D i)).work (p.ask i)
  cells i := (Batch.execute (job_slack D i)).cells (p.ask i)
  stack i := (Batch.execute (job_slack D i)).stack (p.ask i)
  run i := (Batch.execute (job_slack D i)).run (p.ask i)

theorem trace (i : WidePacket cutoff) : p.run.calls i = p.calls i := Batch.trace _ _

theorem length (i : WidePacket cutoff) : (p.run.calls i).length = (p.ask i).length := by
  rw [trace]; exact List.length_map (Demand.child (job_slack D i))

theorem short (i : WidePacket cutoff) (q : Packet) (hq : q ∈ p.run.calls i) :
    0 < q.n ∧ q.n < i.val.n ∧ q.n * interchangeArity parameter i.val.n ≤ i.val.n := by
  rw [trace] at hq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
  have hs := a.smaller (job_slack D i)
  exact ⟨hs.1,hs.2,a.contract (job_slack D i)⟩

theorem funded (i : WidePacket cutoff) : (p.ask i).length * rate (D.job i) ≤
    4 * Entry.scale parameter i 100000 := by
  refine (Nat.mul_le_mul_right _ (p.bound i)).trans ?_
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (rate_le D i)).trans (le_of_eq (Nat.mul_assoc 2 2 _).symm)

theorem positive (i : WidePacket cutoff) : 1 ≤ Entry.scale parameter i 100000 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))

theorem price : ∃ K : ℕ, ∀ i, p.run.localCost i + size (p.wire i) + size (p.results i) +
    size (p.requests i) ≤ K * Entry.scale parameter i 100000 := by
  obtain ⟨C,hC⟩ := Batch.priced (cutoff := cutoff) (parameter := parameter)
  refine ⟨C*5,fun i => (hC _ (job_slack D i) (p.ask i)).trans ?_⟩
  rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
  have := p.funded i; have := positive (parameter := parameter) i; omega

def source : Stock cutoff parameter (List Demand.Request) where
  get := p.requests
  paid := by obtain ⟨K,h⟩ := p.price; exact ⟨K,fun i => (Nat.le_add_left _ _).trans (h i)⟩

def issued : Stock cutoff parameter (List Leaf.Wire) where
  get := p.wire
  paid := by
    obtain ⟨K,h⟩ := p.price
    exact ⟨K,fun i => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (h i)))⟩

def target : Stock cutoff parameter (List TapeBuffer) where
  get := p.results
  paid := by
    obtain ⟨K,h⟩ := p.price
    exact ⟨K,fun i => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (h i))⟩

theorem metered : Nonempty (FieldMeter p.run parameter) := by
  obtain ⟨K,hK,h⟩ := bundle D
  have hk : 0 ≤ K := zero_le_one.trans hK
  refine ⟨⟨fun i q hq => (p.short i q hq).2.2,1,2*K,by positivity,?_,K,hK,1,?_,?_⟩⟩
  · intro i; rw [trace,pow_one]
    have hl : 0 ≤ packetLogWidth i.val := zero_le_one.trans (packetLogWidth_ge_one _)
    exact (h i (p.ask i) (p.bound i)).1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (NativeLedger.one_le_frameTheta _ _)) (by positivity))
  · intro i q hq; rw [trace] at hq; rw [pow_one]; exact (h i (p.ask i) (p.bound i)).2 q hq
  · obtain ⟨C,hC⟩ := p.price
    refine ⟨C,fun i => ?_⟩
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((hC i).trans (Nat.mul_le_mul_left _ (Entry.scale_le_allowance parameter i)))))

theorem issued_acts : p.issued.Acts p.target := ⟨p.run,p.metered⟩

#print axioms trace
#print axioms short
#print axioms price
#print axioms metered
#print axioms issued_acts
end Plan
end
end AdaptiveTape.NativeAstraChart.Slab
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
