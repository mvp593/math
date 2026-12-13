/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPaths

/-! A genuine uniform (a+1)-pass local and a-pass recursive margin for
all rows of all batches: the reserve length is *not* assumed constant. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Walk
open OAI.Computability.IntegerMultiplication.Code (send size tally Tally Codec)
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptiveTape
open NativeLiveFrame NativeMergeDims NativeLiveFrame.Radices
open InterchangeFrameExec InterchangeStepLedger Layout
noncomputable section
set_option maxHeartbeats 600000
variable {cutoff parameter : ℕ}

structure Plates (D : Radices cutoff parameter) where
  rows : (i : WidePacket cutoff) → List (Job (D.job i))
  bound : ∀ i, (rows i).length ≤ 2 * N D i

namespace Plates
variable {D : Radices cutoff parameter} (p : Plates D)

abbrev input (i : WidePacket cutoff) := (p.rows i).map emit
abbrev output (i : WidePacket cutoff) := (p.rows i).map (run (job_slack D i))
abbrev visits (i : WidePacket cutoff) := (p.rows i).flatMap (demands (job_slack D i))
abbrev calls (i : WidePacket cutoff) := Batch.calls (job_slack D i) (p.visits i)

def exec : FrameStage (WidePacket cutoff) (fun i => send (p.input i)) (fun i => send (p.output i)) where
  cmd := (pathMap (cutoff := cutoff) (parameter := parameter)).cmd
  calls i := (stage (job_slack D i)).calls (p.rows i)
  work i := (stage (job_slack D i)).work (p.rows i)
  cells i := (stage (job_slack D i)).cells (p.rows i)
  stack i := (stage (job_slack D i)).stack (p.rows i)
  run i := (stage (job_slack D i)).run (p.rows i)

theorem trace (i : WidePacket cutoff) : p.exec.calls i = p.calls i := actual _ _

theorem short (i : WidePacket cutoff) (q : Packet) (hq : q ∈ p.exec.calls i) :
    0 < q.n ∧ q.n < i.val.n ∧ q.n * interchangeArity parameter i.val.n ≤ i.val.n := by
  rw [trace] at hq; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq
  have hs := d.smaller (job_slack D i)
  exact ⟨hs.1,hs.2,d.contract (job_slack D i)⟩

theorem count (i : WidePacket cutoff) : (p.calls i).length ≤ 2*N D i*a (D.job i) := by
  rw [calls,Batch.calls,List.length_map]
  exact (number _ _).trans (Nat.mul_le_mul_right _ (p.bound i))

private theorem freq (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (a (D.job i)+1)*(m (D.job i)+2) ≤ 9*(2+m (D.job i))^100000 := by
  let t := 2+m (D.job i)
  have h : a (D.job i) ≤ 8*t^2301 := stageReserve_poly_arity parameter i.val.n
  have hu : 1 ≤ t^2301 := Nat.pow_pos (by unfold t;omega)
  have hl : a (D.job i)+1 ≤ 9*t^2301 := by omega
  rw [Nat.add_comm (m _)]
  exact (Nat.mul_le_mul_right _ hl).trans ((Nat.mul_assoc 9 _ _).le.trans
    (Nat.mul_le_mul_left _ ((pow_succ t 2301).symm.le.trans
      (Nat.pow_le_pow_right (by unfold t; omega) (by decide)))))

private theorem fund (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    2*N D i * ((a (D.job i)+1)*rate (D.job i)) ≤ 36 * Entry.scale parameter i 100000 := by
  have h := Nat.mul_le_mul (weight D i) (freq D i)
  have e : ∀ x y z w : ℕ, 2*x * (z*(y*w)) = 2*((x*y)*(z*w)) := by intros; ac_rfl
  have f : ∀ x y : ℕ, 2*(2*x*(9*y)) ≤ 36*((x+1)*y) := by
    intro x y; rw [show 2*(2*x*(9*y)) = 36*(x*y) by ring]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold rate; rw [e]
  exact (Nat.mul_le_mul_left _ h).trans (f _ _)

theorem price : ∃ K : ℕ, ∀ i, p.exec.localCost i + size (p.input i) + size (p.output i) ≤
    K * Entry.scale parameter i 100000 := by
  obtain ⟨K,h⟩ := price_all (cutoff := cutoff) (parameter := parameter)
  refine ⟨K*37, fun i => (h _ (job_slack D i) (p.rows i)).trans ?_⟩
  rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
  have h₁ := (Nat.mul_le_mul_right _ (p.bound i)).trans (fund D i)
  have h₂ := Plan.positive (parameter := parameter) i
  omega

def source : Stock cutoff parameter (List wire) where
  get := p.input
  paid := by
    obtain ⟨K,h⟩ := p.price
    exact ⟨K,fun i => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (h i))⟩

def target : Stock cutoff parameter (List TapeBuffer) where
  get := p.output
  paid := by
    obtain ⟨K,h⟩ := p.price
    exact ⟨K,fun i => (Nat.le_add_left _ _).trans (h i)⟩

#print axioms count
#print axioms short
#print axioms price
end Plates
end
end AdaptiveTape.NativeAstraChart.Slab.Walk
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
