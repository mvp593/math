/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeResident

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open VisitSplice WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 550000

theorem room (p : Parent) : sites p * jobSpace p.k ≤ 4096*p.volume := by
  have hr := (physical_positive p).2.1
  have hc : walshRepairChecks p.k ≤ walshShiftCount p.k := Nat.div_le_self ..
  have h := Nat.mul_le_mul (show walshRepairChecks p.k+1 ≤ 2*walshShiftCount p.k by omega)
    (Nat.mul_le_mul_left (sites p) (show p.k+1 ≤ 384*p.k+24 by omega))
  rw [← site_volume]
  unfold jobSpace
  nlinarith only [h, Nat.zero_le (walshShiftCount p.k*(sites p*(384*p.k+24)))]

theorem time (k : ℕ) : totalTime k ≤ 810 * (walshBatchWidth k + 1)^9 * jobSpace k := by
  let w := walshBatchWidth k + 1
  have h : 0 < w := Nat.succ_pos _
  have hw : 1 ≤ w^3 := Nat.one_le_pow _ _ h
  have hs := (small_axes k).2.1
  have hm : precision k+3 ≤ 403*w^3 := by
    have hle : walshBatchWidth k^3 ≤ w^3 := Nat.pow_le_pow_left (Nat.le_succ _) _
    have := precision_cube k; omega
  have a : 0 < jobSpace k := by unfold jobSpace; positivity
  have b : ticks k+1 ≤ jobSpace k*(precision k+3)*(2*walshRepairChecks k+1) := by
    unfold ticks jobTime
    nlinarith [Nat.zero_le (jobSpace k * walshRepairChecks k)]
  have t := Nat.mul_le_mul (b.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
    (by unfold w; omega : 2*walshRepairChecks k+1 ≤ 2*w))) (show walshRepairChecks k+1 ≤ w by unfold w; omega)
  refine t.trans ?_
  change _ ≤ 810*w^9*jobSpace k
  rw [show jobSpace k*(403*w^3)*(2*w)*w = 806*w^5*jobSpace k by ring]
  gcongr <;> norm_num

theorem cost (p : Parent) : sites p * totalTime p.k ≤ 3317760 * ((walshBatchWidth p.k + 1)^9*p.volume) := by
  refine (Nat.mul_le_mul_left _ (time p.k)).trans ?_
  have h := Nat.mul_le_mul_left (810*(walshBatchWidth p.k+1)^9) (room p)
  convert h using 1 <;> ring

structure Batch where
  p : Parent
  u : p.Bank
  v : p.Bank
  width : p.s.w = componentBits p.k
  thin : precision p.k ≤ p.k
  clean : ∀ j : Check p.k, liftFactor j = 2 ^ walshScaledScale p.k j.val

namespace Batch
variable (b : Batch)
def atSite (j : Fin (sites b.p)) : Station :=
  ⟨b.p,b.u,b.v,(placeRank b.p).symm j,b.width,b.thin,b.clean⟩
def stops := List.ofFn b.atSite
def load := b.stops.map input
def result (r : Bool) := columns (inverseInput b.p (results b.u b.v) r)

theorem read (r : Bool) : b.stops.map (output r) = b.result r := by rw [stops,List.map_ofFn]; rfl

theorem get {s : Station} (h : s ∈ b.stops) : s.k = b.p.k := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; rfl

theorem size_load (h : ∀ s ∈ b.stops, size s.stub.input ≤ s.k) : size b.load ≤ 4100*b.p.volume := by
  have one (j : Fin (sites b.p)) : size (input (b.atSite j)) ≤ jobSpace b.p.k := by
    have hm : b.atSite j ∈ b.stops := List.mem_ofFn.mpr ⟨j,rfl⟩
    have hi := h _ hm
    have hv := storage (b.atSite j) false
    change size (b.atSite j).stub.input + size (b.atSite j).shared + 1 ≤ jobSpace (b.atSite j).k
    omega
  rw [load,stops,List.map_ofFn,size_ofFn_bank]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at he
  have hv := (vol_dims b.p).2.2.1
  have hp := (vol_dims b.p).2.1
  have ht := room b.p
  simp only [Function.comp_apply]; omega

#print axioms size_load
#print axioms cost
end Batch
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Station
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
