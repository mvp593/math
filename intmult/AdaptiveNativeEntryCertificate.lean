/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntry
import AdaptiveNativeLargePower
import AdaptiveNativeLargeLocal
import AdaptiveNativeGateBudget

/-! Only the interleaved program has recursive main calls. Its ordinary
work, total charge, individual charge and width drop below are about the
same `FrameStage`, not a synthetic list of packet sizes. -/
namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.NearSquareRoot
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter) (r : D.entry.Repair)

structure Charge (D : Radices cutoff parameter) (r : D.entry.Repair) where
  contract : ∀ i q, q ∈ r.calls i → q.n * interchangeArity parameter i.val.n ≤ i.val.n
  degree : ℕ
  total : ℝ
  nonneg : 0 ≤ total
  sum : ∀ i, ((r.calls i).map (fun q => (packetVolume q : ℝ))).sum ≤
    total * (2 + packetLogWidth i.val)^degree * NativeLedger.frameTheta parameter i.val.n *
      (packetVolume i.val : ℝ)
  single : ℝ
  one : 1 ≤ single
  exp : ℕ
  each : ∀ i q, q ∈ r.calls i → (packetVolume q : ℝ) ≤
    single * (2 + packetLogWidth i.val)^exp * (packetVolume i.val : ℝ)
  ordinary : ∃ K : ℕ, ∀ i, r.localCost i ≤ K * Entry.allowance parameter i

private theorem enlarge {A B d : ℕ} (h : A ≤ B) (hd : d ≤ 100000)
    (i : WidePacket cutoff) : A * Entry.scale parameter i d ≤
      B * (packetVolume i.1+1) * (2+interchangeArity parameter i.1.n)^100000 := by
  unfold Entry.scale
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.pow_le_pow_right (by omega) hd)

private theorem enlargeLinear {A B : ℕ} (h : A ≤ B) (i : WidePacket cutoff) :
    A * (packetVolume i.1+1) ≤
      B * (packetVolume i.1+1) * (2+interchangeArity parameter i.1.n)^100000 :=
  (Nat.mul_le_mul_right _ h).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem certificate (cut : adaptiveCutoffAt parameter ≤ cutoff + 1) (ch : D.Charge r) :
    Nonempty (NativeFrame.MainSlotCertificate (D.entry.frame r)) := by
  obtain ⟨A,a⟩ := AdaptiveNativeSplitCost.bankSplit_localCost_le D.geometry
  obtain ⟨B,b⟩ := D.split_price
  obtain ⟨C,c⟩ := ch.ordinary
  obtain ⟨F,f⟩ := D.entry.pivot_price r
  obtain ⟨L,l⟩ := D.entry.dest_price r
  let k := A+B+C+F+L
  let U := fun i : WidePacket cutoff => Entry.multiplier parameter i.1.n
  have hu (i : WidePacket cutoff) : 1 ≤ U i := Entry.multiplier_pos _ _
  have liftU (i : WidePacket cutoff) (x : ℕ) := Nat.le_mul_of_pos_right x (hu i)
  obtain ⟨cost,hcost,localBound⟩ := NativeLarge.mainSlot_local_cost_of_stage_bounds_largeU
    (D.entry.frame r) (100 * (parameter : ℝ)) U hu
    (fun i => NativeLarge.large_pow_le_exp (d := parameter)
      (NativeLedger.frameArity_ge_two parameter i.1.n)) 100000 k
    (fun i => ((a i).trans (enlargeLinear (parameter := parameter) (B := k) (by unfold k; omega) i)).trans (liftU i _))
    (fun i => ((b i).trans (enlarge (B := k) (by unfold k; omega) (by decide) i)).trans (liftU i _))
    (fun i => by
      apply (c i).trans
      unfold Entry.allowance Entry.scale
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold k; omega))))
    (fun i => ((f i).trans (enlargeLinear (parameter := parameter) (B := k) (by unfold k; omega) i)).trans (liftU i _))
    (fun i => ((l i).trans (enlargeLinear (parameter := parameter) (B := k) (by unfold k; omega) i)).trans (liftU i _))
  refine ⟨{
             parameter_pos := (show 1 ≤ 40000 by decide).trans D.large
             cutoff_ge := cut
             source_contract := fun _ _ h => False.elim (List.not_mem_nil h)
             predictor_contract := ch.contract
             wordDeg := ch.degree
             mainMul := ch.total
             mainMul_nonneg := ch.nonneg
             sum_volume := ?_
             childVolConst := ch.single
             childVolConst_ge_one := ch.one
             childVolDeg := ch.exp
             child_volume := ?_
             costConst := cost
             costConst_nonneg := hcost
             logDeg := 0
             arityDeg := max 2301 100000
             edgeDeg := le_max_left _ _
             setupCoeff := 100 * (parameter : ℝ)
             setupCoeff_nonneg := by positivity
             setup_budget := NativeLarge.parameter_gate_budget parameter D.large
             fragmentConst := (2:ℝ)^100000
             fragmentConst_nonneg := by positivity
             fragment_le := ?_
             local_cost := localBound }⟩
  · intro i; rw [D.entry.actualCalls r i]; exact ch.sum i
  · intro i q h; rw [D.entry.actualCalls r i] at h; exact ch.each i q h
  · intro i
    change (D.geometry.fragment i : ℝ) ≤ (2:ℝ)^100000 *
      (interchangeArity parameter i.1.n : ℝ)^100000 * Real.exp ((100 * (parameter : ℝ)) *
        Real.log (interchangeArity parameter i.1.n : ℝ)^2)
    rw [← mul_pow]
    have ha : 2 ≤ interchangeArity parameter i.1.n := NativeLedger.frameArity_ge_two _ _
    have h := (D.frag_le i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (show 2 + interchangeArity parameter i.1.n ≤ 2*interchangeArity parameter i.1.n by omega) 100000))
    apply le_trans _ (mul_le_mul_of_nonneg_left (NativeLarge.large_pow_le_exp (d := parameter) ha) (by positivity))
    unfold Entry.multiplier at h
    exact_mod_cast h

#print axioms certificate
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
