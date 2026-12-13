/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativeGatherVolumeClosure
noncomputable section
set_option maxHeartbeats 1200000

theorem FieldMeter.seq {cutoff parameter : ℕ}
    {x y z : WidePacket cutoff → Tree}
    {r : FrameStage (WidePacket cutoff) x y} {s : FrameStage (WidePacket cutoff) y z}
    (hr : FieldMeter r parameter) (hs : FieldMeter s parameter) :
    Nonempty (FieldMeter (r.seq s) parameter) := by
  obtain ⟨K₁, hK₁⟩ := hr.ordinary
  obtain ⟨K₂, hK₂⟩ := hs.ordinary
  refine ⟨⟨?_, max hr.degree hs.degree, hr.total + hs.total,
    add_nonneg hr.nonneg hs.nonneg, ?_, max hr.single hs.single,
    hr.one.trans (le_max_left _ _), max hr.exp hs.exp, ?_, ?_⟩⟩
  · -- contract: calls of the sequential composition are the append of the calls.
    intro i q hq
    have hq' : q ∈ r.calls i ++ s.calls i := hq
    rcases List.mem_append.mp hq' with h | h
    · exact hr.contract i q h
    · exact hs.contract i q h
  · -- sum: add the two volume bounds at the maximum degree.
    intro i
    have hθ : (0 : ℝ) ≤ NativeLedger.frameTheta parameter i.val.n :=
      NativeLedger.frameTheta_nonneg parameter i.val.n
    have hL : (1 : ℝ) ≤ 2 + packetLogWidth i.val := by
      linarith [packetLogWidth_ge_one i.val]
    have hvol : (0 : ℝ) ≤ (packetVolume i.val : ℝ) := by positivity
    have hp₁ : (2 + packetLogWidth i.val) ^ hr.degree ≤
        (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) :=
      pow_le_pow_right₀ hL (le_max_left _ _)
    have hp₂ : (2 + packetLogWidth i.val) ^ hs.degree ≤
        (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) :=
      pow_le_pow_right₀ hL (le_max_right _ _)
    have ht₁ : hr.total * (2 + packetLogWidth i.val) ^ hr.degree *
          NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) ≤
        hr.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
          NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) := by
      have hpos : (0 : ℝ) ≤ hr.total * NativeLedger.frameTheta parameter i.val.n *
          (packetVolume i.val : ℝ) :=
        mul_nonneg (mul_nonneg hr.nonneg hθ) hvol
      have h := mul_le_mul_of_nonneg_left hp₁ hpos
      have e₁ : hr.total * (2 + packetLogWidth i.val) ^ hr.degree *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) =
          (hr.total * NativeLedger.frameTheta parameter i.val.n *
            (packetVolume i.val : ℝ)) * (2 + packetLogWidth i.val) ^ hr.degree := by ring
      have e₂ : hr.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) =
          (hr.total * NativeLedger.frameTheta parameter i.val.n *
            (packetVolume i.val : ℝ)) *
            (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) := by ring
      rw [e₁, e₂]; exact h
    have ht₂ : hs.total * (2 + packetLogWidth i.val) ^ hs.degree *
          NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) ≤
        hs.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
          NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) := by
      have hpos : (0 : ℝ) ≤ hs.total * NativeLedger.frameTheta parameter i.val.n *
          (packetVolume i.val : ℝ) :=
        mul_nonneg (mul_nonneg hs.nonneg hθ) hvol
      have h := mul_le_mul_of_nonneg_left hp₂ hpos
      have e₁ : hs.total * (2 + packetLogWidth i.val) ^ hs.degree *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) =
          (hs.total * NativeLedger.frameTheta parameter i.val.n *
            (packetVolume i.val : ℝ)) * (2 + packetLogWidth i.val) ^ hs.degree := by ring
      have e₂ : hs.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) =
          (hs.total * NativeLedger.frameTheta parameter i.val.n *
            (packetVolume i.val : ℝ)) *
            (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) := by ring
      rw [e₁, e₂]; exact h
    have heq : (r.seq s).calls i = r.calls i ++ s.calls i := rfl
    rw [heq, List.map_append, List.sum_append]
    calc ((r.calls i).map (fun q => (packetVolume q : ℝ))).sum +
            ((s.calls i).map (fun q => (packetVolume q : ℝ))).sum
        ≤ hr.total * (2 + packetLogWidth i.val) ^ hr.degree *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) +
          hs.total * (2 + packetLogWidth i.val) ^ hs.degree *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) :=
      add_le_add (hr.sum i) (hs.sum i)
    _ ≤ hr.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) +
          hs.total * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) :=
      add_le_add ht₁ ht₂
    _ = (hr.total + hs.total) * (2 + packetLogWidth i.val) ^ (max hr.degree hs.degree) *
            NativeLedger.frameTheta parameter i.val.n * (packetVolume i.val : ℝ) := by ring
  · -- each: bound by the maximum single coefficient and maximum exponent.
    intro i q hq
    have hL : (1 : ℝ) ≤ 2 + packetLogWidth i.val := by
      linarith [packetLogWidth_ge_one i.val]
    have hL0 : (0 : ℝ) ≤ 2 + packetLogWidth i.val := zero_le_one.trans hL
    have hvol : (0 : ℝ) ≤ (packetVolume i.val : ℝ) := by positivity
    have hq' : q ∈ r.calls i ++ s.calls i := hq
    rcases List.mem_append.mp hq' with h | h
    · refine (hr.each i q h).trans ?_
      have hp : (2 + packetLogWidth i.val) ^ hr.exp ≤
          (2 + packetLogWidth i.val) ^ (max hr.exp hs.exp) :=
        pow_le_pow_right₀ hL (le_max_left _ _)
      have hmax0 : (0 : ℝ) ≤ max hr.single hs.single :=
        zero_le_one.trans (hr.one.trans (le_max_left _ _))
      have step₁ : hr.single * (2 + packetLogWidth i.val) ^ hr.exp *
            (packetVolume i.val : ℝ) ≤
          max hr.single hs.single * (2 + packetLogWidth i.val) ^ hr.exp *
            (packetVolume i.val : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0 _)) hvol
      have step₂ : max hr.single hs.single * (2 + packetLogWidth i.val) ^ hr.exp *
            (packetVolume i.val : ℝ) ≤
          max hr.single hs.single * (2 + packetLogWidth i.val) ^ (max hr.exp hs.exp) *
            (packetVolume i.val : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hmax0) hvol
      exact step₁.trans step₂
    · refine (hs.each i q h).trans ?_
      have hp : (2 + packetLogWidth i.val) ^ hs.exp ≤
          (2 + packetLogWidth i.val) ^ (max hr.exp hs.exp) :=
        pow_le_pow_right₀ hL (le_max_right _ _)
      have hmax0 : (0 : ℝ) ≤ max hr.single hs.single :=
        zero_le_one.trans (hr.one.trans (le_max_left _ _))
      have step₁ : hs.single * (2 + packetLogWidth i.val) ^ hs.exp *
            (packetVolume i.val : ℝ) ≤
          max hr.single hs.single * (2 + packetLogWidth i.val) ^ hs.exp *
            (packetVolume i.val : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hL0 _)) hvol
      have step₂ : max hr.single hs.single * (2 + packetLogWidth i.val) ^ hs.exp *
            (packetVolume i.val : ℝ) ≤
          max hr.single hs.single * (2 + packetLogWidth i.val) ^ (max hr.exp hs.exp) *
            (packetVolume i.val : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hmax0) hvol
      exact step₁.trans step₂
  · -- ordinary: add the two local-cost bounds, paying the `+2` from `seq`.
    refine ⟨K₁ + K₂ + 2, fun i => (FrameStage.seq_localCost r s i).trans ?_⟩
    have hp := Entry.allowance_pos parameter i
    have h₁ := hK₁ i
    have h₂ := hK₂ i
    have hexp : (K₁ + K₂ + 2) * Entry.allowance parameter i =
        K₁ * Entry.allowance parameter i + K₂ * Entry.allowance parameter i +
          2 * Entry.allowance parameter i := by
      rw [Nat.add_mul, Nat.add_mul, Nat.two_mul]
    rw [hexp]; omega

#print axioms FieldMeter.seq

end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
