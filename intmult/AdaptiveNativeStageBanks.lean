/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose
import AdaptiveNativeTileSizes

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeLabelWire AdaptiveTape.NativeTileSizes AdaptiveTape.InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

/-- Size of an extra singleton-record buffer, priced by `RecordBound`
at `k = 1`: each record has size at most `3 * (1 + w + 2)^2`, and
`(1 + w + 2)^d` for `2 ≤ d` dominates both `1` and `(1 + w + 2)^2`,
so the whole buffer costs at most `4 * cost d`. -/
theorem buffer_size_le_cost {a : Repair.Data} {d : ℕ} (hd : 2 ≤ d)
    {z : Buffer} (hzlen : z.length = a.px.length)
    (hone : ∀ r ∈ z, r.length = 1)
    (hw : ∀ r ∈ z, ∀ y ∈ r, y.length ≤ a.w) :
    size z ≤ 4 * a.cost d := by
  have hrec : ∀ r ∈ z, RecordBound 1 a.w r := by
    intro r hr
    exact ⟨(hone r hr).le, hw r hr⟩
  have h1 := size_list_le_length_add z
    (fun r hr => record_size_le (hrec r hr))
  rw [hzlen] at h1
  have hpow : (1 + a.w + 2) ^ 2 ≤ (1 + a.w + 2) ^ d :=
    Nat.pow_le_pow_right (by omega) hd
  have hP1 : 1 ≤ (1 + a.w + 2) ^ d :=
    Nat.one_le_pow d _ (by omega)
  have hA : a.px.length + 1 ≤ a.cost d := by
    show a.px.length + 1 ≤ (a.px.length + 1) * (1 + a.w + 2) ^ d
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hB : a.px.length * (3 * (1 + a.w + 2) ^ 2) ≤ 3 * a.cost d := by
    calc a.px.length * (3 * (1 + a.w + 2) ^ 2)
        ≤ (a.px.length + 1) * (3 * (1 + a.w + 2) ^ d) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3 hpow)
      _ = 3 * a.cost d := by
          show (a.px.length + 1) * (3 * (1 + a.w + 2) ^ d)
            = 3 * ((a.px.length + 1) * (1 + a.w + 2) ^ d)
          rw [Nat.mul_comm (a.px.length + 1) (3 * (1 + a.w + 2) ^ d), Nat.mul_assoc, Nat.mul_comm ((1 + a.w + 2) ^ d) (a.px.length + 1)]
  omega

/-- The encoded wire of every repairable bank is paid by a uniform
multiple of `Entry.scale parameter i 100000`: `Data.sizes` bounds the
wire by `500 * cost exponent`, `passes.choose_spec` supplies
`2 ≤ exponent`, and the `paid` field of `Repairable` pays the cost. -/
theorem wire_bound {B : WidePacket cutoff → Repair.Data}
    (h : D.Repairable Repair.Data.exponent B) :
    ∃ K : ℕ, ∀ i, size (B i).wire ≤ K * Entry.scale parameter i 100000 := by
  obtain ⟨K, hK⟩ := h.paid
  have hd : 2 ≤ Repair.Data.exponent := Repair.Data.passes.choose_spec.1
  refine ⟨500 * K, fun i => ?_⟩
  calc size (B i).wire ≤ 500 * (B i).cost Repair.Data.exponent :=
        ((B i).sizes hd).1
    _ ≤ 500 * (K * Entry.scale parameter i 100000) :=
        Nat.mul_le_mul_left 500 (hK i)
    _ = (500 * K) * Entry.scale parameter i 100000 := by rw [mul_assoc]

/-- The same payment for an extra buffer per packet whose length is
`px.length`, whose records are singletons, and whose words have length
at most `(B i).w`, via `RecordBound 1 (B i).w`. -/
theorem buffer_bound {B : WidePacket cutoff → Repair.Data}
    (h : D.Repairable Repair.Data.exponent B)
    (z : WidePacket cutoff → Buffer)
    (hzlen : ∀ i, (z i).length = (B i).px.length)
    (hone : ∀ i, ∀ r ∈ z i, r.length = 1)
    (hw : ∀ i, ∀ r ∈ z i, ∀ y ∈ r, y.length ≤ (B i).w) :
    ∃ K : ℕ, ∀ i, size (z i) ≤ K * Entry.scale parameter i 100000 := by
  obtain ⟨K, hK⟩ := h.paid
  have hd : 2 ≤ Repair.Data.exponent := Repair.Data.passes.choose_spec.1
  refine ⟨4 * K, fun i => ?_⟩
  calc size (z i) ≤ 4 * (B i).cost Repair.Data.exponent :=
        buffer_size_le_cost hd (hzlen i) (hone i) (hw i)
    _ ≤ 4 * (K * Entry.scale parameter i 100000) :=
        Nat.mul_le_mul_left 4 (hK i)
    _ = (4 * K) * Entry.scale parameter i 100000 := by rw [mul_assoc]

#print axioms buffer_size_le_cost
#print axioms wire_bound
#print axioms buffer_bound
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
