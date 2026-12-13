/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePaddedRead
import AdaptiveNativeGatherVolumeClosure

/-! # Merge-trim rate for the actual stride labels

For `j : StrideStage cutoff parameter`, `p = j.1.packet.1`,
`P = prefixCount p`, `w = liveWidthStock p j.1.fragment`, the input
volume of the exact leaf `mergeTrimFlatFragmentLabels_bounded`
(`AdaptiveTape.mergeTrimFlatFragmentLabels_bounded`, ChartBatch) at the
actual merged input
`((strideLabels j, List.replicate P ([] : List Record)), tally w)` is

  `Vmerge = size ((strideLabels j, List.replicate P []), tally w)
            + (P + 1) * size (tally w)`.

We bound `Vmerge ≤ 60 * (AdaptivePacketDirect.volume p + 1)` and
`(strideLabels j).length + 1) * Vmerge ≤ 60 * NativeGatherClock.price j`.

Arithmetic (all quantities at the actual stage): write `V` for the
packet volume, `q = (strideLabels j).length`, `W = w`.
`size (strideLabels j) ≤ 24*(V+1)` is
`NativeGatherVolumeClosure.strideLabels_size_volume_le`.
`size (List.replicate P ([] : List Record)) = 2*P + 1`.
`size (tally W) = 2*W + 1`.  Hence, with `size_prod`,

  Vmerge = size (strideLabels j) + (2*P + 1) + (2*W + 1) + 2
           + (P + 1) * (2*W + 1)
       ≤ 24(V+1) + (2P + 2W + 4) + (P+1)(2W+1).

`P*W ≤ V` (`P*W*(p.w+1) ≤ V` from `stock_count_factor`, as in the
closure file), so `P ≤ V`, `W ≤ V`, `P*W ≤ V`, and

  (P+1)*(2W+1) = 2*P*W + P + 2W + 1 ≤ 2V + V + 2V + 1 = 5V + 1,

so `Vmerge ≤ 24(V+1) + (2V + 2V + 4) + (5V + 1) = 33V + 29 ≤ 60(V+1)`.

For the price: `price j = (V j + 1) * ((input j).1.length + 1)^3` with
`V j = volume p` (by def) and `(input j).1 = (labelFullControls j.1).1`
whose length is `q = (strideLabels j).length`
(`NativePaddedRead.strideLabels_length` and the definitional
`forwardInput`).  Since `(q+1) ≤ (q+1)^3` and `Vmerge ≤ 60*(V+1)`,

  (q+1) * Vmerge ≤ 60 * (V+1) * (q+1)^3 = 60 * price j.  ∎
-/

namespace AdaptiveTape.NativeMergeRate

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeGatherVolumeClosure
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePacketSignedStage (Label)

local notation "vol" => OAI.Computability.NearSquareRoot.AdaptivePacketDirect.volume
local notation "Pkt" => OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet

noncomputable section

variable {cutoff parameter : ℕ}

/-- The merge-trim input volume at the actual stride labels. -/
def Vmerge (j : StrideStage cutoff parameter) : ℕ :=
  size ((strideLabels j, List.replicate (prefixCount j.1.packet.1)
      ([] : List Record)), tally (liveWidthStock j.1.packet.1 j.1.fragment)) +
    (prefixCount j.1.packet.1 + 1) *
      size (tally (liveWidthStock j.1.packet.1 j.1.fragment))

/-- `size (tally n) = 2n + 1`. -/
theorem size_tally_eq (n : ℕ) : size (tally n) = 2 * n + 1 := by
  rw [size_tally, tally_length]

/-- `size (List.replicate n ([] : List Record)) = 2n + 1` (each empty
record has size 1; a list of `n` of them has size `n*(1+1)+1`). -/
theorem size_replicate_nil (n : ℕ) :
    size (List.replicate n ([] : List Record)) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, size_cons, ih]
    simp [Nat.mul_succ]
    omega

/-- `P * W ≤ volume p` from `rows.count = P * W` and
`volume p = rows.count * (p.w + 1) + description.count`. -/
theorem prefix_mul_live_le_volume (p : Pkt) (b : ℕ) (hb : b ≤ p.n) :
    prefixCount p * liveWidthStock p b ≤ vol p := by
  have hvol : vol p = p.rows.count * (p.w + 1) + p.description.count := rfl
  rw [hvol, stock_count_factor p b hb]
  have h1 : (prefixCount p * liveWidthStock p b) * (p.w + 1) ≥
      prefixCount p * liveWidthStock p b :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

theorem Vmerge_le (j : StrideStage cutoff parameter) :
    Vmerge j ≤ 60 * (vol j.1.packet.1 + 1) := by
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hPpos : 0 < prefixCount j.1.packet.1 := prefixCount_pos j.1.packet.1
  have hWpos : 0 < liveWidthStock j.1.packet.1 j.1.fragment :=
    liveWidthStock_pos j.1.packet.1 j.1.fragment ⟨j.2, j.1.fragmentFits⟩
  have hPW : prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment ≤
      vol j.1.packet.1 :=
    prefix_mul_live_le_volume j.1.packet.1 j.1.fragment hb
  have hP : prefixCount j.1.packet.1 ≤ vol j.1.packet.1 :=
    (Nat.le_mul_of_pos_right _ hWpos).trans hPW
  have hW : liveWidthStock j.1.packet.1 j.1.fragment ≤ vol j.1.packet.1 :=
    (Nat.le_mul_of_pos_left _ hPpos).trans hPW
  have hlabels : size (strideLabels j) ≤ 24 * (vol j.1.packet.1 + 1) :=
    strideLabels_size_volume_le j
  have hsize : size ((strideLabels j,
        List.replicate (prefixCount j.1.packet.1) ([] : List Record)),
      tally (liveWidthStock j.1.packet.1 j.1.fragment)) =
      size (strideLabels j) + (2 * prefixCount j.1.packet.1 + 1) +
        (2 * liveWidthStock j.1.packet.1 j.1.fragment + 1) + 2 := by
    have h1 := size_prod (strideLabels j,
      List.replicate (prefixCount j.1.packet.1) ([] : List Record))
    have h2 := size_prod ((strideLabels j,
      List.replicate (prefixCount j.1.packet.1) ([] : List Record)),
      tally (liveWidthStock j.1.packet.1 j.1.fragment))
    simp only [] at h1 h2
    rw [size_replicate_nil] at h1
    rw [size_tally_eq] at h2
    omega
  unfold Vmerge
  rw [hsize, size_tally_eq]
  have hprod : (prefixCount j.1.packet.1 + 1) *
        (2 * liveWidthStock j.1.packet.1 j.1.fragment + 1) =
      2 * (prefixCount j.1.packet.1 * liveWidthStock j.1.packet.1 j.1.fragment) +
        prefixCount j.1.packet.1 + 2 * liveWidthStock j.1.packet.1 j.1.fragment + 1 := by ring
  rw [hprod]
  omega

theorem Vmerge_mul_le_price (j : StrideStage cutoff parameter) :
    ((strideLabels j).length + 1) * Vmerge j ≤
      60 * AdaptiveTape.NativeGatherClock.price j := by
  set V := vol j.1.packet.1 with hVdef
  set q := (strideLabels j).length with hqdef
  have hVj : AdaptiveTape.NativeStrideHeader.V j = V := rfl
  have hprice : AdaptiveTape.NativeGatherClock.price j =
      (V + 1) * (q + 1) ^ 3 := by
    show (AdaptiveTape.NativeStrideHeader.V j + 1) *
        ((AdaptiveTape.NativeGatherClock.input j).1.length + 1) ^ 3 = _
    rw [hVj]
    have hlen : (AdaptiveTape.NativeGatherClock.input j).1.length = q := by
      have e : (AdaptiveTape.NativeGatherClock.input j).1.length =
          (AdaptiveTape.NativeLiveFragment.forwardInput j.1.packet.1 j.1.fragment
            (AdaptiveTape.NativeLabelControls.labelFullControls j.1)).1.length := rfl
      rw [e]
      exact (AdaptiveTape.NativePaddedRead.strideLabels_length j).symm
    rw [hlen]
  have hVm := Vmerge_le j
  have hcube : q + 1 ≤ (q + 1) ^ 3 := by
    have h1 : 1 ≤ q + 1 := Nat.succ_pos q
    calc q + 1 = (q + 1) ^ 1 := by rw [pow_one]
      _ ≤ (q + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  rw [hprice]
  calc (q + 1) * Vmerge j ≤ (q + 1) * (60 * (V + 1)) :=
        Nat.mul_le_mul_left _ hVm
    _ ≤ ((q + 1) ^ 3) * (60 * (V + 1)) :=
        Nat.mul_le_mul_right _ hcube
    _ = 60 * ((V + 1) * (q + 1) ^ 3) := by ring

/-- Combined rate statement. -/
theorem mergeRate (j : StrideStage cutoff parameter) :
    Vmerge j ≤ 60 * (vol j.1.packet.1 + 1) ∧
      ((strideLabels j).length + 1) * Vmerge j ≤
        60 * AdaptiveTape.NativeGatherClock.price j :=
  ⟨Vmerge_le j, Vmerge_mul_le_price j⟩

#print axioms Vmerge_le
#print axioms Vmerge_mul_le_price
#print axioms mergeRate

end

end AdaptiveTape.NativeMergeRate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
