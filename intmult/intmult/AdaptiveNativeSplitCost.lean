/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeReserveCore
import AdaptiveNativeStagePrice

/-! # The actual first main-slot stage (`NativeGeometry.bankSplit`) is linear in packet volume

`NativeGeometry.bankSplit G` is, up to the two zero-cost casts,
`FrameStage.ofBoundedTask (NativeGeometry.bankSplit_task G)`.  The underlying
bounded task has time `size (splitTriple G i)` and space
`(send (splitTriple G i)).count + size (splitTriple G i)`, and
`(send x).count = size x`.  The three components of the split triple are each
`O(volume i.1 + 1)`:

* the stage header tree is `send (mkStageHeader ...)`, whose size is bounded by
  `stageHeaderCost`, which is `O(volume)` by `stageHeaderCost_le_volume`;
* the child header is the slot child's packet description, bounded by the
  child volume, which is `O(volume)` by `Slice.childVolume`;
* the row bank is the native payload of the slot child, bounded by four times
  the child volume plus one (`AdaptivePacketNative.payload_count`, private
  there and copied here exactly as in `AdaptiveNativeReserveCore`).

Pricing the task at the shared price `2 * M * (volume + 1)` via
`AdaptiveTape.StagePrice.ofBoundedTask_localCost_le_price` then gives the bound
for the actual first field of `mainSlotStage`. -/

namespace AdaptiveNativeSplitCost

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeFrameExec

open OAI.Computability.NearSquareRoot.AdaptivePacketNative in
open private payload_count from AdaptivePacketNative in
private theorem nativePayload_le (p : Packet) :
    (AdaptivePacketNative.payload p).count ≤
      4 * (AdaptivePacketDirect.volume p + 1) :=
  payload_count p

/-- For every native geometry `G`, the actual first main-slot stage
`G.bankSplit` has local cost at most a uniform constant times
`AdaptivePacketDirect.volume i.1 + 1`. -/
theorem bankSplit_localCost_le {cutoff parameter : ℕ}
    (G : NativeGeometry cutoff parameter) :
    ∃ C : ℕ, ∀ i : WidePacket cutoff,
      G.bankSplit.localCost i ≤
        C * (AdaptivePacketDirect.volume i.1 + 1) := by
  -- Child volume: `volume (slot child) + 1 ≤ K * (volume i.1 + 1)`.
  obtain ⟨K, hK⟩ := Slice.childVolume
  -- Stage-header cost: `stageHeaderCost i ≤ B * volume i.1`.
  obtain ⟨B, hB⟩ := stageHeaderCost_le_volume cutoff parameter
    G.fragment G.realizes
  -- Price the underlying bounded task at `P i = S * (volume i.1 + 1)`.
  set M : ℕ := B + 5 * K + 2 with hM
  set S : ℕ := 2 * M with hS
  have hprice : ∀ i : WidePacket cutoff,
      size (NativeGeometry.splitTriple G i) ≤
        S * (AdaptivePacketDirect.volume i.1 + 1) ∧
      (send (NativeGeometry.splitTriple G i)).count +
          size (NativeGeometry.splitTriple G i) ≤
        S * (AdaptivePacketDirect.volume i.1 + 1) := by
    intro i
    -- The slot's parent is `i.1` definitionally.
    have hpar : (G.slot i).parent = i.1 := rfl
    have hchild : AdaptivePacketDirect.volume (G.slot i).child + 1 ≤
        K * (AdaptivePacketDirect.volume i.1 + 1) := hK (G.slot i)
    -- Header component: `(regime G).header i = send (mkStageHeader ...)`, and
    -- `size (mkStageHeader ...) ≤ stageHeaderCost ... i ≤ B * volume ≤ B * (volume + 1)`.
    have hhead : ((G.regime).header i).count ≤
        B * (AdaptivePacketDirect.volume i.1 + 1) := by
      have hsz : size (mkStageHeader parameter G.fragment i) ≤
          stageHeaderCost cutoff parameter G.fragment G.realizes i := by
        unfold stageHeaderCost
        exact Nat.le_add_left _ _
      have htree : ((G.regime).header i).count =
          size (mkStageHeader parameter G.fragment i) := rfl
      rw [htree]
      exact hsz.trans ((hB i).trans
        (Nat.mul_le_mul_left B (Nat.le_succ _)))
    -- Child-header component: the slot child's description count.
    have hchead : (G.childHeader i).count ≤
        K * (AdaptivePacketDirect.volume i.1 + 1) := by
      have hdesc : (G.childHeader i).count ≤
          AdaptivePacketDirect.volume (G.slot i).child :=
        Nat.le_add_left _ _
      omega
    -- Row-bank component: the native payload of the slot child.
    have hrows : (G.rows i).count ≤
        (4 * K) * (AdaptivePacketDirect.volume i.1 + 1) := by
      have hpay := nativePayload_le (G.slot i).child
      have h4 : 4 * (AdaptivePacketDirect.volume (G.slot i).child + 1) ≤
          4 * (K * (AdaptivePacketDirect.volume i.1 + 1)) :=
        Nat.mul_le_mul_left 4 hchild
      have heq : 4 * (K * (AdaptivePacketDirect.volume i.1 + 1)) =
          (4 * K) * (AdaptivePacketDirect.volume i.1 + 1) := by ring
      exact hpay.trans (h4.trans_eq heq)
    -- Assemble: `size triple = header + childHeader + rows + 2 ≤ M * (V + 1)`.
    have hsize : size (NativeGeometry.splitTriple G i) ≤
        M * (AdaptivePacketDirect.volume i.1 + 1) := by
      have hdist : M * (AdaptivePacketDirect.volume i.1 + 1) =
          B * (AdaptivePacketDirect.volume i.1 + 1) +
            (4 * K) * (AdaptivePacketDirect.volume i.1 + 1) +
            (K * (AdaptivePacketDirect.volume i.1 + 1) +
              2 * (AdaptivePacketDirect.volume i.1 + 1)) := by
        rw [hM]; ring
      have htree_h : size ((G.regime).header i) =
          ((G.regime).header i).count := rfl
      have htree_c : size (G.childHeader i) = (G.childHeader i).count := rfl
      have htree_r : size (G.rows i) = (G.rows i).count := rfl
      simp only [NativeGeometry.splitTriple, size_prod, htree_h, htree_c, htree_r]
      rw [hdist]
      omega
    have hcnt : (send (NativeGeometry.splitTriple G i)).count =
        size (NativeGeometry.splitTriple G i) := rfl
    constructor
    · rw [hS]
      calc size (NativeGeometry.splitTriple G i)
          ≤ M * (AdaptivePacketDirect.volume i.1 + 1) := hsize
        _ ≤ 2 * (M * (AdaptivePacketDirect.volume i.1 + 1)) := by omega
        _ = (2 * M) * (AdaptivePacketDirect.volume i.1 + 1) := by ring
    · rw [hcnt, hS]
      calc size (NativeGeometry.splitTriple G i) +
            size (NativeGeometry.splitTriple G i)
          ≤ M * (AdaptivePacketDirect.volume i.1 + 1) +
            M * (AdaptivePacketDirect.volume i.1 + 1) := by omega
        _ = (2 * M) * (AdaptivePacketDirect.volume i.1 + 1) := by ring
  -- Price the bounded task, then transport through the zero-cost casts.
  obtain ⟨C, hC⟩ :=
    AdaptiveTape.StagePrice.ofBoundedTask_localCost_le_price
      (NativeGeometry.bankSplit_task G)
      (fun i => S * (AdaptivePacketDirect.volume i.1 + 1))
      (fun i => (hprice i).1) (fun i => (hprice i).2)
  refine ⟨C * (S + 1), fun i => ?_⟩
  have hcast : G.bankSplit.localCost i =
      (FrameStage.ofBoundedTask (NativeGeometry.bankSplit_task G)).localCost i :=
    rfl
  rw [hcast]
  have hle : S * (AdaptivePacketDirect.volume i.1 + 1) + 1 ≤
      (S + 1) * (AdaptivePacketDirect.volume i.1 + 1) := by
    calc S * (AdaptivePacketDirect.volume i.1 + 1) + 1
        ≤ S * (AdaptivePacketDirect.volume i.1 + 1) +
          (AdaptivePacketDirect.volume i.1 + 1) :=
        Nat.add_le_add_left (Nat.le_add_left 1 _) _
      _ = (S + 1) * (AdaptivePacketDirect.volume i.1 + 1) := by ring
  exact (hC i).trans ((Nat.mul_le_mul_left C hle).trans_eq (by ring))

end AdaptiveNativeSplitCost

#print axioms AdaptiveNativeSplitCost.bankSplit_localCost_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
