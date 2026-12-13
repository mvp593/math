/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLivePost
import AdaptiveNativeLocalCert
import AdaptiveNativeSplitCost
import AdaptiveNativeDyadicPrice
import AdaptiveNativePositivePacket

namespace AdaptiveTape.NativeLiveFrame.Entry
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open OAI.Computability.NearSquareRoot.AdaptiveTape
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeDyadicPrice NativeGatherClock NativeStrideHeader NativePositivePacket
noncomputable section
variable {cutoff parameter : ℕ} {G : NativeGeometry cutoff parameter}
variable (E : Entry G)

/-- Exactly the facts about the header generator and the physical job that
are needed to pay for all label scans. -/
structure Dyadic (E : Entry G) : Prop where
  packet : ∀ i, (E.job i).1.packet.1 = pad i.1
  layout : ∀ i, IsDyadicFragment (E.job i).1
  labels : ∀ i, (E.job i).1.geometry.labels = stageLabelCount parameter i.1.n
  mint : ∃ A : ℕ, ∀ i, E.time i + E.space i ≤ A * (packetVolume i.1 + 1)

abbrev scale (parameter : ℕ) (i : WidePacket cutoff) (d : ℕ) :=
  (packetVolume i.1 + 1) * (2 + interchangeArity parameter i.1.n)^d

theorem price_paid (h : E.Dyadic) (i : WidePacket cutoff) :
    price (E.job i) ≤ 16 * scale parameter i 27603 := by
  have hl : (E.job i).1.geometry.labels ≤
      (2+interchangeArity parameter (E.job i).1.packet.1.n)^9200 := by
    rw [h.labels,h.packet]
    exact stageLabelCount_poly_arity _ _
  refine (price_le_predPoly (E.job i) (h.layout i) 9200 hl).trans ?_
  unfold V scale
  rw [h.packet, ← Nat.mul_assoc 16]
  apply Nat.mul_le_mul_right
  have hv : AdaptivePacketDirect.volume (pad i.1) ≤ 2*packetVolume i.1 := pad_volume_le _
  omega

theorem split_price (h : E.Dyadic) : ∃ K : ℕ, ∀ i,
    E.split.localCost i ≤ K * scale parameter i 27603 := by
  obtain ⟨A,mint⟩ := h.mint
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    G.regime.gauge
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost (E.mint.compose
    ((labelsABI.on E.job).right G.regime.header))
  refine ⟨C * (2*A + 2*H + 33),fun i => (hC i).trans ?_⟩
  rw [Nat.mul_assoc C]
  apply Nat.mul_le_mul_left
  let P := scale parameter i 27603
  have hv : packetVolume i.1 + 1 ≤ P := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hm := (mint i).trans (Nat.mul_le_mul_left A hv)
  have hh : (G.regime.header i).count ≤ H * P :=
    (hH i).trans (Nat.mul_le_mul_left H ((Nat.le_succ _).trans hv))
  have hg : price (E.job i) ≤ 16*P := E.price_paid h i
  change E.time i + ((G.regime.header i).count + price (E.job i)) +
    max (E.space i) (price (E.job i) + (G.regime.header i).count) + 1 ≤ (2*A+2*H+33)*P
  rw [Nat.add_mul _ 33 P,Nat.add_mul _ (2*H) P,Nat.mul_assoc 2 A,Nat.mul_assoc 2 H]
  omega

#print axioms price_paid
#print axioms split_price
end
end AdaptiveTape.NativeLiveFrame.Entry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
