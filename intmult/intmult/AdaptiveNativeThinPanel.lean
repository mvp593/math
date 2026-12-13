/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinSlab
import AdaptiveNativeAstraChartPanel
import AdaptiveNativeAstraChartSheet

/-! Convert the generalised `ThinSlabGen.skinnyPanel` (arbitrary depth
`D > 0`, arbitrary label count `L > 0`, `L * D ≤ 2 ^ frag j`) into an
actual `NativeAstraChart.Panel`, then package one arbitrary-depth word
bank (`d`, `x`, `bound`) into a native `NativeAstraChart.Sheet` and prove
the volume and shortness estimates with explicit dependence on `d`
(analogues of `ChartLeaf.cost` and `ChartVolume.descriptor`, with `d`
in place of the concrete word cap; no assumed estimate). -/
namespace AdaptiveTape.NativeFourier.Batch
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.NativeLiveFragment AdaptiveTape.NativeStrideGather
open AdaptiveTape
noncomputable section
set_option maxHeartbeats 800000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n) (g : Generated p B.m)
variable (hp : 2 < p)

namespace ThinSlabGen
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (D L : ℕ)

/-- The genuine native panel underlying a skinny panel: same thinned
packet, offsets, width, live count and prefix; shortness, the two-sided
live bound and the extent are the fields of `skinnyPanel` (its extent
statement is `count` unfolded). -/
def nativePanel (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    NativeAstraChart.Panel where
  p := (skinnyPanel j D L hD hL h u v).p
  left := (skinnyPanel j D L hD hL h u v).lft
  right := (skinnyPanel j D L hD hL h u v).rgt
  width := (skinnyPanel j D L hD hL h u v).wid
  leftOK := (skinnyPanel j D L hD hL h u v).leftOK
  rightOK := (skinnyPanel j D L hD hL h u v).rightOK
  live := (skinnyPanel j D L hD hL h u v).live
  pref := (skinnyPanel j D L hD hL h u v).prf
  short := (skinnyPanel j D L hD hL h u v).short
  lo := (skinnyPanel j D L hD hL h u v).lo
  hi := (skinnyPanel j D L hD hL h u v).hi
  extent := (skinnyPanel j D L hD hL h u v).extent

theorem nativePanel_p (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    (nativePanel j D L hD hL h u v).p = thin j D := rfl

theorem nativePanel_live (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    (nativePanel j D L hD hL h u v).live = cells j D := rfl

/-- Shortness, explicit: the native panel prefix is at most twice the
source prefix room times `2 ^ left`. -/
theorem nativePanel_short (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    pref j D u ≤ 2 * room (src j).P * 2 ^ left j D u :=
  (nativePanel j D L hD hL h u v).short

theorem nativePanel_lo (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    (thin j D).rows.count ≤ cells j D := (nativePanel j D L hD hL h u v).lo

theorem nativePanel_hi (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) :
    cells j D ≤ 2 * (thin j D).rows.count := (nativePanel j D L hD hL h u v).hi

/-- One native sheet's worth of data over the thinned panel, with
arbitrary word bound `d` (no concrete cap). -/
structure ThinData (hD : 0 < D) (hL : 0 < L) (h : slack j D L) (u v : Loc j) where
  d : ℕ
  x : Fin ((nativePanel j D L hD hL h u v).live *
      (nativePanel j D L hD hL h u v).p.w) → Word
  bound : ∀ k, (x k).length ≤ d

namespace ThinData
variable {j D L} {hD : 0 < D} {hL : 0 < L} {h : slack j D L} {u v : Loc j}
  (t : ThinData j D L hD hL h u v)

def sheet : NativeAstraChart.Sheet := ⟨nativePanel j D L hD hL h u v, t.d, t.x, t.bound⟩

theorem sheet_d : t.sheet.d = t.d := rfl

theorem sheet_N : t.sheet.N = cells j D * (src j).w := rfl

/-- Volume of the thinned packet, the base paid for by the sheet. -/
abbrev vol {cutoff parameter : ℕ} (jj : StrideStage cutoff parameter) (DD : ℕ) :=
  AdaptivePacketDirect.volume (thin jj DD)

theorem sheet_count : t.sheet.N ≤ 2 * vol j D := by
  have h1 : (thin j D).rows.count * (thin j D).w ≤ vol j D := by
    unfold vol AdaptivePacketDirect.volume
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  have h2 := nativePanel_hi j D L hD hL h u v
  rw [sheet_N]
  change cells j D * (thin j D).w ≤ 2 * vol j D
  calc cells j D * (thin j D).w ≤ (2 * (thin j D).rows.count) * (thin j D).w :=
        Nat.mul_le_mul_right _ h2
    _ = 2 * ((thin j D).rows.count * (thin j D).w) := by ring
    _ ≤ 2 * vol j D := Nat.mul_le_mul_left _ h1

/-- Packet cost of the sheet, explicit in the arbitrary bound `d`:
`packetCost + 1 ≤ (4d + 9) * (vol + 1)` where `vol` is the volume of
the thinned packet.  The packed payload word is `w * (2d)`, so the
`d`-dependence is exactly the factor `4d` in front of `rows * w`. -/
theorem sheet_cost : t.sheet.packetCost + 1 ≤ (4 * t.d + 9) * (vol j D + 1) := by
  have hRW : (thin j D).rows.count * (thin j D).w ≤ vol j D := by
    unfold vol AdaptivePacketDirect.volume
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  have hR : (thin j D).rows.count ≤ vol j D := by
    unfold vol AdaptivePacketDirect.volume
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  have hdesc : (thin j D).description.count ≤ vol j D := by
    unfold vol AdaptivePacketDirect.volume
    exact Nat.le_add_left _ _
  have h4 := Nat.mul_le_mul_left (4 * t.d) hRW
  have hcost : t.sheet.packetCost ≤ (4 * t.d + 3) * vol j D + 6 := by
    rw [NativeAstraChart.Sheet.packetCost, NativeAstraChart.Panel.Payload.parent_volume]
    change 2 * (thin j D).rows.count * ((thin j D).w * (2 * t.d) + 1) +
        (thin j D).description.count + 6 ≤ _
    have heq : 2 * (thin j D).rows.count * ((thin j D).w * (2 * t.d) + 1) =
        4 * t.d * ((thin j D).rows.count * (thin j D).w) + 2 * (thin j D).rows.count := by ring
    rw [heq]
    have hexp : (4 * t.d + 3) * vol j D = 4 * t.d * vol j D + 3 * vol j D := by ring
    rw [hexp]; omega
  have hexp : (4 * t.d + 9) * (vol j D + 1) =
      (4 * t.d + 3) * vol j D + 6 * vol j D + 4 * t.d + 9 := by ring
  rw [hexp]; omega

/-- Child volume, explicit in `d` (analogue of `ChartVolume`): some
absolute constant times `(4d + 9) * (vol + 1)` bounds every sheet child. -/
theorem exists_child_volume : ∃ C : ℕ, ∀ {cutoff parameter : ℕ}
    (j : StrideStage cutoff parameter) (D L : ℕ) (hD : 0 < D) (hL : 0 < L)
    (h : slack j D L) (u v : Loc j) (t : ThinData j D L hD hL h u v),
    AdaptivePacketDirect.volume t.sheet.child + 1 ≤
      C * ((4 * t.d + 9) * (vol j D + 1)) := by
  obtain ⟨C, hC⟩ := AdaptivePacketSlice.Slice.childVolume
  refine ⟨C, fun j D L hD hL h u v t => ?_⟩
  have hc := hC t.sheet.cut
  change AdaptivePacketDirect.volume t.sheet.child + 1 ≤
    C * (t.sheet.packetCost + 1) at hc
  exact hc.trans (Nat.mul_le_mul_left _ t.sheet_cost)

#print axioms nativePanel
#print axioms nativePanel_short
#print axioms ThinData.sheet_cost
#print axioms ThinData.exists_child_volume
end ThinData
end ThinSlabGen
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
