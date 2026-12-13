/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinCharge
import AdaptiveNativeThinPanel
import AdaptiveNativeAstraFourierPanel
import AdaptiveNativeMergeDims
import AdaptiveInterchangePivotHeader
import AdaptiveNativeEntry

/-! # Uniform real movement bound for the `m` skinny chart calls

Derivation (chapters 03 §1–§2, 04 §2; pattern of
`AdaptiveNativeAstraChartCharge.charge`):

For the physical job `j = D.job i`, `hm : 2 ≤ m j`,
`hJ : J j = rows (m j) * capacity (m j)`, let `D := Wire.Skinny.D j hm`,
`L := Wire.Skinny.L j hm = m^3/2`.  One skinny chart call is a sheet
over `Wire.Skinny.panel j hm hJ k` (which is definitionally
`ThinSlabGen.nativePanel j D L hD hL hslack (main k) (main k)`):
`ThinData.sheet_cost` gives `packetCost + 1 ≤ (4d+9)*(vol+1)` and
`ThinData.exists_child_volume` gives, for one absolute `C₁`,
`volume child + 1 ≤ C₁ * ((4d+9)*(vol+1))`.
The payload bound `d ≤ C₂*(clog 2 m + 2)^3` yields
`4d+9 ≤ (4C₂+9)*(clog 2 m + 2)^3`.
Writing `total = rows(thin)*(w+1)`, `packet_description_and_rows_bounds`
gives `vol + 1 ≤ (2*base+6)*(total+1) ≤ (2*base+6)*2*total` (total ≥ 1).
Hence, dropping the `+1`s into volume factors via `1 ≤ volume`,

  m * volume child ≤ m * C₁ * (4d+9) * (vol+1)
    ≤ C₁*(4C₂+9)*(2*base+6)*2 * (m*(clog+2)^3 * total)
    ≤ C' * 96 * rows(src)*(w+1)          [physical_thin_charge]
    ≤ C' * 96 * volume(src j)            [volume def]
    ≤ C' * 192 * volume i.val            [pad_vol_le: job packet = pad]

in reals, with `K = C'*96*192` uniform.  No shortness bound is used. -/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open AdaptiveTape.NativeLarge
open AdaptiveTape.NativeStrideGather
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.NativeLiveFragment AdaptiveTape.NativeLabelControls

noncomputable section

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m)
variable (hp : 2 < p)

set_option maxHeartbeats 2000000

/-- `vol q + 1 ≤ (2*base+6) * (rows q * (w q + 1) + 1)` for every packet,
from `packet_description_and_rows_bounds` (`L+1 ≤ 2^L ≤ rows`). -/
theorem volume_add_one_le (q : InterchangeROMBinary.Packet) :
    AdaptivePacketDirect.volume q + 1 ≤
      (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
  obtain ⟨hdesc, hrows⟩ :=
    AdaptiveTape.InterchangePivotHeader.packet_description_and_rows_bounds q
  have hL1 : (2 * q.n + q.P.length + q.G.length + q.B.length) + 1 ≤ q.rows.count := by
    calc (2 * q.n + q.P.length + q.G.length + q.B.length) + 1
        ≤ 2 ^ (2 * q.n + q.P.length + q.G.length + q.B.length) :=
          Nat.lt_two_pow_self
      _ ≤ q.rows.count := hrows
  have hdesc1 : q.description.count + 1 ≤
      (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
    have h1 : (2 * q.n + q.P.length + q.G.length + q.B.length) + 1 ≤ q.rows.count * (q.w + 1) + 1 := by
      calc (2 * q.n + q.P.length + q.G.length + q.B.length) + 1 ≤ q.rows.count := hL1
        _ ≤ q.rows.count * (q.w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ ≤ q.rows.count * (q.w + 1) + 1 := Nat.le_add_right _ _
    have hY : 1 ≤ q.rows.count * (q.w + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hsplit : (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) =
        (2 * Net.Shuttle.base + 4) * (q.rows.count * (q.w + 1) + 1) +
          (2 * Net.Shuttle.base + 8) * (q.rows.count * (q.w + 1) + 1) := by ring
    have hXle := Nat.mul_le_mul_left (2 * Net.Shuttle.base + 4) h1
    have hYle := Nat.mul_le_mul_left (2 * Net.Shuttle.base + 8) hY
    rw [hsplit]
    have hb8 : 1 ≤ (2 * Net.Shuttle.base + 8) * (q.rows.count * (q.w + 1) + 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hvol : AdaptivePacketDirect.volume q =
      q.rows.count * (q.w + 1) + q.description.count := rfl
  rw [hvol]
  have hr : q.rows.count * (q.w + 1) ≤ (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
    calc q.rows.count * (q.w + 1) ≤ q.rows.count * (q.w + 1) + 1 := Nat.le_add_right _ _
      _ ≤ (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
          have hb : 1 ≤ 4 * Net.Shuttle.base + 12 := by omega
          calc q.rows.count * (q.w + 1) + 1 = 1 * (q.rows.count * (q.w + 1) + 1) := by ring
            _ ≤ (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := Nat.mul_le_mul_right _ hb
  have hsum : q.rows.count * (q.w + 1) + q.description.count + 1 ≤
      (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
    have h2 : q.rows.count * (q.w + 1) + (q.description.count + 1) ≤
        (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := by
      have hb1 : 1 ≤ 4 * Net.Shuttle.base + 12 := by omega
      have hle1 : q.rows.count * (q.w + 1) ≤ (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := hr
      have hle2 : q.description.count + 1 ≤ (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) := hdesc1
      -- strengthen: rows*(w+1) ≤ (rows*(w+1)+1) ≤ (4b+12)*(rows*(w+1)+1) - (desc+1) is false in general; use factor 2 slack via hdesc1 with smaller constant:
      have hsmall : q.description.count + 1 ≤ (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) := by
        have h1 : (2 * q.n + q.P.length + q.G.length + q.B.length) + 1 ≤ q.rows.count * (q.w + 1) + 1 := by
          calc (2 * q.n + q.P.length + q.G.length + q.B.length) + 1 ≤ q.rows.count := hL1
            _ ≤ q.rows.count * (q.w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            _ ≤ q.rows.count * (q.w + 1) + 1 := Nat.le_add_right _ _
        have hY : 1 ≤ q.rows.count * (q.w + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have hsplit : (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) =
            (2 * Net.Shuttle.base + 4) * (q.rows.count * (q.w + 1) + 1) +
              2 * (q.rows.count * (q.w + 1) + 1) := by ring
        have hXle := Nat.mul_le_mul_left (2 * Net.Shuttle.base + 4) h1
        rw [hsplit]
        omega
      have hrows2 : q.rows.count * (q.w + 1) ≤ (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) := by
        calc q.rows.count * (q.w + 1) ≤ q.rows.count * (q.w + 1) + 1 := Nat.le_add_right _ _
          _ ≤ (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) := by
              have hb : 1 ≤ 2 * Net.Shuttle.base + 6 := by omega
              calc q.rows.count * (q.w + 1) + 1 = 1 * (q.rows.count * (q.w + 1) + 1) := by ring
                _ ≤ (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) := Nat.mul_le_mul_right _ hb
      have hsplit : (4 * Net.Shuttle.base + 12) * (q.rows.count * (q.w + 1) + 1) =
          (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) +
            (2 * Net.Shuttle.base + 6) * (q.rows.count * (q.w + 1) + 1) := by ring
      rw [hsplit]; omega
    omega
  exact hsum

/-- Sheet over the physical skinny panel at call `k`, with payload bound
`d`.  Its panel is `nativePanel` at `D, L`, i.e. `Wire.Skinny.panel`. -/
abbrev skinnySheet {cutoff parameter : ℕ}
    (j : NativeStrideGather.StrideStage cutoff parameter) (hm : 2 ≤ NativeAstraChart.Layout.m j)
    (hJ : NativeAstraChart.Layout.J j =
      NativeGood.rows (NativeAstraChart.Layout.m j) * NativeLarge.capacity (NativeAstraChart.Layout.m j))
    (k : Fin (NativeAstraChart.Layout.m j)) (d : ℕ)
    (x : Fin ((ThinSlabGen.nativePanel j (Wire.Skinny.D j hm) (Wire.Skinny.L j hm)
      (Wire.Skinny.depth_pos j hm) (Wire.Skinny.saved_pos j hm)
      (Wire.Skinny.fits j hm hJ)
      (NativeAstraChart.Layout.main j k) (NativeAstraChart.Layout.main j k)).live *
      (ThinSlabGen.nativePanel j (Wire.Skinny.D j hm) (Wire.Skinny.L j hm)
        (Wire.Skinny.depth_pos j hm) (Wire.Skinny.saved_pos j hm)
        (Wire.Skinny.fits j hm hJ)
        (NativeAstraChart.Layout.main j k) (NativeAstraChart.Layout.main j k)).p.w) → Word)
    (bound : ∀ i, (x i).length ≤ d) :
    NativeAstraChart.Sheet :=
  (⟨d, x, bound⟩ : ThinSlabGen.ThinData j (Wire.Skinny.D j hm) (Wire.Skinny.L j hm)
    (Wire.Skinny.depth_pos j hm) (Wire.Skinny.saved_pos j hm)
    (Wire.Skinny.fits j hm hJ)
    (NativeAstraChart.Layout.main j k) (NativeAstraChart.Layout.main j k)).sheet

/-- Main theorem: for the physical job of a wide packet, `m` times the
child volume of any skinny sheet with payload `d ≤ C₂*(clog 2 m + 2)^3`
is at most a uniform real constant times the packet volume. -/
theorem thin_volume_charge (C₂ : ℕ) :
    ∃ K : ℝ, ∀ {cutoff parameter : ℕ} (D : NativeLiveFrame.Radices cutoff parameter)
      (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
      (hm : 2 ≤ NativeAstraChart.Layout.m (D.job i))
      (hJ : NativeAstraChart.Layout.J (D.job i) =
        NativeGood.rows (NativeAstraChart.Layout.m (D.job i)) *
          NativeLarge.capacity (NativeAstraChart.Layout.m (D.job i)))
      (k : Fin (NativeAstraChart.Layout.m (D.job i))) (d : ℕ)
      (hd : d ≤ C₂ * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3)
      (x : Fin ((ThinSlabGen.nativePanel (D.job i) (Wire.Skinny.D (D.job i) hm)
          (Wire.Skinny.L (D.job i) hm)
          (Wire.Skinny.depth_pos (D.job i) hm) (Wire.Skinny.saved_pos (D.job i) hm)
          (Wire.Skinny.fits (D.job i) hm hJ)
          (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).live *
          (ThinSlabGen.nativePanel (D.job i) (Wire.Skinny.D (D.job i) hm)
            (Wire.Skinny.L (D.job i) hm)
            (Wire.Skinny.depth_pos (D.job i) hm) (Wire.Skinny.saved_pos (D.job i) hm)
            (Wire.Skinny.fits (D.job i) hm hJ)
            (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).p.w) → Word)
      (bound : ∀ t, (x t).length ≤ d),
      (NativeAstraChart.Layout.m (D.job i) : ℝ) *
        (AdaptivePacketDirect.volume
          (skinnySheet (D.job i) hm hJ k d x bound).child : ℝ) ≤
        K * (AdaptivePacketDirect.volume i.val : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := ThinSlabGen.ThinData.exists_child_volume
  refine ⟨C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2 * 96 * 2, ?_⟩
  intro cutoff parameter D i hm hJ k d hd x bound
  have hD : 0 < (Wire.Skinny.D (D.job i) hm) := Wire.Skinny.depth_pos (D.job i) hm
  have hL : 0 < (Wire.Skinny.L (D.job i) hm) := Wire.Skinny.saved_pos (D.job i) hm
  have hslack := Wire.Skinny.fits (D.job i) hm hJ
  have hsheet : skinnySheet (D.job i) hm hJ k d x bound = (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet := rfl
  -- child volume in ℕ
  have hchild := hC₁ (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack
    (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k) (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k))
    -- payload factor
  have hfactor : 4 * d + 9 ≤ (4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3 := by
    have hclog : 1 ≤ (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3 :=
      Nat.one_le_pow _ _ (by omega)
    nlinarith [hd, hclog, Nat.zero_le C₂]
  -- thin packet volume
  have hvolthin := volume_add_one_le (ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm))
  have htotal1 : 1 ≤ ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) := by
    show 1 ≤ (ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1)
    have hpre : 0 < ThinSlabGen.pre (D.job i) := AdaptiveTape.NativeGatherVolumeClosure.prefixCount_pos _
    have htail : 0 < ThinSlabGen.tail (D.job i) := tailCount_pos _ _
    have hpos : 0 < (ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm)).rows.count := by
      rw [ThinSlabGen.count_thin (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack]
      exact Nat.mul_pos hpre (Nat.mul_pos (Nat.pos_of_ne_zero (fun hz => by
        have h2 := ThinSlabGen.lower (Wire.Skinny.D (D.job i) hm) hD
        have hpos2 : 0 < 2 ^ ThinSlabGen.small (Wire.Skinny.D (D.job i) hm) := Nat.two_pow_pos _
        omega)) htail)
    exact Nat.mul_pos hpos (Nat.succ_pos _)
  have hwthin : (ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm)).w = (ThinSlabGen.src (D.job i)).w := rfl
  have hvol2 : ThinSlabGen.ThinData.vol (D.job i) (Wire.Skinny.D (D.job i) hm) + 1 ≤
      (4 * Net.Shuttle.base + 12) * (ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) + 1) := by
    have h2 := hvolthin
    have he : ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) =
        (ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm)).rows.count * ((ThinSlabGen.thin (D.job i) (Wire.Skinny.D (D.job i) hm)).w + 1) := rfl
    rw [he]
    exact h2
  have hvol3 : ThinSlabGen.ThinData.vol (D.job i) (Wire.Skinny.D (D.job i) hm) + 1 ≤
      (4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) := by
    calc ThinSlabGen.ThinData.vol (D.job i) (Wire.Skinny.D (D.job i) hm) + 1
        ≤ (4 * Net.Shuttle.base + 12) * (ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) + 1) := hvol2
      _ ≤ (4 * Net.Shuttle.base + 12) * (ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) + ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = (4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) := by ring
  -- assemble in ℕ: volume child ≤ C₁ * ((4C₂+9)*(clog+2)^3) * ((2base+6)*2*total)
  have hchild2 : AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child ≤
      C₁ * ((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
        ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) := by
    have h1 : AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child + 1 ≤
        C₁ * ((4 * d + 9) * (ThinSlabGen.ThinData.vol (D.job i) (Wire.Skinny.D (D.job i) hm) + 1)) := hchild
    have h2 : (4 * d + 9) * (ThinSlabGen.ThinData.vol (D.job i) (Wire.Skinny.D (D.job i) hm) + 1) ≤
        ((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
          ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) :=
      Nat.mul_le_mul hfactor hvol3
    have h3 := h1.trans (Nat.mul_le_mul_left C₁ h2)
    have h4 : AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child ≤
        C₁ * (((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
          ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm))) := by omega
    have heq : C₁ * (((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
        ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm))) =
        C₁ * ((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
          ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) := by ring
    rw [heq] at h4; exact h4
  -- multiply by m (D.job i); note (Wire.batch (D.job i) hm).m = m (D.job i) definitionally
  have hcharge := physical_thin_charge (D.job i) hm hJ
  have hm_eq : (Wire.batch (D.job i) hm).m = NativeAstraChart.Layout.m (D.job i) := rfl
  have hDD_eq : (Wire.Skinny.D (D.job i) hm) = NativeAstraChart.Layout.cols (D.job i) *
      ((Wire.batch (D.job i) hm).thin * (Wire.batch (D.job i) hm).C) := rfl
  have hcharge2 : NativeAstraChart.Layout.m (D.job i) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3 *
        ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm) ≤
      96 * (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1) := hcharge
  -- m * volume child ≤ C₁*(4C₂+9)*(2base+6)*2 * (m*(clog+2)^3*total)
  have hmul : NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child ≤
      (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
        (NativeAstraChart.Layout.m (D.job i) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3 *
          ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) := by
    have h := Nat.mul_le_mul_left (NativeAstraChart.Layout.m (D.job i)) hchild2
    calc NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child
        ≤ NativeAstraChart.Layout.m (D.job i) *
            (C₁ * ((4 * C₂ + 9) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3) *
              ((4 * Net.Shuttle.base + 12) * 2 * ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm))) := h
      _ = (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
            (NativeAstraChart.Layout.m (D.job i) * (Nat.clog 2 (NativeAstraChart.Layout.m (D.job i)) + 2) ^ 3 *
              ThinSlabGen.total (D.job i) (Wire.Skinny.D (D.job i) hm)) := by ring
  have hmul2 : NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child ≤
      (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
        (96 * (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1)) :=
    hmul.trans (Nat.mul_le_mul_left _ hcharge2)
  -- src volume and pad
  have hsrc : (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1) ≤
      AdaptivePacketDirect.volume (ThinSlabGen.src (D.job i)) := by
    change _ ≤ (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1) +
      (ThinSlabGen.src (D.job i)).description.count
    exact Nat.le_add_right _ _
  have hpad : AdaptivePacketDirect.volume (ThinSlabGen.src (D.job i)) ≤
      2 * AdaptivePacketDirect.volume i.val := by
    have h := AdaptiveTape.NativeMergeDims.pad_vol_le D i
    have he : (ThinSlabGen.src (D.job i)) = (D.job i).1.packet.1 := rfl
    rw [he]
    exact h.trans (Nat.mul_le_mul_left 2 (le_refl _))
  have hfinal : NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child ≤
      (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2 * 96 * 2) *
        AdaptivePacketDirect.volume i.val := by
    calc NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child
        ≤ (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
            (96 * (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1)) := hmul2
      _ ≤ (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
            (96 * AdaptivePacketDirect.volume (ThinSlabGen.src (D.job i))) := by
          apply Nat.mul_le_mul_left
          have h96 : 96 * (ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1) =
              96 * ((ThinSlabGen.src (D.job i)).rows.count * ((ThinSlabGen.src (D.job i)).w + 1)) := by ring
          rw [h96]
          exact Nat.mul_le_mul_left 96 hsrc
      _ ≤ (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2) *
            (96 * (2 * AdaptivePacketDirect.volume i.val)) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_left 96 hpad
      _ = (C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2 * 96 * 2) *
            AdaptivePacketDirect.volume i.val := by ring
  -- cast to ℝ
  have hcast : ((NativeAstraChart.Layout.m (D.job i) * AdaptivePacketDirect.volume (⟨d, x, bound⟩ : ThinSlabGen.ThinData (D.job i) (Wire.Skinny.D (D.job i) hm) (Wire.Skinny.L (D.job i) hm) hD hL hslack (NativeAstraChart.Layout.main (D.job i) k) (NativeAstraChart.Layout.main (D.job i) k)).sheet.child : ℕ) : ℝ) ≤
      ((C₁ * (4 * C₂ + 9) * (4 * Net.Shuttle.base + 12) * 2 * 96 * 2) *
        AdaptivePacketDirect.volume i.val : ℕ) := by exact_mod_cast hfinal
  push_cast at hcast
  exact hcast

#print axioms volume_add_one_le
#print axioms thin_volume_charge

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
