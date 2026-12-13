/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeThinPayload
import AdaptiveNativeThinVolume

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint

noncomputable section
set_option maxHeartbeats 1200000

/-- Uniform packet-cost bound for every thin event, in either direction.
Exponent `2` fixed before all `cutoff`, `parameter`, `H`, packet, edge and
direction parameters; `m, p, R, N, span, S, thin, w, d` all vary.
No stage-cost / `Fast` hypothesis is used. -/
theorem packetCost_cost (b : Bool) :
    Cost Event.R Event.N (fun e : Event b => e.sheet.packetCost) := by
  refine ⟨2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12), 2, fun e => ?_⟩
  let j := job e.H e.edge.packet
  let hm := physicalArity e.H e.edge.packet
  let hJ := physicalStride e.H e.edge.packet
  let Bb := B e.H e.edge.packet
  let Dd := Wire.Skinny.D j hm
  let Ll := Wire.Skinny.L j hm
  have hBb : Bb = Wire.batch j hm := rfl
  set t : Batch.ThinSlabGen.ThinData j Dd Ll (Wire.Skinny.depth_pos j hm)
      (Wire.Skinny.saved_pos j hm) (Wire.Skinny.fits j hm hJ)
      (NativeAstraChart.Layout.main j e.edge.next)
      (NativeAstraChart.Layout.main j e.edge.next) :=
    ⟨e.width, _, _⟩ with ht
  have hcost : e.sheet.packetCost + 1 ≤
      (4 * e.width + 9) * (Batch.ThinSlabGen.ThinData.vol j Dd + 1) := by
    have h := t.sheet_cost
    have hs : t.sheet = e.sheet := rfl
    rw [hs] at h
    have hd : t.d = e.width := rfl
    rw [hd] at h
    exact h
  have hclog : (Nat.clog 2 Bb.m + 2) ^ 3 ≤ Bb.R := Batch.clog_cube_le_rows Bb
  have hR1 : 1 ≤ Bb.R := by
    show 1 ≤ NativeGood.rows Bb.m
    exact Nat.one_le_two_pow
  have hd_le : e.width ≤ 530 * Bb.R := Nat.mul_le_mul_left 530 hclog
  have hfactor : 4 * e.width + 9 ≤ 2129 * (Bb.R + 1) := by omega
  have hvol := Batch.volume_add_one_le (Batch.ThinSlabGen.thin j Dd)
  have hwthin : (Batch.ThinSlabGen.thin j Dd).w = (Batch.ThinSlabGen.src j).w := rfl
  have hwpos : 0 < (Batch.ThinSlabGen.src j).w := j.1.wordPositive
  have hlo : (Batch.ThinSlabGen.thin j Dd).rows.count ≤
      Batch.ThinSlabGen.cells j Dd :=
    Batch.ThinSlabGen.panel_lo j Dd Ll (Wire.Skinny.depth_pos j hm)
      (Wire.Skinny.saved_pos j hm) (Wire.Skinny.fits j hm hJ)
  have hvol_eq : Batch.ThinSlabGen.ThinData.vol j Dd + 1 ≤
      (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) *
        (Batch.ThinSlabGen.cells j Dd * ((Batch.ThinSlabGen.src j).w + 1) + 1) := by
    refine hvol.trans (Nat.mul_le_mul_left _ ?_)
    rw [hwthin]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlo) 1
  have hcells : Batch.ThinSlabGen.cells j Dd * (Batch.ThinSlabGen.src j).w =
      Bb.span * Bb.thin * Bb.S := by
    have h2 := Batch.physical_volume_eq j hm
    rw [← hBb] at h2
    exact h2
  have hw1 : (Batch.ThinSlabGen.src j).w + 1 ≤ 2 * (Batch.ThinSlabGen.src j).w := by omega
  have hN : Event.N e = Bb.span * Bb.R * Bb.S := by
    show Bb.N = Bb.span * Bb.R * Bb.S
    unfold Batch.N Batch.span
    ring
  have hspanpos : 0 < Bb.span := by
    rw [hBb]
    show 0 < (Wire.batch j hm).span
    unfold Batch.span Batch.C
    exact Nat.mul_pos (Wire.batch j hm).pre (NativeLarge.capacity_pos _)
  have hSpos : 0 < Bb.S := by rw [hBb]; exact (Wire.batch j hm).post
  have hthin_le : Bb.thin ≤ Bb.R := Nat.div_le_self _ _
  have hcells_le : Batch.ThinSlabGen.cells j Dd * ((Batch.ThinSlabGen.src j).w + 1) + 1 ≤
      3 * Event.N e := by
    have h1 : Batch.ThinSlabGen.cells j Dd * ((Batch.ThinSlabGen.src j).w + 1) ≤
        2 * (Bb.span * Bb.thin * Bb.S) := by
      calc Batch.ThinSlabGen.cells j Dd * ((Batch.ThinSlabGen.src j).w + 1)
          ≤ Batch.ThinSlabGen.cells j Dd * (2 * (Batch.ThinSlabGen.src j).w) :=
            Nat.mul_le_mul_left _ hw1
        _ = 2 * (Bb.span * Bb.thin * Bb.S) := by
            have htmp : Batch.ThinSlabGen.cells j Dd * (2 * (Batch.ThinSlabGen.src j).w) =
                2 * (Batch.ThinSlabGen.cells j Dd * (Batch.ThinSlabGen.src j).w) := by ring
            rw [htmp, hcells]
    have h2 : Bb.span * Bb.thin * Bb.S ≤ Event.N e := by
      rw [hN]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Bb.span hthin_le)
    have h3 : 1 ≤ Event.N e := by
      rw [hN]
      exact Nat.mul_pos (Nat.mul_pos hspanpos hR1) hSpos
    omega
  have hvolbound : Batch.ThinSlabGen.ThinData.vol j Dd + 1 ≤
      (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) * (3 * Event.N e) :=
    hvol_eq.trans (Nat.mul_le_mul_left _ hcells_le)
  have hprod : (4 * e.width + 9) * (Batch.ThinSlabGen.ThinData.vol j Dd + 1) ≤
      (2129 * (Bb.R + 1)) * ((4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) * (3 * Event.N e)) :=
    Nat.mul_le_mul hfactor hvolbound
  have hRle : Bb.R + 1 ≤ (Bb.R + 1) ^ 2 := by
    calc Bb.R + 1 = (Bb.R + 1) * 1 := by ring
      _ ≤ (Bb.R + 1) * (Bb.R + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Bb.R + 1) ^ 2 := by ring
  have hbill : (2129 * (Bb.R + 1)) * ((4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) * (3 * Event.N e)) ≤
      (2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12)) *
        bill Event.R Event.N 2 e := by
    show (2129 * (Bb.R + 1)) * ((4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) * (3 * Event.N e)) ≤
      (2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12)) *
        ((Event.N e + 1) * (Event.R e + 1) ^ 2)
    have heq : (2129 * (Bb.R + 1)) * ((4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12) * (3 * Event.N e)) =
        (2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12)) * (Event.N e * (Bb.R + 1)) := by
      rw [hN]; ring
    rw [heq]
    apply Nat.mul_le_mul_left
    have hRe : Event.R e = Bb.R := rfl
    rw [hRe]
    exact Nat.mul_le_mul (Nat.le_succ _) hRle
  have hfinal : e.sheet.packetCost + 1 ≤
      (2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12)) * bill Event.R Event.N 2 e :=
    hcost.trans (hprod.trans hbill)
  have hle : e.sheet.packetCost ≤
      (2129 * 3 * (4 * OAI.Computability.IntegerMultiplication.Net.Shuttle.base + 12)) * bill Event.R Event.N 2 e := by omega
  exact hle

#print axioms packetCost_cost
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
