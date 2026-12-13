/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentTerminal
import AdaptiveWalshMomentConversion
import AdaptiveWalshPerDegreeCompensate

/-! # One actual converted ordinal at a fixed addressed frequency

`AdaptiveWalshMomentConversion.walshMomentBank_convert` identifies the check
vector the Hermite solver needs — for a fixed frequency address `addr`,
`(repairCheck ρ s *ᵥ fun j => walshCheckSample x j addr) i` — with the converted
moment bank.  That statement lives in the abstract bank language `Bank A h n`,
where the second index is an `Addr A h`.  The physical conversion operates on
lane arrays (`Data s`), and the packet stores lane ordinals.  This file closes
the *index* gap for the smallest actual instance of the packet ABI: which stored
ordinal of a converted row is the component at a given addressed frequency.

## The lane ordinal is the frequency ordinal

The pinned layouter already decodes it: `(coords a W).coord s z` is the address
of the stored lane ordinal `z` (`KernelScaleLayout.coord`, i.e.
`address a h ((z / s.suff) % 2^width)`), and `KernelScaleLayout.rank` of it is
exactly the address ordinal `(z / s.suff) % 2^width`
(`walshLaneAddress_rank`).  This is a layout decode, **not** a positional read of
a shift bank and not an injection of a `Fin` into a bank row.

## The smallest actual instance

`shapeOne w = ⟨level := 1, pref := 1, suff := 1, w⟩` is an actual `Shape` of the
packet ABI: one lane of exactly four records, one Walsh axis (`a = 0`,
`A = a + 1 = 1`), no prefix or suffix spectator (`laneCount_shapeOne`).  At this
shape the conversion chain is the single axis `[0]`, its child is terminal
(`descend 1 W 0 (shapeOne w)` has level `0`), and the physical base pass is
literally `PhysicalWalshBase.transform` of the four records
(`applyAxes_shapeOne_apply`).

For such a shape the two halves of the seam are proved:

* **The ideal side, exactly.**  `idealChain_ordinal`: the ideal axis chain of
  the conversion at the stored ordinal `n` *is* the paired-kernel row at the
  frequency `walshLaneAddress 0 W (shapeOne w) n`, i.e. the finite sum
  `∑ addr, walshMatrix 1 1 (coord n) addr * v (rank addr)`.  The kernel bridge is
  `FlatWalshKernel.packed_entry` plus `pairEntry_bits_walshMatrix`.
* **The physical side, with its exact error.**  `applyAxes_shapeOne_error`: the
  actual converted record at that ordinal is within `2 / 2 ^ p` of the signed
  moment of the decoded records at that frequency — the single rounding charge of
  `PhysicalWalshBase.entry_error`, no envelope and no `atWidth` norm.

## The degree index and the compensated fraction

* `walshMomentCheck_eq` restates `walshMomentBank_convert` as the statement the
  correction consumes: at a fixed frequency, for **every** degree
  `l : Fin s`, the converted read is `∑ j, ρ j ^ l * walshCheckSample x j addr`.
  The degree index `l` is the check/degree counter, and `addr` is the frequency;
  neither is a shift position.
* `walshOrdinal_compensated` applies the exact per-degree compensation of
  `AdaptiveWalshPerDegreeCompensate` to the *converted* record at that ordinal:
  the fraction decoded at `2 ^ (fractionBits k - d)` is exactly `2 ^ d` times the
  converted record's live value.  So the pair (precise `2 / 2 ^ p` distance to
  the ideal moment, exact `2 ^ d` compensation) is available at one identified
  ordinal, at every degree.

## What is not claimed

* Only **one** axis (`a = 0`) and no spectator prefix/suffix.  The composition of
  the axis chain over several axes into a single tensor kernel is *not* proved
  here; `idealChain` for a longer axis list is only handled by the existing
  norm-level deviation theorems, not by this per-ordinal identity.
* No readiness, no repair accuracy, no margin, and no identification of a
  degree row with a shift-bank row.  The degree index is a check counter; the
  bank of `AdaptiveWalshLiveSampleBank` is indexed by the shift count and is
  *not* used here.
* `AdaptiveWalshPerDegreeCompensate`'s bounded decoding primitive takes the
  scale word as an input; nothing here claims the decoder generates the live
  scale word on its own.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshBase
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.KernelScaleLayout
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.LinearAlgebra.FiniteFourier
open private asRecord from AdaptiveWalshMomentPacket
open scoped BigOperators

/-! ## The layout decode: stored ordinal to frequency address -/

/-- The frequency address of a stored lane ordinal, read off the pinned layouter
`coords a W`. -/
def walshLaneAddress (a W : ℕ) (s : Shape) (z : ℕ) : Addr (a+1) ((coords a W).h s) :=
  (coords a W).coord s z

/-- The decoder is the layout's own: `address` of the address ordinal
`(z / suff) % 2 ^ width`. -/
theorem walshLaneAddress_def (a W : ℕ) (s : Shape) (z : ℕ) :
    walshLaneAddress a W s z =
      KernelScaleLayout.coord a ((coords a W).h s) (s.suff) z := rfl

/-- **Which frequency a stored ordinal belongs to.**  The `rank` of the decoded
address is exactly the address ordinal of the lane, so an ordinal is never
mistaken for a bank row: it decodes to one frequency, once the prefix and the
suffix spectator are fixed. -/
theorem walshLaneAddress_rank (a W : ℕ) (s : Shape) (z : ℕ) :
    KernelScaleLayout.rank (walshLaneAddress a W s z) =
      ⟨(z / s.suff) % 2^((a+1)*(2*((coords a W).h s))),
        Nat.mod_lt _ (by positivity)⟩ := by
  have h := KernelScaleLayout.rank_address (a := a) (h := (coords a W).h s)
    (n := ⟨(z / s.suff) % 2^((a+1)*(2*((coords a W).h s))), Nat.mod_lt _ (by positivity)⟩)
  simpa only [walshLaneAddress_def, KernelScaleLayout.coord] using h

/-! ## The smallest actual instance: one axis, no spectators -/

/-- An actual packet shape: level one, a single prefix record, no suffix
spectator.  Its lane has exactly four records, so the whole lane *is* the active
address field of the single axis. -/
def shapeOne (w : ℕ) : Shape := ⟨1, 1, 1, w, by norm_num, by norm_num⟩

@[simp] theorem shapeOne_level (w : ℕ) : (shapeOne w).level = 1 := rfl
@[simp] theorem shapeOne_pref (w : ℕ) : (shapeOne w).pref = 1 := rfl
@[simp] theorem shapeOne_suff (w : ℕ) : (shapeOne w).suff = 1 := rfl
@[simp] theorem shapeOne_w (w : ℕ) : (shapeOne w).w = w := rfl

/-- At this shape the layouter has one address column. -/
@[simp] theorem coords_h_shapeOne (W w : ℕ) : (coords 0 W).h (shapeOne w) = 1 := rfl

/-- The lane of the one-axis shape has exactly four records. -/
theorem laneCount_shapeOne {W w : ℕ} (hw : 0 < W) : laneCount 0 W (shapeOne w) = 4 := by
  have h1 : PhysicalWalshNode.groups W (shapeOne w) = 1 := by
    rw [PhysicalWalshNode.groups, shapeOne_pref]
    rcases Nat.lt_or_ge 1 W with hW | hW
    · rw [Nat.div_eq_of_lt (a := 1) (b := W) hW, Nat.max_eq_left (by norm_num)]
    · have hW1 : W = 1 := by omega
      subst hW1
      norm_num
  have h3 : PhysicalWalshNode.inner 1 (shapeOne w) = 4 := by
    rw [PhysicalWalshNode.inner, shapeOne_level, shapeOne_suff, PhysicalWalshNode.grow]
    show 2 ^ (2 * 1 ^ (1 - 1)) * 1 = 4
    decide
  rw [laneCount, h1, h3]

/-- The decoded frequency of the stored ordinal `z` is the single letter
`address 0 1 (z % 4)`. -/
theorem walshLaneAddress_shapeOne (W w : ℕ) (z : ℕ) :
    walshLaneAddress 0 W (shapeOne w) z = KernelScaleLayout.address 0 1 (z % 4) := by
  have e : z / (shapeOne w).suff % 2^((0+1)*(2*((coords 0 W).h (shapeOne w)))) = z % 4 := by
    rw [shapeOne_suff, coords_h_shapeOne]
    norm_num
  rw [walshLaneAddress_def, KernelScaleLayout.coord, e]
  rfl

/-! ## The kernel bridge -/

/-- The two-bit letter sign of the physical coefficient and of the layout
address agree, so the normalized factors agree. -/
theorem walshPairSign_bits_address (a b : Fin 4) :
    walshPairSign (bits a) (bits b) =
      walshPairSign ((KernelScaleLayout.address 0 1 a.val) 0 0)
        ((KernelScaleLayout.address 0 1 b.val) 0 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- The pinned paired kernel at a one-letter address is the physical four-point
coefficient. -/
theorem pairEntry_bits_walshMatrix (a b : Fin 4) :
    pairEntry (bits a) (bits b) =
      walshMatrix 1 1 (KernelScaleLayout.address 0 1 a.val)
        (KernelScaleLayout.address 0 1 b.val) := by
  rw [walshMatrix_eq_prod]
  simp only [Fin.prod_univ_one]
  rw [pairEntry_eq_half_mul, pairEntry_eq_half_mul, walshPairSign_bits_address]

/-- The flat four-point kernel entry is the paired kernel row at the decoded
address: `FlatWalshKernel.packed_entry` read through `rank_address`. -/
theorem flatWalsh_eq_walshMatrix (a b : Fin 4) :
    BoxFin.flatWalsh (Finset.univ : Finset (Fin 2)) a b =
      ((walshMatrix 1 1 (KernelScaleLayout.address 0 1 a.val)
        (KernelScaleLayout.address 0 1 b.val) : ℚ) : ℂ) := by
  rw [walshMatrix_eq_prod]
  have h := FlatWalshKernel.packed_entry (a := 0) (h := 1)
    (KernelScaleLayout.address 0 1 a.val) (KernelScaleLayout.address 0 1 b.val)
  rw [KernelScaleLayout.rank_address, KernelScaleLayout.rank_address] at h
  exact h.symm

/-! ## The ideal chain at the stored ordinal -/

/-- The child of the single axis has width exponent two. -/
@[simp] theorem descend_shapeOne_grow (W w : ℕ) :
    PhysicalWalshNode.grow 1 (descend 1 W 0 (shapeOne w)).level = 2 := by
  simp [PhysicalWalshNode.grow, descend, shapeOne]

/-- The child of the single axis has no suffix spectator. -/
@[simp] theorem descend_shapeOne_suff (W w : ℕ) :
    (descend 1 W 0 (shapeOne w)).suff = 1 := by
  simp [descend, shapeOne, PhysicalWalshNode.grow]

/-- **The ideal conversion at a stored ordinal is the signed moment at its
frequency.**  The single-axis ideal chain evaluated at the lane ordinal `n` is
the paired-kernel row of the frequency `walshLaneAddress 0 W (shapeOne w) n`
applied to the lane. -/
theorem idealChain_ordinal (W w : ℕ) (v : IdealRow) (n : Fin 4) :
    idealChain (a := 0) (W := W) (shapeOne w) [0] v n.val =
      ∑ addr : Addr 1 1,
        ((walshMatrix 1 1 (walshLaneAddress 0 W (shapeOne w) n.val) addr : ℚ) : ℂ) *
          v (KernelScaleLayout.rank addr) := by
  have hone : idealChain (a := 0) (W := W) (shapeOne w) [0] v n.val =
      ∑ i : Fin 4, BoxFin.flatWalsh (Finset.univ : Finset (Fin 2)) n i * v i.val := by
    have hshape : FlatWalshNode.activeRow
        (PhysicalWalshNode.grow 1 (descend 1 W 0 (shapeOne w)).level)
        (descend 1 W 0 (shapeOne w)).suff v n.val =
        FlatWalshNode.activeRow 2 1 v n.val := rfl
    rw [show idealChain (a := 0) (W := W) (shapeOne w) [0] v n.val =
      FlatWalshNode.activeRow (PhysicalWalshNode.grow 1 (descend 1 W 0 (shapeOne w)).level)
        (descend 1 W 0 (shapeOne w)).suff v n.val from rfl, hshape]
    have hpt := FlatWalshNode.activeRow_at 2 1 (by norm_num) v 0 ⟨0, by norm_num⟩ n
    simpa using hpt
  rw [hone, walshLaneAddress_shapeOne, Nat.mod_eq_of_lt n.isLt,
    ← Equiv.sum_comp (KernelScaleLayout.addressEquiv 0 1)
      (fun addr : Addr 1 1 =>
        ((walshMatrix 1 1 (KernelScaleLayout.address 0 1 n.val) addr : ℚ) : ℂ) *
          v (KernelScaleLayout.rank addr))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show KernelScaleLayout.addressEquiv 0 1 i = KernelScaleLayout.address 0 1 i.val
      from rfl,
    KernelScaleLayout.rank_address, ← flatWalsh_eq_walshMatrix n i]

/-! ## The physical chain at the stored ordinal -/

/-- The one-axis conversion chain at this shape is the terminal base pass. -/
theorem applyAxes_shapeOne_apply {W w : ℕ} (hw : 0 < W) (parent : Plan 1 W W)
    (y : Data (shapeOne w)) :
    Reached.applyAxes hw parent (shapeOne w) [0] y =
      base (descend 1 W 0 (shapeOne w)) y := by
  rw [show Reached.applyAxes hw parent (shapeOne w) [0] y =
    run hw parent (descend 1 W 0 (shapeOne w)) y from rfl,
    PhysicalWalshNode.run_base hw parent _ rfl]

/-- The base pass reads the four records of the lane at their own ordinals and
writes the transform at the slot of the ordinal. -/
theorem base_shapeOne_apply {W w : ℕ} (y : Data (shapeOne w)) (n : ℕ) :
    base (descend 1 W 0 (shapeOne w)) y n =
      PhysicalWalshBase.transform (fun j : Fin 4 => y (n/4*4 + j.val))
        ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  show PhysicalWalshBase.transform
    (fun b : Fin 4 => y ((n/1/4*4 + b.val)*1 + n%1)) ⟨n/1 % 4, _⟩ = _
  simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]

/-- **The converted record at a stored ordinal is the signed moment at its
frequency, up to one rounding charge.**  The single physical base pass at the
lane ordinal `n` is within `2 / 2 ^ p` of the paired-kernel row of the frequency
`walshLaneAddress 0 W (shapeOne w) n` applied to the decoded records. -/
theorem applyAxes_shapeOne_error {W w p : ℕ} (hw : 0 < W) (parent : Plan 1 W W)
    (y : Data (shapeOne w)) (n : Fin 4) {M : ℝ}
    (hM : ∀ i : Fin 4, ‖Grid.meaning p w (y i.val)‖ ≤ M)
    (room : 2 * M * (2 : ℝ)^p < (2 : ℝ)^w) :
    ‖Grid.meaning p w (Reached.applyAxes hw parent (shapeOne w) [0] y n.val) -
      ∑ addr : Addr 1 1,
        ((walshMatrix 1 1 (walshLaneAddress 0 W (shapeOne w) n.val) addr : ℚ) : ℂ) *
          Grid.meaning p w (y (KernelScaleLayout.rank addr))‖ ≤ 2 / (2 : ℝ)^p := by
  have hfit : PhysicalWalshBase.FitsGroup (fun j : Fin 4 => y j.val) :=
    fitsGroup_of_meaning_le _ M (fun j => hM j) room
  have hentry := PhysicalWalshBase.entry_error p (fun j : Fin 4 => y j.val) hfit n
  have hbase : Reached.applyAxes hw parent (shapeOne w) [0] y n.val =
      PhysicalWalshBase.transform (fun j : Fin 4 => y j.val) n := by
    rw [applyAxes_shapeOne_apply, base_shapeOne_apply]
    simp only [Nat.mod_eq_of_lt n.isLt, show n.val / 4 * 4 = 0 from by omega, Nat.zero_add]
  have hsum : (∑ addr : Addr 1 1,
        ((walshMatrix 1 1 (walshLaneAddress 0 W (shapeOne w) n.val) addr : ℚ) : ℂ) *
          Grid.meaning p w (y (KernelScaleLayout.rank addr))) =
      ∑ i : Fin 4, ((pairEntry (bits n) (bits i) : ℚ) : ℂ) *
        Grid.meaning p w (y i.val) := by
    rw [walshLaneAddress_shapeOne, Nat.mod_eq_of_lt n.isLt,
      ← Equiv.sum_comp (KernelScaleLayout.addressEquiv 0 1)
        (fun addr : Addr 1 1 =>
          ((walshMatrix 1 1 (KernelScaleLayout.address 0 1 n.val) addr : ℚ) : ℂ) *
            Grid.meaning p w (y (KernelScaleLayout.rank addr)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show KernelScaleLayout.addressEquiv 0 1 i = KernelScaleLayout.address 0 1 i.val
        from rfl,
      KernelScaleLayout.rank_address, pairEntry_bits_walshMatrix]
  have hentry' : ‖Grid.meaning p w (PhysicalWalshBase.transform (fun j : Fin 4 => y j.val) n) -
      ∑ i : Fin 4, ((pairEntry (bits n) (bits i) : ℚ) : ℂ) * Grid.meaning p w (y i.val)‖ ≤
      2 / (2 : ℝ)^p := by
    simpa using hentry
  rw [hbase, hsum]
  exact hentry'

/-! ## The degree index at one frequency -/

/-- **The check vector the correction consumes, at one frequency.**  For every
degree `l : Fin s` the converted moment bank reads
`∑ j, ρ j ^ l * walshCheckSample x j addr`: the degree is a check counter and
`addr` is the frequency; no shift-bank position is involved. -/
theorem walshMomentCheck_eq {A h R s : ℕ} (ρ : Fin R → ℚ) (x : Bank A h R)
    (l : Fin s) (addr : Addr A h) :
    (walshConversionPlan A s).applyAt h (walshMomentBank s ρ x) l addr =
      ∑ j : Fin R, ρ j ^ l.val * walshCheckSample x j addr := by
  rw [walshMomentBank_convert]
  simp only [repairCheck, Matrix.mulVec, dotProduct]

/-! ## The compensated fraction at the converted ordinal -/

/-- **The compensated actual fraction of the converted ordinal.**  Decoding the
converted record at the stored ordinal `n` over the shortened per-degree
denominator `2 ^ (fractionBits k - d)` gives exactly `2 ^ d` times the converted
record's live value, at every degree `l`. -/
theorem walshOrdinal_compensated {k : ℕ} (l : Fin (walshRepairChecks k))
    (hd : walshScaledScale k l.val ≤ fractionBits k) (x : Record k) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark x).1) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l.val * (FixedPoint.value k x).re :=
  walshCompensatedSampleRecord_re hd x

/-- The compensated reading of a converted packet record: the same statement at
the word the conversion actually stores, for every stored ordinal. -/
theorem walshConvertedPacketRecord_compensated {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hd : walshScaledScale k l.val ≤ fractionBits k) (c : ℕ) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l.val *
        (Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).re :=
  walshCompensatedPacketRecord_re s width x l hd c

/-! ## The seam in one statement -/

/-- **One identified ordinal, its spectral moment and its compensated actual
fraction.**  At the one-axis, spectator-free shape, and for every degree row
`y l` of the emitted moment packet and every stored ordinal `n`:

* the actual converted record at ordinal `n` is within `2 / 2 ^ p` of the signed
  moment of the decoded records at the fixed frequency
  `walshLaneAddress 0 W (shapeOne w) n`, and
* the per-degree compensated fraction of that same converted record is exactly
  `2 ^ d` times its live value.

Both read the ordinal the packet actually stores; the frequency is the layout's
own decode of that ordinal. -/
theorem walshOrdinal_seam {W k : ℕ} (hw : 0 < W) (parent : Plan 1 W W)
    (y : Fin (walshRepairChecks k) →
      Data (shapeOne (FixedPoint.componentBits k))) {M : ℝ}
    (hM : ∀ l : Fin (walshRepairChecks k), ∀ i : Fin 4,
      ‖Grid.meaning (FixedPoint.fractionBits k) (FixedPoint.componentBits k)
        ((y l) i.val)‖ ≤ M)
    (room : 2 * M * (2 : ℝ)^(FixedPoint.fractionBits k) <
      (2 : ℝ)^(FixedPoint.componentBits k))
    (n : Fin 4) (l : Fin (walshRepairChecks k))
    (hd : walshScaledScale k l.val ≤ fractionBits k) :
    ‖Grid.meaning (FixedPoint.fractionBits k) (FixedPoint.componentBits k)
        (Reached.applyAxes hw parent (shapeOne (FixedPoint.componentBits k)) [0] (y l) n.val) -
      ∑ addr : Addr 1 1,
        ((walshMatrix 1 1 (walshLaneAddress 0 W (shapeOne (FixedPoint.componentBits k)) n.val)
          addr : ℚ) : ℂ) *
          Grid.meaning (FixedPoint.fractionBits k) (FixedPoint.componentBits k)
            ((y l) (KernelScaleLayout.rank addr))‖ ≤ 2 / (2 : ℝ)^(FixedPoint.fractionBits k) ∧
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (Reached.applyAxes hw parent (shapeOne (FixedPoint.componentBits k))
            [0] (y l) n.val)).1) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l.val *
        (FixedPoint.value k (Reached.applyAxes hw parent
          (shapeOne (FixedPoint.componentBits k)) [0] (y l) n.val)).re :=
  ⟨applyAxes_shapeOne_error hw parent (y l) n (fun i => hM l i) room,
    walshOrdinal_compensated l hd _⟩

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshLaneAddress_rank
#print axioms AdaptiveTape.laneCount_shapeOne
#print axioms AdaptiveTape.walshLaneAddress_shapeOne
#print axioms AdaptiveTape.walshPairSign_bits_address
#print axioms AdaptiveTape.pairEntry_bits_walshMatrix
#print axioms AdaptiveTape.flatWalsh_eq_walshMatrix
#print axioms AdaptiveTape.descend_shapeOne_grow
#print axioms AdaptiveTape.descend_shapeOne_suff
#print axioms AdaptiveTape.idealChain_ordinal
#print axioms AdaptiveTape.applyAxes_shapeOne_apply
#print axioms AdaptiveTape.base_shapeOne_apply
#print axioms AdaptiveTape.applyAxes_shapeOne_error
#print axioms AdaptiveTape.walshMomentCheck_eq
#print axioms AdaptiveTape.walshOrdinal_compensated
#print axioms AdaptiveTape.walshConvertedPacketRecord_compensated
#print axioms AdaptiveTape.walshOrdinal_seam
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
