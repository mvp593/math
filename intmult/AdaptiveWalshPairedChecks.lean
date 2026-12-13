/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedReach
import AdaptiveWalshPerDegreeCheckVector

/-! # The repair-check degree bank, in the check order

`(d, l)` in this lane means: `d` is the **prescale exponent**, `l` the **moment degree**.  The row
of `AdaptiveWalshPairedReach` was stated at a bare `(d, l)` pair, so feeding a check index to its
*degree* slot would vary the prescale while pinning the degree — the wrong convention.  The bank's
row at check `i` is

  `(d, l) = (walshScaledScale k i.val, i.val)`,

i.e. **both** vary with the check index.  The prescale exponent is the length of the generated
prescale tally `walshScaleAt (tally (walshPackedRowWidth k)) (tally i.val)` from the degree-tally
enumeration `walshDegreeScales` (`walshPairCheckScale`), and the degree tally is `tally i.val`.

This file gates the bank's *shape and page boundaries*: the per-check rows, the bank in exact check
order, the tally convention, the per-degree marks conformance, and the per-degree seam from the
prepared packet at the explicit per-cell scale.  `walshPairCheckReach_bounded` is still a **family of
commands** (one per check degree) — the single-command bank needs the runtime replication of the
generated setup; see the note at the end of the file.

Nothing here claims conversion, `Ready`, or any fit: the fit/denominator guards stay hypotheses.
-/

open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open scoped BigOperators

/-! ## 1. One check degree's paired row, at `(d, l) = (walshScaledScale k i, i)` -/

/-- **The paired row at check `i`.**  The prescale exponent is `walshScaledScale k i.val`, the
moment degree `i.val`: the ordered map of `walshRowPairOut` over the packet's own address columns. -/
def walshPairCheckRows (a W : ℕ) {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k)) : List Dusk.Pair :=
  (walshRowBank a W width x).map
    (fun col => walshRowPairOut sign (walshScaledScale k i.val) i.val
      (walshAddressDenominator k) col)

theorem walshPairCheckRows_def (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k)) :
    walshPairCheckRows a W width x sign i
      = (walshRowBank a W width x).map
          (fun col => walshRowPairOut sign (walshScaledScale k i.val) i.val
            (walshAddressDenominator k) col) := rfl

/-- **The bank**: the reached paired rows in **exact check order**. -/
def walshPairCheckBank (a W : ℕ) {k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) :
    List (List Dusk.Pair) :=
  List.ofFn (fun i : Fin (walshRepairChecks k) => walshPairCheckRows a W width x sign i)

theorem walshPairCheckBank_def (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    walshPairCheckBank a W width x sign
      = List.ofFn (fun i : Fin (walshRepairChecks k) =>
          walshPairCheckRows a W width x sign i) := rfl

/-- The bank has exactly the actual check count of entries — no padding, no padding lane. -/
theorem walshPairCheckBank_length (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshPairCheckBank a W width x sign).length = walshRepairChecks k := by
  rw [walshPairCheckBank_def, List.length_ofFn]

/-- The bank's `i`-th entry is the `i`-th check degree's row. -/
theorem walshPairCheckBank_get (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k)) :
    (walshPairCheckBank a W width x sign)[i.val]'(by
        rw [walshPairCheckBank_length]; exact i.isLt) =
      walshPairCheckRows a W width x sign i := by
  simp [walshPairCheckBank_def, List.getElem_ofFn]

/-! ## 2. The prescale exponent is the length of the **generated** prescale tally

The runtime data cannot be a `ℕ` pair (`Codec ℕ` does not exist in this lane): the degree counter is
a tally, and the schedule `walshDegreeScales` (built from `Iter.lineup`) supplies each degree's
prescale tally.  Its length is exactly the prescale exponent the row must use. -/

/-- **The convention, verified**: at the actual counters the generated prescale tally of degree `i`
has length `walshScaledScale k i`. -/
theorem walshPairCheckScale (k : ℕ) (i : Fin (walshRepairChecks k)) :
    (walshScaleAt (tally (walshPackedRowWidth k)) (tally i.val)).length =
      walshScaledScale k i.val :=
  walshDegreeScales_length_eq k i

/-- The schedule at the actual counters is the degree list `l ↦ tally l`. -/
theorem walshPairCheckSchedule (k : ℕ) :
    walshDegreeScales (tally (walshPackedRowWidth k)) (tally (walshRepairChecks k)) =
      List.ofFn (fun i : Fin (walshRepairChecks k) =>
        walshScaleAt (tally (walshPackedRowWidth k)) (tally i.val)) :=
  walshDegreeScales_eq k

/-! ## 3. Per check degree: the marks conformance and the seam from the prepared packet -/

/-- **Each check degree's row is the committed emitted row** under exactly the two legs' fit and
denominator guards at that degree — entry for entry, no padding. -/
theorem walshPairCheckRow_marks (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hdenR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ (i : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c)
        (walshScaledScale k i.val) i.val).2.2) :
    ∀ i : Fin (walshRepairChecks k),
      walshPairCheckRows a W width x sign i
        = walshPairedRowMarks a W s width x sign (walshScaledScale k i.val) i.val := by
  intro i
  rw [walshPairCheckRows_def]
  exact walshPairRowMap_marks (k := k) s width x sign (walshScaledScale k i.val) i.val
    (hdenR i) (hfitR i) (hdenI i) (hfitI i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **Each check degree's row, from the prepared packet**, at the explicit per-cell scale of
`walshPairReachTime_le`: one transpose, the charged replication, the map and the packing passes.

This is still one command per check degree: the constants may depend on the degree, and the
single-command bank needs the runtime replication of the generated setup (see the file note). -/
theorem walshPairCheckReach_bounded {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∀ i : Fin (walshRepairChecks k), ∃ C e : ℕ, BoundedTask
      (fun x : Fin (walshShiftCount k) → Data s =>
        4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1)
          + walshPairSeamWork k C e sign (walshScaledScale k i.val) i.val
              (walshAddressDenominator k)
              (walshRowPark sign (walshScaledScale k i.val) i.val)
              (walshRowBank a W width x))
      (fun x => max
        (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x)
          + 4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1))
        ((send (walshRowBank a W width x)).count
          + walshPairSeamWork k C e sign (walshScaledScale k i.val) i.val
              (walshAddressDenominator k)
              (walshRowPark sign (walshScaledScale k i.val) i.val)
              (walshRowBank a W width x)))
      (fun x => send (tally (walshMomentLaneLength a W s),
        walshRowPayload a W (walshShiftCount k) k x))
      (fun x => send (walshPairCheckRows a W width x sign i)) := by
  intro i
  obtain ⟨C, e, h⟩ := walshPairReach_bounded (a := a) (W := W) (N := walshShiftCount k) (k := k)
    s pos width sign (walshScaledScale k i.val) i.val
  exact ⟨C, e, h.conform (fun x => rfl) (fun x => rfl) (fun x => rfl)
    (fun x => by rw [walshPairCheckRows_def])⟩

/-! ## 4. Axiom audit -/

#print axioms walshPairCheckRows
#print axioms walshPairCheckRows_def
#print axioms walshPairCheckBank
#print axioms walshPairCheckBank_def
#print axioms walshPairCheckBank_length
#print axioms walshPairCheckBank_get
#print axioms walshPairCheckScale
#print axioms walshPairCheckSchedule
#print axioms walshPairCheckRow_marks
#print axioms walshPairCheckReach_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
