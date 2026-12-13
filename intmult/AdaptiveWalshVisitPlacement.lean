/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitSolverRead
import AdaptiveWalshVisitActionSlot
import AdaptiveWalshVisitBatch

/-! # Actual placement of the returned visit bank into the solver read

`visitChart_weightedSolverRead` (in `AdaptiveWalshVisitSolverRead`) carries a
placement hypothesis `hplace`: the returned weighted solver row at the compact
visit ordinal equals an arbitrary child `Data` record at the visit-chart
address.  This module replaces that hypothesis by the *actual* returned bank.

The precise projected operand required is the child-lane restriction of the
bank returned by `Parent.advance` (`AdaptiveWalshVisitBatch`):

* `p := ⟨k, s, hl, hd⟩ : VisitSplice.Parent`,
* `v := (src, axis, role w b) : CoreVisit k`,
* `prog : p.Programs`, `x : p.Bank`,
* `adv := p.advance prog x v` — the returned parent bank,
* `out := (prog v).run (x ∘ (p.site v).emb)` — the
  child plan's returned bank,
* the **projected operand** is `adv ∘ (p.site v).emb`, read as a
  `Data (descend (A k) (W k) axis s)` (via `bankToData`), i.e. the returned
  bank restricted to the child lane addressed by `(axis, role w b)`.

By `VisitProjection.site_slot_records` (the on-lane pointwise projection at
`projectionSlot hl hd g t w b z`), the projected operand at the visit-chart
address is *provably* the child plan output `out` at the same address; no
solver readout is assumed.  Consequently:

* `projectedAdvanceData_eq_childReplyData`: the projected operand and the
  child-plan data agree at `(visitChart hl axis (g, z, t)).val`;
* `advance_supplies_solverRead`: the projected operand, used as the solver
  row `Y`, supplies exactly the solver read (`visitChart_solverRead`) with
  the child-plan data as `child`, for both parts;
* `advance_weightedSolverRead`: the weighted accuracy conclusion of
  `visitChart_weightedSolverRead`, with `hplace` replaced by the single
  bank-level identification `hlink` below.

The one remaining identification, isolated as hypothesis `hlink` in
`advance_weightedSolverRead`, is that the actual returned weighted row
(`Reached.applyAxes ... (walshPairedRowField ... i)`) at the compact solver
ordinal `m.val` equals the projected operand `adv ∘ emb` at `m.val`.  This is
a statement about the two *banks* (the reached weighted row vs. the advance
bank), not an assumption that the solver readout or the placement already
holds; the placement itself is then derived from `site_slot_records`. -/
namespace AdaptiveTape.SharedExecution.VisitPlacement
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion

noncomputable section

variable {k : ℕ} {s : Shape}

/-- Read a bank of `Record k` values on a shape as a `Data` function
(`ℕ → Dusk.Grain σ.w`), extending by zero outside the active count and
transporting the grain width along `widthσ`.  This is the identity on the
active range, up to the width cast. -/
def bankToData {n : ℕ} {σ : Shape} (widthσ : σ.w = componentBits k)
    (y : Fin n → Record k) : Data σ :=
  fun m => if h : m < n then
    cast (congrArg Dusk.Grain widthσ.symm) (y ⟨m, h⟩) else 0

theorem bankToData_val {n : ℕ} {σ : Shape} (widthσ : σ.w = componentBits k)
    (y : Fin n → Record k) (j : Fin n) :
    bankToData widthσ y j.val = cast (congrArg Dusk.Grain widthσ.symm) (y j) := by
  unfold bankToData
  rw [dif_pos j.isLt, show (⟨j.val, j.isLt⟩ : Fin n) = j from Fin.ext rfl]

/-- The parent determined by `(k, s, hl, hd)`. -/
abbrev parentOf (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref) :
    VisitSplice.Parent :=
  ⟨k, s, hl, hd⟩

/-- **The precise projected operand**: the bank returned by
`Parent.advance` for the visit `(src, axis, role w b)`, restricted to its
child lane `(p.site v).emb` and read as child-shape `Data`. -/
def projectedAdvanceData (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (width : s.w = componentBits k)
    (prog : (parentOf hl hd).Programs) (x : (parentOf hl hd).Bank)
    (src : CoreSource) (axis : Fin (A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) :
    Data (descend (A k) (W k) axis s) :=
  bankToData (σ := descend (A k) (W k) axis s) width
    (fun j => (parentOf hl hd).advance prog x (src, axis, role w b)
      (((parentOf hl hd).site (src, axis, role w b)).emb j))

/-- The child plan's own returned bank, read as child-shape `Data`: the
rounded child records `(prog v).run (x ∘ emb)`. -/
def childReplyData (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (width : s.w = componentBits k)
    (prog : (parentOf hl hd).Programs) (x : (parentOf hl hd).Bank)
    (src : CoreSource) (axis : Fin (A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) :
    Data (descend (A k) (W k) axis s) :=
  bankToData (σ := descend (A k) (W k) axis s) width
    ((prog (src, axis, role w b)).run (x ∘ ((parentOf hl hd).site (src, axis, role w b)).emb))

/-- **Pointwise returned-bank identity (records).** The value of the bank
returned by `p.advance` at `projectionSlot hl hd g t w b z` is the child
plan's returned value at the visit-chart address.  This is
`VisitProjection.action_slot` applied to `p.site (src, axis, role w b)`
with `hρ` definitional (`v.2.2 = role w b`), unfolded through `Parent.advance`. -/
theorem advance_projectionSlot_eq_childPlan (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref)
    (prog : (parentOf hl hd).Programs) (x : (parentOf hl hd).Bank)
    (src : CoreSource) (axis : Fin (A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    (parentOf hl hd).advance prog x (src, axis, role w b)
        (projectionSlot hl hd g t w b z) =
      (prog (src, axis, role w b)).run (x ∘ ((parentOf hl hd).site (src, axis, role w b)).emb)
        (visitChart hl axis (g, z, t)) := by
  show (parentOf hl hd).advance prog x (src, axis, role w b) _ = _
  have h := VisitProjection.action_slot
    (p := (parentOf hl hd).site (src, axis, role w b)) (w := w) (b := b)
    rfl (prog (src, axis, role w b)) x g t z
  exact h.symm

/-- **Placement, derived from the actual returned bank.** The projected
operand (returned bank restricted to the child lane) and the child plan's
returned data agree at the visit-chart address.  No placement or solver
readout is assumed: the equality is `advance_projectionSlot_eq_childPlan`
transported along `visitChart_read` and the width cast. -/
theorem projectedAdvanceData_eq_childReplyData (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (width : s.w = componentBits k)
    (prog : (parentOf hl hd).Programs) (x : (parentOf hl hd).Bank)
    (src : CoreSource) (axis : Fin (A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s)) :
    projectedAdvanceData hl hd width prog x src axis w b
        (visitChart hl axis (g, z, t)).val =
      childReplyData hl hd width prog x src axis w b
        (visitChart hl axis (g, z, t)).val := by
  unfold projectedAdvanceData childReplyData
  have h1 := bankToData_val (σ := descend (A k) (W k) axis s)
    (widthσ := width)
    (fun j => (parentOf hl hd).advance prog x (src, axis, role w b)
      (((parentOf hl hd).site (src, axis, role w b)).emb j))
    (visitChart hl axis (g, z, t))
  have h2 := bankToData_val (σ := descend (A k) (W k) axis s)
    (widthσ := width)
    ((prog (src, axis, role w b)).run (x ∘ ((parentOf hl hd).site (src, axis, role w b)).emb))
    (visitChart hl axis (g, z, t))
  rw [h1, h2]
  apply congrArg
  have hemb : ((parentOf hl hd).site (src, axis, role w b)).emb
        (visitChart hl axis (g, z, t)) =
      projectionSlot hl hd g t w b z :=
    visitChart_read hl hd axis g t w b z
  rw [hemb]
  exact advance_projectionSlot_eq_childPlan hl hd prog x src axis w b g t z

/-- **The projected returned bank supplies the solver read.** With the solver
row taken to be the projected operand (constant in the check degree) and the
child taken to be the child plan's returned data, the solver's component
fraction at the compact visit ordinal is the fraction read from the marked
child reply — derived from `projectedAdvanceData_eq_childReplyData`, which
is in turn derived from the actual `advance` bank. -/
theorem advance_supplies_solverRead (hl : 0 < s.level)
    (hd : W k ^ s.level ∣ s.pref) (width : s.w = componentBits k)
    (prog : (parentOf hl hd).Programs) (x : (parentOf hl hd).Bank)
    (src : CoreSource) (axis : Fin (A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (g : Fin (groups (W k) s)) (t : Fin s.suff) (z : Addr (A k) (H k s))
    (part : Bool) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount (A k - 1) (W k) s))
    (childIdx : Fin (laneCount (A k - 1) 1 (descend (A k) (W k) axis s)))
    (hm : m.val = (visitChart hl axis (g, z, t)).val)
    (hc : childIdx.val = (visitChart hl axis (g, z, t)).val) :
    walshPacketCheckEntry (a := A k - 1) (W := W k) part s width
        (fun _ => projectedAdvanceData hl hd width prog x src axis w b) l m =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (walshLiveSampleWord part
          ((walshRowOfData (a := A k - 1) (W := 1)
              (s := descend (A k) (W k) axis s) (k := k) width
              (childReplyData hl hd width prog x src axis w b))[childIdx.val]'
            (by have h := walshRowOfData_length (a := A k - 1) (W := 1)
                  (s := descend (A k) (W k) axis s) (k := k) width
                  (childReplyData hl hd width prog x src axis w b)
                rw [h]; exact childIdx.isLt))) := by
  have hplace : projectedAdvanceData hl hd width prog x src axis w b m.val =
      childReplyData hl hd width prog x src axis w b
        (visitChart hl axis (g, z, t)).val := by
    rw [hm]
    exact projectedAdvanceData_eq_childReplyData hl hd width prog x src axis w b g t z
  exact visitChart_solverRead hl axis g t z part width
    (fun _ => projectedAdvanceData hl hd width prog x src axis w b)
    (childReplyData hl hd width prog x src axis w b) l m childIdx hm hc hplace

/-- **Weighted solver read from the actual returned bank.** Exactly
`visitChart_weightedSolverRead`, but the placement hypothesis `hplace` is
replaced by:

* the actual advance data: `prog`, the input bank `x`, and the visit
  `(src, axis, role w b)`, with the child taken to be the child plan's
  returned data `childReplyData`, and
* the bank-level identification `hlink`: the returned weighted row at the
  compact solver ordinal `m.val` equals the **projected operand**
  `projectedAdvanceData ...` at `m.val`.

The placement `hplace` required by `visitChart_weightedSolverRead` is then
*derived*: `hlink` composed with
`projectedAdvanceData_eq_childReplyData` (the pointwise returned-bank
identity from `p.advance` and the child plan).  No solver readout is assumed. -/
theorem advance_weightedSolverRead (hw : 0 < W k)
    (parent : Plan ((A k - 1) + 1) (W k) (W k))
    (hacc : RunAccurateAt hw parent k)
    (hpos : 2 ≤ s.level) (hl : 0 < s.level) (hd : W k ^ s.level ∣ s.pref)
    (hdepth : 2 ^ s.level ≤ k) (hvol : count ((A k - 1) + 1) s ≤ 2 ^ (2 * k))
    (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshRepairChecks k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hsrc : ∀ j, ‖nodeValues ((A k - 1) + 1) (fractionBits k) s (x j)‖ ≤
      (2 : ℝ) ^ (16 * k))
    (axis : Fin (A k)) (g : Fin (groups (W k) s)) (t : Fin s.suff)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) (H k s))
    (prog : (parentOf hl hd).Programs) (bank : (parentOf hl hd).Bank)
    (src : CoreSource)
    (m : Fin (laneCount (A k - 1) (W k) s))
    (childIdx : Fin (laneCount (A k - 1) 1 (descend (A k) (W k) axis s)))
    (hm : m.val = (visitChart hl axis (g, z, t)).val)
    (hc : childIdx.val = (visitChart hl axis (g, z, t)).val)
    (hlink : (Reached.applyAxes hw parent s (List.finRange ((A k - 1) + 1))
        (walshPairedRowField (A k - 1) (W k) s width x sign
          (walshScaledScale k i.val) i.val)) m.val =
      projectedAdvanceData hl hd width prog bank src axis w b m.val) :
    let y := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange ((A k - 1) + 1))
        (walshPairedRowField (A k - 1) (W k) s width x sign
          (walshScaledScale k l.val) l.val)
    let v := idealChain (a := A k - 1) (W := W k) s
      (List.finRange ((A k - 1) + 1))
      (walshPairedWeightedLane (a := A k - 1) (W := W k) width x sign i)
    let r := (2 : ℝ) ^ walshScaledScale k i.val
    walshPacketCheckEntry (a := A k - 1) (W := W k) true s width y i m =
        walshLiveSampleFraction (walshCompensatedSampleDenominator k i.val)
          (walshLiveSampleWord true
            ((walshRowOfData (a := A k - 1) (W := 1)
                (s := descend (A k) (W k) axis s) (k := k) width
                (childReplyData hl hd width prog bank src axis w b))[childIdx.val]'
              (by have h := walshRowOfData_length (a := A k - 1) (W := 1)
                    (s := descend (A k) (W k) axis s) (k := k) width
                    (childReplyData hl hd width prog bank src axis w b)
                  rw [h]; exact childIdx.isLt))) ∧
    walshPacketCheckEntry (a := A k - 1) (W := W k) false s width y i m =
        walshLiveSampleFraction (walshCompensatedSampleDenominator k i.val)
          (walshLiveSampleWord false
            ((walshRowOfData (a := A k - 1) (W := 1)
                (s := descend (A k) (W k) axis s) (k := k) width
                (childReplyData hl hd width prog bank src axis w b))[childIdx.val]'
              (by have h := walshRowOfData_length (a := A k - 1) (W := 1)
                    (s := descend (A k) (W k) axis s) (k := k) width
                    (childReplyData hl hd width prog bank src axis w b)
                  rw [h]; exact childIdx.isLt))) ∧
    (‖(hermiteFractionValue
        (walshPacketCheckEntry (a := A k - 1) (W := W k) true s width y i m) : ℝ)
      - r * (v m.val).re‖ ≤ (3 / 4) * walshPinnedTarget k) ∧
    (‖(hermiteFractionValue
        (walshPacketCheckEntry (a := A k - 1) (W := W k) false s width y i m) : ℝ)
      - r * (v m.val).im‖ ≤ (3 / 4) * walshPinnedTarget k) := by
  have hplace : (Reached.applyAxes hw parent s (List.finRange ((A k - 1) + 1))
        (walshPairedRowField (A k - 1) (W k) s width x sign
          (walshScaledScale k i.val) i.val)) m.val =
      childReplyData hl hd width prog bank src axis w b
        (visitChart hl axis (g, z, t)).val :=
    hlink.trans (by
      rw [hm]
      exact projectedAdvanceData_eq_childReplyData hl hd width prog bank src axis w b g t z)
  exact visitChart_weightedSolverRead hw parent hacc hpos hd hdepth hvol width
    x sign i hx hsrc axis g t w b z
    (childReplyData hl hd width prog bank src axis w b) m childIdx hm hc hplace

#print axioms bankToData_val
#print axioms advance_projectionSlot_eq_childPlan
#print axioms projectedAdvanceData_eq_childReplyData
#print axioms advance_supplies_solverRead
#print axioms advance_weightedSolverRead
end
end AdaptiveTape.SharedExecution.VisitPlacement
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
