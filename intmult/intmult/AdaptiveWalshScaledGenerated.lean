/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledEmitted
import AdaptiveWalshRepairHeaderSetup

/-! # Scaled coefficient generation on tape, ahead of the moment sweep

`AdaptiveWalshScaledEmitted` proves the emitted per-degree dyadic-scaled row by
instantiating the stored-slice iterator `walshMomentSweep_bounded`, but that
instantiation takes the coefficient matrix `Q` as part of its source tree:
`send (Q, (packedBank x, markSlice 0))`.  The generator of the unscaled matrix
(`walshGeneratedMomentWeights`) is composed with the sweep in
`walshGeneratedMomentSweep_bounded`, whose source contains no matrix at all —
only the unary header counter `tally k`.  This file does the same for the
scaled matrix, so that the scaled coefficients are *produced* on tape by a
compact polynomial setup rather than supplied.

## What is proved

* **The scaled cell map is a tape function.**
  `walshMomentWeightScale` replaces a packed weight's denominator word by
  `w ++ q.2`; it is computable by a polynomial tape
  (`walshMomentWeightScale_poly`), and so is the whole scaled matrix
  (`walshScaledMomentWeights_poly`) — the nested map with common scale data is
  the library's `Poly.push` (map with shared data), exactly as the unscaled
  matrix is generated in `AdaptiveWalshMomentWeights`.
* **The scale is derived from the unary width counter.**  The generated matrix
  is `walshScaledGenerated k`, i.e. the unscaled generated matrix with every
  denominator extended by `fill false (tally k)`.  Hence the dyadic
  normalization is `2 ^ (-(k))` uniformly across moment degrees: the scale
  tally *is* the header counter, so no scale is supplied.
* **Exact schedule (the ABI with the sweep).**  `walshScaledGenerated_eq`: the
  generated bank is *literally* the matrix `walshEmittedScaledCoeff k` that
  `AdaptiveWalshScaledEmitted` feeds to `walshMomentSweep_bounded`, row by row
  and column by column, in the sweep's row order.
* **Compact polynomial setup.**  `walshScaledGenerated_task`: a `Task.BT` at the
  wire scale whose source is `send (tally k)` — the unary address width alone —
  and whose output is `send (walshScaledGenerated k)`.  It reuses the verified
  repair-header counters (`repairCounters_task`), the scaling-run tag schedule
  (`scalingRunWords_task`) and the compact coefficient assembly of
  `walshGeneratedMomentWeights_task`; the one new ingredient is the scale word
  `fill false (tally k)`, which is the identity-ish map `Poly.push` of the
  counter and therefore costs one linear scan.
  `walshScaledGenerated_bounded` turns it into a `BoundedTask` that leaves the
  physical record tree parked (its size charged to space only).
* **The compose.**  `walshScaledGeneratedSweep_bounded`: generator and sweep
  composed, with a source tree that contains **no coefficient matrix** —
  `send (tally k, (packedBank x, markSlice 0))` — and a cost that is exactly
  setup plus the sweep's verified running time.  This is the scaled analogue of
  `walshGeneratedMomentSweep_bounded`.
* **Cost/width bookkeeping.**  `walshEmittedScaledCoeff_cellWidthW` absorbs the
  extra `d + 1 = k + 1` of the scaled cell into the uniform wire-scale cell
  bound, so the sweep's `b` budget has the same `D * (walshWireScale k + 1) ^ e`
  shape as in the unscaled pipeline.
* **The uniform scale is admissible.**  `scaledUniform_margin`: under the width
  criterion `6 deg ^ 2 * walshRepairChecks k + 1 + 6 deg ^ 2 ≤ k` the uniform
  scale `d = k` meets the headroom guard for every moment degree, keeps
  `k + 6 deg ^ 2 ≤ 3k`, and leaves the amplified fold charge at a *quarter* of
  the pinned target.

Scope.  The full spectator payload (the physical record tree) stays parked; the
packet path itself (`walshForwardMomentPacketData`) is not rewired, no endpoint
or ledger is touched, and no coefficient bank is supplied anywhere: the only
generator inputs are header tallies (`tally k` and the repair counters derived
from it).  The per-degree scale `6 deg ^ 2 (l + 1) + 1` of
`AdaptiveWalshMomentScaled`'s `scaledForwardRow_accuracy` remains available for
the lane's weighted-norm route; this file only proves that *one* concrete scaled
matrix can be generated and run without a supplied `Q`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code (send)
open OAI.Computability.IntegerMultiplication.Bits (Word phrase size_word)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Carry
open private tallyRange tallyRange_poly from AdaptiveWalshWireProducersCoeffs
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private repairRegime repairCounters repairCounters_task from AdaptiveWalshRepairHeaderSetup
open private markSlice short from AdaptiveWalshMomentFold
open private momentRow packedBank shTime shRoom shState from AdaptiveWalshMomentSweep
open private momentClock_size from AdaptiveWalshMomentWeights

/-! ## The scaled cell map is a tape function -/

/-- Extend a packed moment weight's denominator word by `w`: the cell value
becomes `num / (2 ^ |w| * den)`, and with `w = fill false (tally d)` this is
exactly `walshDyadicMomentWeight (tally d)`. -/
def walshMomentWeightScale (w : Word) (q : HermiteFraction) : HermiteFraction :=
  (q.1, w ++ q.2)

/-- The scaled cell map is one word extension, hence a tape function. -/
theorem walshMomentWeightScale_poly :
    Poly (fun p : Word × HermiteFraction => walshMomentWeightScale p.1 p.2) := by
  have h1 : Poly (fun p : Word × HermiteFraction => p.2.1) :=
    (Easy.snd.poly : Poly (fun p : Word × HermiteFraction => p.2)).fstCompose
  have h2 : Poly (fun p : Word × HermiteFraction => p.1 ++ p.2.2) :=
    Poly.app (Easy.fst.poly : Poly (fun p : Word × HermiteFraction => p.1))
      ((Easy.snd.poly : Poly (fun p : Word × HermiteFraction => p.2)).sndCompose)
  have h := h1.pair h2
  simpa [walshMomentWeightScale] using h

/-- The scaled compact matrix: the unscaled generated matrix with every cell's
denominator extended by the common word `w`.  This is `Poly.push` (map with
shared data) at the cell and then at the row level. -/
def walshScaledMomentWeights (w : Word) (p : Tally × List Word) :
    List (List HermiteFraction) :=
  (walshMomentWeights p).map (fun row => List.map (fun c => walshMomentWeightScale w c) row)

theorem walshScaledMomentWeights_poly :
    Poly (fun r : Word × (Tally × List Word) => walshScaledMomentWeights r.1 r.2) := by
  have unit : HermiteFraction := ((false, ([] : Word)), ([true] : Word))
  have cell : Poly (polyPush (fun p : Word × HermiteFraction =>
      walshMomentWeightScale p.1 p.2)) :=
    Poly.push ([] : Word) unit walshMomentWeightScale_poly
  have rows : Poly (polyPush (fun p : Word × List HermiteFraction =>
      List.map (fun c => walshMomentWeightScale p.1 c) p.2)) :=
    Poly.push ([] : Word) ([] : List HermiteFraction) cell
  have bank : Poly (fun p : Word × (Tally × List Word) => walshMomentWeights p.2) :=
    (Easy.snd.poly : Poly (fun p : Word × (Tally × List Word) => p.2)).compose
      walshMomentWeights_poly
  have both : Poly (fun p : Word × (Tally × List Word) => (p.1, walshMomentWeights p.2)) :=
    (Easy.fst.poly : Poly (fun p : Word × (Tally × List Word) => p.1)).pair bank
  have matrix := both.compose rows
  show Poly (fun r : Word × (Tally × List Word) =>
    (walshMomentWeights r.2).map (fun row => List.map (fun c => walshMomentWeightScale r.1 c) row))
  exact matrix

/-! ## The generated scaled bank and its exact schedule -/

/-- The scaled coefficient matrix generated from the unary width counter alone:
the repair checks, the shift-tag schedule and the scale word are all derived
from `tally k`. -/
def walshScaledGenerated (k : ℕ) : List (List HermiteFraction) :=
  walshScaledMomentWeights (fill false (tally k))
    (tally (walshRepairChecks k), scalingRunWords (walshPackedRowWidth k))

/-- **The ABI with the sweep.**  The generated bank is exactly the matrix the
emitted scaled row consumes: same rows (moment degrees, in sweep order), same
columns (packed shift tags, in shift order), same cells.  Nothing about the row
or the cell is supplied to the tape. -/
theorem walshScaledGenerated_eq (k : ℕ) :
    walshScaledGenerated k = List.ofFn (fun l : Fin (walshRepairChecks k) =>
      List.ofFn (fun j : Fin (walshShiftCount k) => walshEmittedScaledCoeff k l j)) := by
  have hg : walshMomentWeights (tally (walshRepairChecks k),
      scalingRunWords (walshPackedRowWidth k)) = walshGeneratedMomentWeights k := rfl
  rw [walshScaledGenerated, walshScaledMomentWeights, hg, walshGeneratedMomentWeights_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_ofFn, walshMomentWeightScale,
        walshEmittedScaledCoeff, walshDyadicMomentWeight, walshMomentWeight]

/-! ## Cost: the sweep's cell budget has the unscaled shape -/

/-- The scaled cell is the unscaled cell plus the scale word.  The extra
`d + 1 = k + 1` sits inside `walshWireScale k + 1`, so the sweep's cell budget
keeps the uniform `D * (walshWireScale k + 1) ^ e` shape. -/
theorem walshEmittedScaledCoeff_cellWidthW :
    ∃ C e : ℕ, ∀ (k : ℕ) (l : Fin (walshRepairChecks k)) (j : Fin (walshShiftCount k)),
      short (walshEmittedScaledCoeff k l j) ≤ C * (walshWireScale k + 1)^e := by
  obtain ⟨C,e,h⟩ := walshEmittedScaledCoeff_cellWidth
  refine ⟨C+1, e+2, fun k l j => ?_⟩
  have hws : k + 1 ≤ walshWireScale k + 1 := by
    unfold walshWireScale
    omega
  have hsq : k + 1 ≤ (walshWireScale k + 1)^2 := by
    have h1 : k + 1 ≤ (k + 1) * (walshWireScale k + 1) :=
      Nat.le_mul_of_pos_right (k + 1) (by omega)
    have h2 : (k + 1) * (walshWireScale k + 1) ≤
        (walshWireScale k + 1) * (walshWireScale k + 1) :=
      Nat.mul_le_mul_right _ hws
    calc k + 1 ≤ (k + 1) * (walshWireScale k + 1) := h1
      _ ≤ (walshWireScale k + 1) * (walshWireScale k + 1) := h2
      _ = (walshWireScale k + 1)^2 := (pow_two _).symm
  have hmono : (walshWireScale k + 1)^2 ≤ (walshWireScale k + 1)^(e+2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hscale : (walshWireScale k + 1)^e ≤ (walshWireScale k + 1)^(e+2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc short (walshEmittedScaledCoeff k l j)
      ≤ C * (walshWireScale k + 1)^e + k + 1 := h k k l j
    _ ≤ C * (walshWireScale k + 1)^e + (walshWireScale k + 1)^(e+2) := by
        exact Nat.add_le_add_left (hsq.trans hmono) _
    _ ≤ C * (walshWireScale k + 1)^(e+2) + (walshWireScale k + 1)^(e+2) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left C hscale) _
    _ = (C+1) * (walshWireScale k + 1)^(e+2) := by ring

/-! ## Compact polynomial setup from the unary width counter -/

/-- The `Easy` map that moves the scale word to the front of the compact code
`(tags, checks)` and reshapes it to `(scale, (checks, tags))`. -/
private theorem scaledArrange :
    Easy (fun p : Word × (List Word × Tally) => (p.1, (p.2.2, p.2.1))) := by
  fun_prop

theorem walshScaledGenerated_task :
    Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (walshScaledGenerated k)) := by
  let ctr (k : ℕ) := (tally (walshPackedRowWidth k), tally (walshRepairChecks k))
  let tags (k : ℕ) := scalingRunWords (walshPackedRowWidth k)
  let scaleWord (k : ℕ) := fill false (tally k)
  let coded (k : ℕ) := (scaleWord k, (tally (walshRepairChecks k), tags k))
  have select : Easy (fun p : Tally × Tally × Tally × Tally × Tally × Tally × Tally =>
      (p.2.2.2.2.1,p.2.2.2.2.2.2)) := by fun_prop
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  -- the scale word, and the input kept beside it
  have fillPoly : Poly (fun p : Tally => fill false p) := by
    have repeatWord : Poly (fun p : Bool × Tally => fill p.1 p.2) :=
      Poly.push false () (Easy.fst (X := Bool) (Y := Unit)).poly
    have arg : Easy (fun p : Tally => (false,p)) := by fun_prop
    exact arg.poly.compose repeatWord
  have fillDom : Dom walshWireScale (fun k => size (scaleWord k)) :=
    (fillPoly.length.map (fun k : ℕ => tally k)).sub data
  have dup : Poly (fun p : Tally => (fill false p,p)) :=
    fillPoly.pair (Easy.poly Easy.identity)
  have dupTask : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (scaleWord k,tally k)) :=
    Poly.on dup data
  -- the repair counters, run beside the kept scale word
  have counts : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (ctr k)) := by
    obtain ⟨T,ht,run⟩ := repairCounters_task
    have sz := repairCounters_task.length data
    exact ⟨_,ht.add sz,run.compose (select.on repairCounters)⟩
  have keptCounts : Task.BT walshWireScale (fun k => send (scaleWord k,tally k))
      (fun k => send (scaleWord k,ctr k)) := by
    obtain ⟨T,hT,run⟩ := counts
    refine ⟨fun k => size (scaleWord k) + T k, fillDom.add hT, ?_⟩
    refine (run.right (fun k => send (scaleWord k))).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  have prepare := dupTask.compose keptCounts
  -- the shift-tag schedule on the packed row width, beside the scale word
  have enumerate : Task (fun k => 12 * (walshPackedRowWidth k + 1) * walshShiftCount k)
      (fun k => send (ctr k)) (fun k => send (tags k,(ctr k).2)) :=
    ((scalingRunWords_task.on (fun k : ℕ => (ctr k).1)).left (fun k => send (ctr k).2)).conform
      (fun k => by simp only [ctr,tally_length,momentClock_size]) (fun _ => rfl)
      (fun k => by simp only [ctr,tally_length,tags]; rfl)
  have enumKept : Task (fun k => size (scaleWord k) +
      12 * (walshPackedRowWidth k + 1) * walshShiftCount k)
      (fun k => send (scaleWord k,ctr k))
      (fun k => send (scaleWord k,(tags k,(ctr k).2))) :=
    (enumerate.right (fun k => send (scaleWord k))).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  have enumBound : Dom walshWireScale
      (fun k => 12 * (walshPackedRowWidth k + 1) * walshShiftCount k) := by
    have w : Dom walshWireScale (fun k => walshPackedRowWidth k + 1) := by
      apply counts.length data |>.mono
      intro k
      change _ ≤ size (ctr k)
      simp only [ctr,size_prod,size_tally,tally_length]; omega
    have r : Dom walshWireScale walshShiftCount := (Dom.base _).mono (fun k =>
      (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
    exact ((Dom.const _ 12).mul w).mul r
  obtain ⟨tP,hP,runP⟩ := prepare
  have ep : Task.BT walshWireScale (fun k => send (tally k))
      (fun k => send (scaleWord k,(tags k,(ctr k).2))) :=
    ⟨_,hP.add (fillDom.add enumBound),runP.compose enumKept⟩
  have epSize := ep.length data
  obtain ⟨u,hu,run⟩ := ep
  have arranged : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (coded k)) :=
    ⟨_,hu.add epSize,run.compose (scaledArrange.on
      (fun k => (scaleWord k,(tags k,(ctr k).2))))⟩
  have arrangedSize := arranged.length data
  obtain ⟨w,hw,run'⟩ := arranged
  obtain ⟨v,hv,matrix⟩ := walshScaledMomentWeights_poly
  exact ⟨_,hw.add ((hv.map coded).sub arrangedSize),run'.compose (matrix.on coded)⟩

/-- **The generated scaled bank with the physical payload parked.**  The setup
is a compact polynomial task in the wire scale; the record tree is untouched and
its size is charged to space only. -/
theorem walshScaledGenerated_bounded {I : Type} (k : I → ℕ) (records : I → Tree) :
    ∃ C d : ℕ,
      let budget (i : I) := C * (walshWireScale (k i) + 1)^d
      BoundedTask budget (fun i => budget i + (records i).count)
        (fun i => .fork (send (tally (k i))) (records i))
        (fun i => .fork (send (walshScaledGenerated (k i))) (records i)) := by
  obtain ⟨T,hT,run⟩ := walshScaledGenerated_task
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  obtain ⟨d,C,cap⟩ := data.add hT
  have base := (BoundedTask.of_time (run.on k)).left records
  refine ⟨C,d,base.mono ?_ ?_⟩
  · intro i
    have h := cap (k i)
    change size (tally (k i)) + T (k i) ≤ _ at h
    omega
  · intro i
    exact Nat.add_le_add_right (cap (k i)) _

/-! ## The compose: generation then sweep, with no supplied coefficient matrix -/

/-- **Generate the scaled coefficients on tape and run the moment sweep.**
This is the scaled analogue of `walshGeneratedMomentSweep_bounded`: the source
tree is the unary header counter `tally k` beside the live packed source bank
and the generated zero seed.  There is no coefficient matrix in the source: the
bank is produced by the compact setup of `walshScaledGenerated_task` and then
consumed by the stored-slice iterator at the same scale `d = k`. -/
theorem walshScaledGeneratedSweep_bounded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let n (i : I) := walshRepairChecks (k i)
      let b (i : I) := D*(walshWireScale (k i)+1)^e
      let g (i : I) : SweepShape := (k i,m i,b i,walshShiftCount (k i),n i)
      let setup (i : I) := C*(walshWireScale (k i)+1)^d
      let src (i : I) := (packedBank (x i),
        markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
      let Q (i : I) := walshScaledGenerated (k i)
      let out (i : I) := List.ofFn (fun l : Fin (n i) => markSlice (momentRow
        (fun j => walshEmittedScaledCoeff (k i) l j) (x i) (fun _ => 0)))
      BoundedTask (fun i => setup i + ((shTime (g i)+1)*n i + 2*size (Q i) + 4*shState (g i)))
        (fun i => max (setup i + size (src i)) (shRoom (g i) + 2*size (Q i) + 4*shState (g i)))
        (fun i => send (tally (k i),src i)) (fun i => send (out i)) := by
  obtain ⟨D,e,hw⟩ := walshEmittedScaledCoeff_cellWidthW
  let src (i : I) := (packedBank (x i),
    markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
  obtain ⟨C,d,gen⟩ := walshScaledGenerated_bounded k (fun i => send (src i))
  let q (i : I) (l : Fin (walshRepairChecks (k i))) (j : Fin (walshShiftCount (k i))) :=
    walshEmittedScaledCoeff (k i) l j
  have eq (i : I) : walshScaledGenerated (k i) = List.ofFn (fun l => List.ofFn (q i l)) :=
    walshScaledGenerated_eq (k i)
  have sweep := walshMomentSweep_bounded k m (fun i => D*(walshWireScale (k i)+1)^e)
    (fun i => walshShiftCount (k i)) (fun i => walshRepairChecks (k i)) q x
    (fun i => (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
    (fun i l j => hw (k i) l j)
  refine ⟨C,d,D,e,gen.compose (sweep.conform ?_ ?_ ?_ (fun _ => rfl))⟩
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]; exact send_prod _

/-! ## The uniform scale `d = k` is admissible -/

/-- **The criterion buys the guard, the slack and the reserved margin** for the
uniform scale `d = k` that the generator above produces: every moment column
fits under `2 ^ (k - 1)`, the total exponent stays at `k + 6 deg ^ 2 ≤ 3k`, and
the amplified fold charge is at most a quarter of the pinned target. -/
theorem scaledUniform_margin {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k) :
    momentLaneColumn k l * 2 ≤ (2 : ℝ) ^ k ∧
      k + 6 * walshShiftDegree k ^ 2 ≤ 3 * k ∧
      4 * ((2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤
        walshPinnedTarget k := by
  have hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ k := by
    have hN : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
      Nat.mul_le_mul_left _ hl
    omega
  have hfour : 4 * ((2 : ℝ) ^ k *
      ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) =
      (2 : ℝ) ^ (k + 2) * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_assoc, ← pow_add,
      show 2 + k = k + 2 by omega]
  refine ⟨two_mul_momentLaneColumn_le_two_pow (d := k) hsmall, by omega, ?_⟩
  rw [hfour]
  exact target_of_accuracy_cap (by omega)

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshMomentWeightScale_poly
#print axioms AdaptiveTape.walshScaledMomentWeights_poly
#print axioms AdaptiveTape.walshScaledGenerated_eq
#print axioms AdaptiveTape.walshEmittedScaledCoeff_cellWidthW
#print axioms AdaptiveTape.walshScaledGenerated_task
#print axioms AdaptiveTape.walshScaledGenerated_bounded
#print axioms AdaptiveTape.walshScaledGeneratedSweep_bounded
#print axioms AdaptiveTape.scaledUniform_margin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
