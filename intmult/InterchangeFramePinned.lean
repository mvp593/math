/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeNodeSpace
import OAI.Computability.NearSquareRoot.InterchangeBoundedFatRecursion
import OAI.Computability.NearSquareRoot.InterchangeBoundedMain
import OAI.Computability.NearSquareRoot.InterchangeConfiguredBatch
import AdaptiveWidth

/-! A bridge from the pinned, physically compiled main stage to its recursive
fixed-radix tape task. This keeps the exact small/full request lists and the
parked-header bound produced by the concrete one-frame ledger. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace AdaptiveTape

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  IntegerMultiplication.Strip IntegerMultiplication.Adic
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeSpace NearSquareRoot.Interchange
  NearSquareRoot.Interchange.StageKernel Space

private theorem bankWidth_ge_three {p k m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    3 ≤ bankWidth p k m := by
  let N := Fintype.card (HammingLabels p k)
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have lead : 3 ≤ 2 ^ m := (by decide : 3 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right (by decide) hm)
  have side : 0 < (SwapRepair.order m) ^
      OAI.LinearAlgebra.FiniteFourier.primeClockDigits 2 m (SwapRepair.order m) := by
    unfold SwapRepair.order OAI.LinearAlgebra.FiniteFourier.countPencilOrder
    positivity
  have basis : 0 < componentWidth m := by
    simp only [componentWidth, SwapRepair.BasisIndex, Fintype.card_fin]
    positivity
  exact (((lead.trans (Nat.le_mul_of_pos_right _ side)).trans
    (Nat.le_mul_of_pos_right _ basis)).trans (Nat.le_mul_of_pos_right _ hN))

/-- The concrete pinned frame lays out each main/reserve slot using
`lanes (m + 2a) width = floor((width - 1)/(m + 2a))`. Hence every emitted
child meets the adaptive arity contraction condition, including the leading
reserved digit and arbitrary spectator dimensions. -/
theorem pinnedLane_interchangeArity_log_drop
    {parameter width reserves child : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + width))
    (childFits : child ≤ lanes (positions reserves
      (_root_.AdaptiveTape.interchangeArity parameter width)) width) :
    (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ parameter)) *
        Real.sqrt (Real.log (2 + width)) ≤
      Real.log (2 + width) - Real.log (2 + child) := by
  apply _root_.AdaptiveTape.interchangeArity_log_drop hcut
  let n := positions reserves (_root_.AdaptiveTape.interchangeArity parameter width)
  have hn : _root_.AdaptiveTape.interchangeArity parameter width ≤ n := by
    dsimp [n, positions]
    omega
  calc
    child * _root_.AdaptiveTape.interchangeArity parameter width ≤
        lanes n width * _root_.AdaptiveTape.interchangeArity parameter width :=
      Nat.mul_le_mul_right _ childFits
    _ ≤ lanes n width * n := Nat.mul_le_mul_left _ hn
    _ ≤ width := lanes_mul_le n width

/-- The exact child-width equality emitted by `stepAccount` in the pinned
node ledger therefore supplies the adaptive logarithmic decrease for every
member of either child list. -/
theorem pinnedLedger_child_log_drop {parameter parent child reserves : ℕ}
    (hcut : (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + parent))
    (hchild : child = lanes (positions reserves
      (_root_.AdaptiveTape.interchangeArity parameter parent)) parent) :
    (Real.sqrt (Real.log 2) / (2 * (2 : ℝ) ^ parameter)) *
        Real.sqrt (Real.log (2 + parent)) ≤
      Real.log (2 + parent) - Real.log (2 + child) := by
  apply pinnedLane_interchangeArity_log_drop (parameter:=parameter) (width:=parent)
    (reserves:=reserves) (child:=child) hcut
  omega

/-- Close the pinned Hamming predictor/repair stage into a recursive bounded
task. The main stage is the `BMain` program supplied by
`StageKernel.bounded_main_admissible`; `internal_bounded_ledger` adds the
outer reserve calls and proves the exact request permutation and call ledger.
The result is the fixed-aritity endpoint from the pinned implementation. -/
theorem boundedTask_of_pinnedMainFrame {F : Type} {b : ℕ} [NeZero b] [Finite F]
    (digit : F → Tree) (W C : ℕ) (hW : 3 ≤ W) (hWb : W < b)
    (a m : ℕ) (hm : 1 < m)
    (main : BMain a m (@internalRequest b (Packed digit) (positions a m)) digit W C)
    (α : ℝ) (hα : 0 ≤ α)
    (θBound : (↑(C * BatchRows.groups b W) : ℝ) / b + 2 * a < (m : ℝ) ^ α) :
    ∃ k, BoundedTask
      (fun q : ThickRequest (Packed digit) k =>
        ⌈(q.val.recordVolume : ℝ) * (q.val.width : ℝ) ^ α⌉₊)
      (fun q => q.val.recordVolume)
      (fun q => (Request.job b).issue q.val)
      (fun q => (Request.job b).reply q.val) := by
  let n := positions a m
  have hn : 0 < n := by dsimp [n, positions]; omega
  have hmn : m ≤ n := by dsimp [n, positions]; omega
  let θ : ℝ := (↑(C * BatchRows.groups b W) : ℝ) / b + 2 * a
  have hθ : θ < (m : ℝ) ^ α := by simpa [θ] using θBound
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    positivity
  let valid : Request b → Prop := Packed digit
  have admissible : ∀ q : Request b, valid q → Admissible q := fun _ h => h.1
  have positive : ∀ q : Request b, valid q → 0 < q.width := fun _ h => h.2.1
  let data : Manifest (fun q : {x : Request b // valid x} =>
      SpanKey q.val.before q.val.between q.val.after_ (Block b q.val.width))
      (fun q => q.val.recordWidth) (fun q => q.val.contents) :=
    packed_manifest digit (fun q : {x : Request b // valid x} => q.val) (fun q => q.property)
  let X := Internal (b := b) (Packed digit) n
  let inputs : X → Request b := fun u => u.val.val
  have inside (u : X) : n < (inputs u).width := by
    exact u.property
  have packed (u : X) : Packed digit (inputs u) := u.val.property
  obtain ⟨small, full, park, H, account, shrink, head, center⟩ :=
    internal_bounded_ledger a m inputs digit W C hW hWb hn inside packed main
  have account' : ∀ u : X, stepAccount (Packed digit) n θ (inputs u) (small u ++ full u) := by
    intro u
    simpa [X, n, θ, inputs, internalRequest] using account u
  exact close_bounded_fat_recursion valid (by omega) admissible positive data
    m n α θ hm hmn hα hθ0 hθ
    ⟨small, full, park, H, account', shrink, head, center⟩

/-- Instantiate the frame with a real pinned stage kernel and its rectangle
atlas. `bounded_main_admissible` supplies the main command on every packed
request, using natural payload series and the stated injective digit code;
the node ledger and recursive closure are then the preceding theorem. -/
theorem boundedTask_of_stageKernel {p k m b : ℕ} [Fact p.Prime] [NeZero b]
    (K : StageKernel p k m)
    (atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k))
    (frame : RectangleAtlas.Frame atlas m b)
    (digit : ZMod p → Tree) (digitInjective : Function.Injective digit)
    (hm : 2 ≤ m) (above : bankWidth p k m < b)
    (α : ℝ) (hα : 0 ≤ α)
    (thetaBound : (↑(K.calls atlas * BatchRows.groups b (bankWidth p k m)) : ℝ) / b +
      2 * hammingReserve p k < (m : ℝ) ^ α) :
    ∃ d : ℕ, Space.BoundedTask
      (fun q : ThickRequest (Packed digit) d =>
        ⌈(q.val.recordVolume : ℝ) * (q.val.width : ℝ) ^ α⌉₊)
      (fun q => q.val.recordVolume)
      (fun q => (Request.job b).issue q.val)
      (fun q => (Request.job b).reply q.val) := by
  let a := hammingReserve p k
  let W := bankWidth p k m
  let C := K.calls atlas
  let n := positions a m
  have hn : 0 < n := by dsimp [n, positions]; omega
  have hW : 3 ≤ W := by simpa [W] using bankWidth_ge_three (p:=p) (k:=k) hm
  have base : 2 ≤ b := by omega
  let valid : Request b → Prop := Packed digit
  let I := Internal valid n
  let xs (i : I) : Request b := i.val.val
  have ins (i : I) : n < (xs i).width := i.property
  have ok (i : I) : valid (xs i) := i.val.property
  have shapes := (shapes_told xs fun i => (ok i).1).1
  have center := center_told xs base (fun i => (ok i).1) n
  have main : BMain a m xs digit W C := by
    intro v hv good
    exact K.bounded_main_admissible frame (fun i => (xs i).before) (aisle a m xs)
      (south a m xs) (localWidth a m xs) above (lane_has xs n) shapes
      center.2.1 center.2.2 (fun i => Series.natural (xs i).recordWidth)
      (by simp) digit digitInjective v hv good
  have theta : (↑(C * BatchRows.groups b W) : ℝ) / b + 2 * a < (m : ℝ) ^ α := by
    simpa [C, W, a] using thetaBound
  exact boundedTask_of_pinnedMainFrame digit W C hW above a m (by omega) main α hα theta

end AdaptiveTape
end NearSquareRoot
end Computability
end OAI

#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.boundedTask_of_pinnedMainFrame
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.boundedTask_of_stageKernel
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.pinnedLane_interchangeArity_log_drop
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.pinnedLedger_child_log_drop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
