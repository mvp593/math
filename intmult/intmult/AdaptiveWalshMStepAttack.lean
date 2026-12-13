/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPlanRealizesProd

set_option maxHeartbeats 8000000
set_option autoImplicit false

/-! # M-STEP attack (`PlanRealizesHyp.mStep`, design §4 / R1)

Target (W2 design §4, M-STEP): for `A := contractArity k`,
`W := walshBatchWidth k`, `σ.level = l + 1`, `W ^ (l + 1) ∣ σ.pref`,

  `idealRowEE A σ x n = ((childLift (lane-lifted level-l children)).foldl exactStep x) n`,

i.e. the parent ideal row is the `childLift` fold of the lane-lifted
child segments' exact actions, read back to `ℕ → ℂ` functions.
This is exactly the `mStep` field of `PlanRealizesProd.PlanRealizesHyp`
(`AdaptiveWalshPlanRealizesProd.lean`, structure at ~L299, field ~L312).

## What is proved here (unconditionally, modulo the two named inputs below)

* **`exactFn_child_eq_laneIdeal`**: one lane-lifted child segment's
  exact step (the inline `exactInterval` readback lambda of `mStep`)
  equals the *lane-lifted child ideal step* `laneIdealStep`, assuming
  only that the child's own exact action is its `idealRowEE`
  (the level-`l` instance of M-SEG).  Proof: M2
  (`PlanRealizesProd.exactInterval_walshLanePlan_apply`, on-lane and
  parked halves) — no ordinal arithmetic at all.
* **`foldl_childLift_congr`**: fold congruence over `childLift`
  (axis-major `List.flatMap`/`List.map`), reducing the `childLift`
  exact fold to the fold of lane-lifted child ideal steps.
* **`mStep_of_idealDecomp`**: the full `mStep` statement for every
  level `l`, assuming (i) the pure ideal decomposition
  `IdealSuccDecomp.decomp` below and (ii) the levelwise child-exact
  hypothesis `Hchild` (which is precisely M-SEG at level `l`, supplied
  by induction in a full closure; at `l = 0` it is M-BASE).
* **`mStep_zero_of_base_and_decomp`**: the `l = 0 → 1` successor case
  assuming (i) `IdealSuccDecomp` at `l = 0` and (ii) M-BASE for the
  descended level-0 children, derived from the `mBase` field shape via
  `segOfLevel_zero`.
* Small unconditional level-1 pure lemmas (`grow_one`,
  `descend_level_of_level_one`, `volume_one`): the `grow` factor
  `A`, the descended level, and the lane-volume split at level 1.

## The residual sublemma (verbatim statement)

`IdealSuccDecomp.decomp` below is the exact remaining content, stated
in the most concrete form I could isolate (a pure `idealRowEE`
identity; no segments, no `exactInterval`):

```lean
structure IdealSuccDecomp where
  decomp : ∀ {k : ℕ} (l : ℕ) (σ : Shape)
      (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
      (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ),
      idealRowEE (contractArity k) σ x n =
        (((List.finRange (contractArity k)).flatMap fun axis =>
            (List.finRange (walshBatchWidth k)).map fun role =>
              laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
          (fun y s => s y) x) n
```

with `laneIdealStep e y i = idealRowEE A τ (laneRestrict e y) (Classical.choose h).val` on the range of `e : Fin (count A τ) ↪
Fin (count A σ)`, and `= y i` off the range (and off `count A σ`).

### Why this is the residual, and what a direct proof needs

`AdaptiveWalshAxisOrdinal.idealRow_axis` is the one-axis workhorse
(design §3 Step 1, §4 M-STEP), but it has **no olean** in
`build/adaptive-lean-4.34.1/proof/` (verified by `ls`; only
`AdaptiveWalshPlanRealizesProd`, `…EmissionStepPrefix`,
`…ErrorDischarge`, `…PieceNode`, `…LevelRecursion` oleans are present
among the relevant modules), so it cannot be imported in the gated
build — and importing it by source would rebuild its whole closure.
Even with it, three ingredients are still missing jointly (design §4):
(i) the `(axis, role)` lane ranges of `childLaneEmb` partition
`Fin (count A σ)` (the volume identity `W * count A (descend …) =
count A σ` alone does not give disjointness/coverage of the ranges as
`axis` varies — `childLaneEmb`'s `laneEquiv` construction gives it for
fixed `axis` across `role`, but the `axis` blocks are `descend`-shaped
neighbours, not one lane equivalence); (ii) the parent
`flatWalsh univ` row at `2 ^ grow A (l+1)` points splits into `A`
blocks of `2 ^ grow A l` points (`grow A (l+1) = A * grow A l` since
`grow A j = 2 * A ^ j` — proved here as `grow_one` at `l = 0`, the
general case is `pow` arithmetic); (iii) `idealRow_axis`'s
`rowPos`/`NodeAddress` ordinals versus `idealRowEE`'s
`n / σ.suff`-arithmetic (they are equal for `FlatWalshNode.idealRow`
by `idealRowEE_eq_idealRow`, ED:167, but the `rowPos` round-trip at a
general stored ordinal `n` under `hd` is the `chart` decomposition,
AxisOrdinal `idealChain_axis_chart` — again not importable here).

So `IdealSuccDecomp` at `l = 0` (parent level 1, children level 0,
`2 ^ (2A)` parent points versus `4` child points) is the smallest
concrete instance of the residual; it is **not** closed here — no
finite check is possible for symbolic `k` (`A = contractArity k ≥ 2`
varies), and specialising `k` would not discharge the agenda shapes.
The reduction above shows this is the *only* missing piece at the
successor step: everything downstream of it (M2 lane action, parked
coordinates, `childLift` fold order, readback) is proved.

No `sorry`/`admit`/`native_decide`/custom axioms. -/

namespace AdaptiveTape.MStepAttack

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.Space

open AdaptiveTape.LevelRecursion
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.EmissionError
open AdaptiveTape.EmissionErrorDischarge
open AdaptiveTape.EmissionAssemble
open AdaptiveTape.PlanRealizesProd

/-! ## §1 The lane-lifted child ideal step and the exact readback step -/

/-- The one-segment exact readback step on `ℕ → ℂ` functions, exactly
the inline lambda used in `PlanRealizesHyp.mStep`'s RHS fold. -/
noncomputable def exactFn {m : ℕ} (seg : WalshTrajectorySegment m) (y : ℕ → ℂ) :
    ℕ → ℂ :=
  fun i => if hi : i < m then
    (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
      (WithLp.toLp 2 (fun j : Fin m => y j.val)) ⟨i, hi⟩)
    else y i

/- The lane-lifted child *ideal* step: on the range of the lane
embedding `e`, apply the child's `idealRowEE` to the restricted input;
everywhere else (parked coordinates and indices outside the parent
bank) the identity.  This is definitionally the `ℕ → ℂ` shadow of
M2's on-lane/parked dichotomy.  The restricted input is `laneRestrict`. -/

/-- The lane-restricted input as an `ℕ → ℂ` function (zero outside the
child bank; `idealRowEE` at a child ordinal only reads inside it). -/
noncomputable def laneRestrict {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) : ℕ → ℂ :=
  fun t => if ht : t < count A τ then y (e ⟨t, ht⟩).val else 0

noncomputable def laneIdealStep {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ)) (y : ℕ → ℂ) (i : ℕ) : ℂ :=
  if hi : i < count A σ then
    if h : ∃ a, e a = ⟨i, hi⟩ then
      idealRowEE A τ (laneRestrict e y) (Classical.choose h).val
    else y i
  else y i

/-! ## §2 One child: exact step = lane-lifted ideal step (modulo child-exact) -/

/-- **One successor child, reduced to child-exactness.**  If the child
segment at shape `τ` realises `idealRowEE A τ` exactly (M-SEG at level
`l` for `τ`), then the exact step of its lane-lifted segment is the
lane-lifted ideal step `laneIdealStep`.  Proof is M2 alone:
on-lane coordinates follow the child ideal row on the restricted
vector, parked coordinates are unchanged. -/
theorem exactFn_child_eq_laneIdeal {A : ℕ} {σ τ : Shape}
    (e : Fin (count A τ) ↪ Fin (count A σ))
    (cs : WalshTrajectorySegment (count A τ))
    (Hchild : ∀ (y : ℕ → ℂ) (a : Fin (count A τ)),
      exactInterval (fun t => walshArrayOperator (cs.2 t)) 0 cs.1
          (WithLp.toLp 2 (fun j : Fin (count A τ) => y j.val)) a =
        idealRowEE A τ y a.val)
    (y : ℕ → ℂ) (i : ℕ) :
    exactFn ⟨cs.1, walshLanePlan e cs.2⟩ y i = laneIdealStep e y i := by
  have hm2 := exactInterval_walshLanePlan_apply e cs.2 cs.1
    (WithLp.toLp 2 (fun j : Fin (count A σ) => y j.val))
  by_cases hi : i < count A σ
  · simp only [exactFn, laneIdealStep, dif_pos hi]
    by_cases h : ∃ a, e a = ⟨i, hi⟩
    · rw [dif_pos h]
      set c := Classical.choose h with hc
      have hc_spec : e c = ⟨i, hi⟩ := Classical.choose_spec h
      have hmain := hm2.1 c
      rw [hc_spec] at hmain
      have hchild := Hchild (laneRestrict e y) c
      have hvec : (WithLp.toLp 2 (fun j : Fin (count A τ) => (laneRestrict e y) j.val) :
            EuclideanSpace ℂ (Fin (count A τ))) =
          WithLp.toLp 2 (fun b => (WithLp.toLp 2 (fun j : Fin (count A σ) => y j.val)) (e b)) := by
        ext ⟨t, ht⟩
        show (laneRestrict e y) t = y (e ⟨t, ht⟩).val
        simp [laneRestrict, ht]
      rw [hvec] at hchild
      exact hmain.trans hchild
    · rw [dif_neg h]
      exact hm2.2 ⟨i, hi⟩ h
  · simp only [exactFn, laneIdealStep, dif_neg hi]

/-! ## §3 Fold congruence over `childLift` -/

/-- Fold congruence over an axis-major product list: the `childLift`
exact fold equals the fold of the corresponding ideal steps, provided
the steps agree pointwise.  Induction on the axis list, then on the
role list. -/
theorem foldl_flatMap_congr {α β m : ℕ} (la : List (Fin α)) (lw : List (Fin β))
    (f : Fin α → Fin β → WalshTrajectorySegment m)
    (g : Fin α → Fin β → (ℕ → ℂ) → ℕ → ℂ)
    (hstep : ∀ (a : Fin α) (b : Fin β) (y : ℕ → ℂ) (i : ℕ),
      exactFn (f a b) y i = g a b y i)
    (x : ℕ → ℂ) :
    (la.flatMap (fun a => lw.map (f a))).foldl (fun y seg => exactFn seg y) x =
      (la.flatMap (fun a => lw.map (g a))).foldl (fun y s => s y) x := by
  have hinner : ∀ (a : Fin α) (y : ℕ → ℂ),
      (lw.map (f a)).foldl (fun y seg => exactFn seg y) y =
        (lw.map (g a)).foldl (fun y s => s y) y := by
    intro a y
    induction lw generalizing y with
    | nil => rfl
    | cons b lw ih2 =>
      simp only [List.map_cons, List.foldl_cons]
      have hfun : exactFn (f a b) y = g a b y := funext fun i => hstep a b y i
      rw [hfun]
      exact ih2 _
  induction la generalizing x with
  | nil => rfl
  | cons a la ih =>
    simp only [List.flatMap_cons, List.foldl_append]
    rw [hinner]
    exact ih _

/-! ## §4 The residual: pure ideal successor decomposition -/

/-- **Residual sublemma (the exact missing content of M-STEP).**
The parent `idealRowEE` at level `l + 1` equals the axis-major fold
of the lane-lifted child ideal steps (pure `idealRowEE` identity; no
segments).  See the file header for why this is the residual and what
a direct proof via `idealRow_axis` would need. -/
structure IdealSuccDecomp where
  decomp : ∀ {k : ℕ} (l : ℕ) (σ : Shape)
      (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
      (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ),
      idealRowEE (contractArity k) σ x n =
        (((List.finRange (contractArity k)).flatMap fun axis =>
            (List.finRange (walshBatchWidth k)).map fun role =>
              laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
          (fun y s => s y) x) n

/-- The level-`l` child-exact input (M-SEG at level `l`, in the
`x : ℕ → ℂ` form), as a named hypothesis shape. -/
def ChildExact (k l : ℕ) : Prop :=
  ∀ (τ : Shape) (hτ : τ.level = l) (hdτ : (walshBatchWidth k) ^ l ∣ τ.pref)
    (y : ℕ → ℂ) (a : Fin (count (contractArity k) τ)),
    exactInterval
      (fun t => walshArrayOperator
        ((segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l τ hτ hdτ).2 t))
      0 (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l τ hτ hdτ).1
      (WithLp.toLp 2 (fun j : Fin (count (contractArity k) τ) => y j.val)) a =
    idealRowEE (contractArity k) τ y a.val

/-! ## §5 The reduction: `mStep` from `IdealSuccDecomp` + child-exact -/

/-- **M-STEP, reduced.**  Assuming the pure ideal decomposition
(`IdealSuccDecomp.decomp` at this `l`) and child-exactness at level
`l` (`ChildExact k l`, i.e. M-SEG at `l`), the parent `idealRowEE` at
level `l + 1` equals the `childLift` fold of the lane-lifted child
segments' exact actions — verbatim the `PlanRealizesHyp.mStep`
conclusion at this `l`. -/
theorem mStep_of_idealDecomp_at {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (Hdec : ∀ (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ),
      idealRowEE (contractArity k) σ x n =
        (((List.finRange (contractArity k)).flatMap fun axis =>
            (List.finRange (walshBatchWidth k)).map fun role =>
              laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
          (fun y s => s y) x) n)
    (Hchild : ChildExact k l)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      ((childLift (fun axis role =>
          ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd)).1,
           walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
             (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
               (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
               (by
                 have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                   (by simpa [h] using hd)
                 simpa [descend, h] using hcd)).2⟩)).foldl
        (fun y seg => fun i => if hi : i < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
          else y i)
        x) n := by
  rw [Hdec x n hn]
  -- The exact fold and the ideal fold agree by §2+§3, pointwise in `(axis, role)`.
  have hfold := foldl_flatMap_congr (List.finRange (contractArity k))
    (List.finRange (walshBatchWidth k))
    (fun axis role =>
      (⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
            (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
            (by
              have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                (by simpa [h] using hd)
              simpa [descend, h] using hcd)).1,
         walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
           (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
             (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
             (by
               have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                 (by simpa [h] using hd)
               simpa [descend, h] using hcd)).2⟩ :
        WalshTrajectorySegment (count (contractArity k) σ)))
    (fun axis role =>
      laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role))
    (fun axis role y i =>
      exactFn_child_eq_laneIdeal
        (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
        (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
          (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
          (by
            have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
              (by simpa [h] using hd)
            simpa [descend, h] using hcd))
        (fun y' a => Hchild _ _ _ y' a) y i)
    x
  -- `hfold` is the fold equality up to unfolding `childLift`/`exactFn`;
  -- `exact` checks defeq, so it closes the goal directly.
  exact congrFun hfold.symm n

/-- **M-STEP at every level, reduced to the residual + levelwise
child-exactness.**  This is `PlanRealizesHyp.mStep`'s statement,
proved from `IdealSuccDecomp` and `ChildExact k l` for all `l`
(the latter is M-SEG, proved by the plan skeleton modulo `mBase` and
this very `mStep` — so in a full closure `ChildExact` is the induction
hypothesis, and `IdealSuccDecomp` is the sole genuinely new input). -/
theorem mStep_of_idealDecomp (Hdec : IdealSuccDecomp)
    (Hchild : ∀ {k : ℕ} (l : ℕ), ChildExact k l) {k : ℕ} (l : ℕ) (σ : Shape)
    (h : σ.level = l + 1) (hd : (walshBatchWidth k) ^ (l + 1) ∣ σ.pref)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      ((childLift (fun axis role =>
          ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd)).1,
           walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
             (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg l
               (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
               (by
                 have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                   (by simpa [h] using hd)
                 simpa [descend, h] using hcd)).2⟩)).foldl
        (fun y seg => fun i => if hi : i < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
          else y i)
        x) n :=
  mStep_of_idealDecomp_at l σ h hd (Hdec.decomp l σ h hd) (Hchild l) x n hn

/-! ## §6 The smallest successor case `l = 0 → 1` -/

/-- **M-STEP at `l = 0`, reduced to M-BASE (children) + the level-0
residual.**  `ChildExact k 0` is derived from the `mBase` field shape
(the level-0 terminal segment exact action) via `segOfLevel_zero`;
the remaining input is `IdealSuccDecomp.decomp` at `l = 0` only.
This is the smallest successor case: parent level 1 (`2 ^ (2A)` Walsh
points), children level 0 (`4` points each). -/
theorem mStep_zero_of_base_and_decomp {k : ℕ}
    (Hbase : ∀ (τ : Shape) (hτ : τ.level = 0) (y : ℕ → ℂ) (n : ℕ)
      (hn : n < count (contractArity k) τ),
      exactInterval
        (fun t => walshArrayOperator ((Assemble.baseSeg (k := k) τ hτ).2 t))
        0 (Assemble.baseSeg (k := k) τ hτ).1
        (WithLp.toLp 2 (fun j : Fin (count (contractArity k) τ) => y j.val)) ⟨n, hn⟩ =
      idealRowEE (contractArity k) τ y n)
    (σ : Shape) (h : σ.level = 0 + 1) (hd : (walshBatchWidth k) ^ (0 + 1) ∣ σ.pref)
    (Hdec0 : ∀ (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ),
      idealRowEE (contractArity k) σ x n =
        (((List.finRange (contractArity k)).flatMap fun axis =>
            (List.finRange (walshBatchWidth k)).map fun role =>
              laneIdealStep (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)).foldl
          (fun y s => s y) x) n)
    (x : ℕ → ℂ) (n : ℕ) (hn : n < count (contractArity k) σ) :
    idealRowEE (contractArity k) σ x n =
      ((childLift (fun axis role =>
          ⟨(segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg 0
              (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
              (by
                have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                  (by simpa [h] using hd)
                simpa [descend, h] using hcd)).1,
           walshLanePlan (childLaneEmb σ (by omega) (by simpa [h] using hd) axis role)
             (segOfLevel (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg 0
               (descend (contractArity k) (walshBatchWidth k) axis σ) (by simp [descend, h])
               (by
                 have hcd := child_divisible (W := walshBatchWidth k) σ axis (by omega)
                   (by simpa [h] using hd)
                 simpa [descend, h] using hcd)).2⟩)).foldl
        (fun y seg => fun i => if hi : i < count (contractArity k) σ then
          (exactInterval (fun t => walshArrayOperator (seg.2 t)) 0 seg.1
            (WithLp.toLp 2 (fun j : Fin (count (contractArity k) σ) => y j.val)) ⟨i, hi⟩)
          else y i)
        x) n := by
  have Hchild0 : ChildExact k 0 := by
    intro τ hτ hdτ y a
    rw [segOfLevel_zero (walshBatchWidth_pos k) Assemble.baseSeg Assemble.stepSeg τ hτ hdτ]
    exact Hbase τ hτ y a.val a.isLt
  exact mStep_of_idealDecomp_at 0 σ h hd Hdec0 Hchild0 x n hn

/-- Unconditional level-1 arithmetic: `grow A 1 = A * grow A 0`
(the parent Walsh width at level 1 is `A` blocks of the level-0
width `2`; in general `2 ^ grow A (l+1) = (2 ^ grow A l) ^ A`). -/
theorem grow_one (A : ℕ) : grow A 1 = A * grow A 0 := by
  simp only [grow, pow_one, pow_zero]
  ring

/-- Unconditional: at parent level 1 every descended child has level 0. -/
theorem descend_level_of_level_one {A W : ℕ} (σ : Shape) (h : σ.level = 1)
    (axis : Fin A) : (descend A W axis σ).level = 0 := by
  simp [descend, h]

/-- Unconditional: the lane-volume split at parent level 1,
`W * count A (descend A W axis σ) = count A σ` under `W ∣ σ.pref`
(the `W` role-lanes of one axis child tile the parent bank). -/
theorem volume_one {A W : ℕ} (σ : Shape) (h : σ.level = 1)
    (hd : W ^ (0 + 1) ∣ σ.pref) (axis : Fin A) :
    W * count A (descend A W axis σ) = count A σ :=
  AdaptiveTape.LevelRecursion.volume_split_agenda σ (by omega)
    (by simpa [h] using hd) axis

end AdaptiveTape.MStepAttack

#print axioms AdaptiveTape.MStepAttack.mStep_of_idealDecomp
#print axioms AdaptiveTape.MStepAttack.mStep_zero_of_base_and_decomp
#print axioms AdaptiveTape.MStepAttack.exactFn_child_eq_laneIdeal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
