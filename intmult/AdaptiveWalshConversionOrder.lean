/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalCore
import AdaptiveWalshScheduledChecks
import AdaptiveWalshScheduledInverse

/-! # Exact chronological conversion order (PRE-rank erasure)

Verdict, read off the actual definitions:

* `emitOps` (`AdaptiveWalshFreeSourceFactor`) on `q :: qs` first runs
  `emitOps qs` (the tail), then `emitOp q`.  Hence an instruction list is
  executed in *reverse* list order.  This is the same convention as
  `sourcePlan` (a `foldr` of `Plan.seq`) and `convert`.

* `axes k = ((List.finRange (A k)).map SourceOp.child).reverse`
  (`AdaptiveWalshScheduledChecks`).  Executing `axes k` through `emitOps`
  therefore runs the children in *plain* `List.finRange (A k)` order:
  the `.reverse` in `axes` and the reverse execution in `emitOps` cancel.

* `scheduledCheckLedger k = (lanes k).flatMap fun a =>
    (List.finRange (A k)).map fun t => (a.1, a.2, t)`, and `lanes k` is
  `(Finset.univ : Finset (Lane k)).toList`.  `convert` conses lanes in that
  order and, per lane, runs one `emitOps … (axes k)` block.  So the
  chronological per-lane axis trace is exactly `List.finRange (A k)`,
  *not* its reverse — even though `axes_plan` shows the resulting *plan*
  is `fullConversion (List.finRange (A k)).reverse`.  (The two plan orders
  coincide as matrices by `axes_order_independent`, but the emitted
  request order does not involve that coincidence.)

* `physicalCore`'s check block `c src =
    (scheduledCheckLedger k).map (fun q => (src, q.2.2,
      role q.1 (q.2.1.castLE (Nat.div_le_self ..))))`
  is therefore *already* in chronological order: for each of the four
  check sources (`checkPX`, `checkX`, `inverseZ`, `inverseFZ`) it emits,
  lane by lane in `lanes k` order, axes `0, 1, …, A k - 1`.
  No `.reverse` correction is needed — but the naive reading
  "`axes` is reversed, so the ledger must be reversed" is wrong, because
  it forgets that `emitOps` itself executes backwards.

* Both `scheduledChecks` and `scheduledInverse` are literally
  `convert … (lanes k)`, so the same trace holds for the forward checks
  and for both inverse passes.  `convert_calls`/`emitOps_calls` only
  record the rank erasure `fun _ => (1,0)`; the theorems below keep the
  axis/role data before that erasure.
-/

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open private emitOps emitOps_calls Bank sh from AdaptiveWalshFreeSourceFactor
open private convert convert_calls axes lanes degree State from AdaptiveWalshScheduledChecks

noncomputable section
variable {k : ℕ} {I : Type} {precision : ℕ}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)

/-- Lane abbreviation (private in the source file). -/
abbrev LaneOrder := WalshFilmLabel k × Fin (walshRepairChecks k)

/-- The per-lane instruction spine used by `convert`. -/
theorem axes_eq_reverse_finRangeChild :
    axes k = ((List.finRange (A k)).map SourceOp.child).reverse := rfl

/-- Execution order of `sourceAxes` through `emitOps`: the tail runs first,
so `sourceAxes (q :: qs)` emits `sourceAxes qs` before the head axis. -/
theorem sourceAxes_cons_execution {A : ℕ} (q : SourceOp A) (qs : List (SourceOp A)) :
    sourceAxes (q :: qs) = sourceAxes qs ++
      (match q with | .child a => [a] | _ => []) := by
  simp only [sourceAxes, List.reverse_cons, List.filterMap_append,
    List.filterMap_cons]
  cases q <;> simp

/-- Chronological axis trace of `emitOps` on a list of child ops is the
reverse of the list: this is the `emitOps` tail-first execution made
visible before rank erasure. -/
theorem emitOps_child_axes_trace (hs : ((agenda mask).get j).level = 1)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (ax : List (Fin (A k))) (x : Bank (I := I) (precision := precision) mask j) :
    (emitOps mask j hs w b (ax.map SourceOp.child) x).code.calls =
      ax.reverse.map (fun _ => (1, 0)) := by
  induction ax with
  | nil => simp [emitOps_calls, sourceAxes]
  | cons a ax ih =>
    rw [emitOps_calls, ih] at *
    simp only [sourceAxes, List.map_cons, List.reverse_cons, List.filterMap_cons,
      List.filterMap_append, List.map_append]
    simp

/-- The conversion spine `axes k` executes in plain `finRange` order:
`axes`'s `.reverse` cancels `emitOps`' tail-first execution. -/
theorem emitOps_axes_trace (hs : ((agenda mask).get j).level = 1)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitOps mask j hs w b (axes k) x).code.calls =
      (List.finRange (A k)).map (fun _ => (1, 0)) := by
  have h := emitOps_child_axes_trace mask j hs w b ((List.finRange (A k)).reverse) x
  rw [List.reverse_reverse] at h
  rw [axes_eq_reverse_finRangeChild, List.map_reverse] at *
  exact h

/-- PRE-rank-erasure trace of one conversion lane: axis `t` in ascending
`finRange` order, all at the lane's single role `role w (degree l)`. -/
theorem emitOps_axes_requests (hs : ((agenda mask).get j).level = 1)
    (w : WalshFilmLabel k) (l : Fin (walshRepairChecks k))
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitOps mask j hs w (degree l) (axes k) x).code.calls =
      ((List.finRange (A k)).map fun t =>
        (t, role w (degree l))).map (fun _ => (1, 0)) := by
  rw [emitOps_axes_trace mask j hs w (degree l) x]
  simp only [List.map_map]
  rfl

/-- Corrected/verified chronological ledger, axis componentwise: processing
the lanes of `convert` in list order yields, per lane, the ascending
`finRange` axes.  This is definitionally `scheduledCheckLedger`, but here
derived from `emitOps` execution rather than assumed. -/
theorem convert_axes_trace (hs : ((agenda mask).get j).level = 1)
    (rs : List (LaneOrder)) (x : State (I := I) mask j) :
    (convert mask j hs rs x).code.calls =
      (rs.flatMap fun a =>
        (List.finRange (A k)).map fun t => (a.1, a.2, t)).map
          (fun _ => (1, 0)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons a rs ih =>
    simp only [convert, Pass.thenDo, WalshOpenPiece.calls, List.flatMap_cons,
      List.map_append]
    rw [emitOps_axes_trace mask j hs a.1 (degree a.2) x, ih]
    simp only [List.map_map, Function.comp_def]

/-- The full forward-check conversion executes exactly the ledger trace:
lane order is `lanes k`, axes ascend in `finRange` order per lane. -/
theorem scheduledChecks_order (hs : ((agenda mask).get j).level = 1)
    (x : State (I := I) mask j) :
    (scheduledChecks mask j hs x).code.calls =
      (scheduledCheckLedger k).map (fun _ => (1, 0)) := by
  unfold scheduledChecks scheduledCheckLedger
  exact convert_axes_trace mask j hs (lanes k) _

/-- The inverse conversion is the same `convert (lanes k)`, hence the same
chronological trace (no extra reversal for the inverse direction). -/
theorem scheduledInverse_order (hs : ((agenda mask).get j).level = 1)
    (x : State (I := I) mask j) :
    (scheduledInverse mask j hs x).code.calls =
      (scheduledCheckLedger k).map (fun _ => (1, 0)) := by
  unfold scheduledInverse scheduledCheckLedger
  exact convert_axes_trace mask j hs (lanes k) x

/-- Filter of a lane list to one lane: exactly one `finRange` block if the
lane occurs (the lists used here are `Nodup`), else empty. -/
theorem filter_lane_block {rs : List (LaneOrder)} (hn : rs.Nodup)
    (w : WalshFilmLabel k) (l : Fin (walshRepairChecks k)) :
    (rs.flatMap fun a => (List.finRange (A k)).map fun t => (a.1, a.2, t)).filter
        (fun q => q.1 = w ∧ q.2.1 = l) =
      if (w, l) ∈ rs then (List.finRange (A k)).map fun t => (w, l, t) else [] := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have hn' := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.filter_append, ih hn'.2]
    by_cases h : a = (w, l)
    · subst a
      have hf : ((List.finRange (A k)).map fun t => ((w, l).1, (w, l).2, t)).filter
          (fun q => q.1 = w ∧ q.2.1 = l) =
          (List.finRange (A k)).map fun t => (w, l, t) := by
        rw [List.filter_map, List.filter_eq_self.mpr (fun t _ => by simp)]
      rw [hf]
      simp [hn'.1]
    · have hne : ¬ (a.1 = w ∧ a.2 = l) := by
        rintro ⟨h1, h2⟩
        exact h (Prod.ext h1 h2)
      have hf : ((List.finRange (A k)).map fun t => (a.1, a.2, t)).filter
          (fun q => q.1 = w ∧ q.2.1 = l) = [] := by
        rw [List.filter_map]
        have : (List.finRange (A k)).filter
            (fun t => ((a.1, a.2, t).1 = w ∧ (a.1, a.2, t).2.1 = l)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t _
          simp only [decide_eq_true_eq]
          exact fun hh => hne ⟨hh.1, hh.2⟩
        simp only [Function.comp_def]
        rw [this]
        rfl
      have hmem : (w, l) ∈ a :: rs ↔ (w, l) ∈ rs := by
        simp only [List.mem_cons]
        exact ⟨fun hh => hh.resolve_left (fun hh => h hh.symm), Or.inr⟩
      rw [hf]
      by_cases hm : (w, l) ∈ rs
      · have h1 : (w, l) ∈ a :: rs := hmem.mpr hm
        simp only [h1, hm, ↓reduceIte, List.nil_append]
      · have h1 : (w, l) ∉ a :: rs := fun hh => hm (hmem.mp hh)
        simp only [h1, hm, ↓reduceIte, List.nil_append]

/-- PRE-rank axis/role trace of the ledger itself, per label/degree:
the block for lane `(w, l)` is `[(w, l, t) | t ∈ finRange]`
in ascending `t` order — *not* reversed. -/
theorem scheduledCheckLedger_block (w : WalshFilmLabel k)
    (l : Fin (walshRepairChecks k)) :
    (scheduledCheckLedger k).filter (fun q => q.1 = w ∧ q.2.1 = l) =
      (List.finRange (A k)).map fun t => (w, l, t) := by
  unfold scheduledCheckLedger lanes
  rw [filter_lane_block (Finset.nodup_toList _) w l]
  simp

/-- One `physicalCore` check block, named. -/
abbrev checkBlock (src : CoreSource) (k : ℕ) : List (CoreVisit k) :=
  (scheduledCheckLedger k).map (fun q =>
    (src, q.2.2, role q.1 (q.2.1.castLE (Nat.div_le_self ..))))

/-- Chronological form of a check block: lane by lane (in `lanes k` order),
axes in ascending `finRange` order, every entry at role
`role w (degree l)` for its lane `(w, l)`.  Hence the `physicalCore`
check blocks are already in chronological conversion order; no reversal
correction is needed. -/
theorem checkBlock_flatMap (src : CoreSource) :
    checkBlock src k =
      (lanes k).flatMap fun a => (List.finRange (A k)).map fun t =>
        (src, t, role a.1 (degree a.2)) := by
  unfold checkBlock scheduledCheckLedger
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [List.map_map]
  rfl

/-- The four check blocks of `physicalCore`, concatenated, in exact
chronological order (PRE-rank erasure): sources in
`checkPX, checkX, inverseZ, inverseFZ` order; within each source, lanes
in `lanes k` order; within each lane, axes ascending. -/
theorem physicalCore_checks_ordered :
    checkBlock .checkPX k ++ checkBlock .checkX k ++
        checkBlock .inverseZ k ++ checkBlock .inverseFZ k =
      [CoreSource.checkPX, CoreSource.checkX,
        CoreSource.inverseZ, CoreSource.inverseFZ].flatMap fun src =>
        (lanes k).flatMap fun a => (List.finRange (A k)).map fun t =>
          (src, t, role a.1 (degree a.2)) := by
  simp only [checkBlock_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

#print axioms emitOps_child_axes_trace
#print axioms emitOps_axes_trace
#print axioms convert_axes_trace
#print axioms scheduledChecks_order
#print axioms scheduledInverse_order
#print axioms scheduledCheckLedger_block
#print axioms checkBlock_flatMap
#print axioms physicalCore_checks_ordered
#print axioms emitOps_axes_requests

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
