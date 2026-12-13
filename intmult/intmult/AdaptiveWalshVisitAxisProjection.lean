/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitActionSlot
import AdaptiveWalshVisitAxisRun

/-! # Exact recurrence for `projectionSlot` reads of the axis fold

Let `p` be a (nonterminal, any positive level) `Parent`, `src` a core
source, and `role w b` the selected lane.  The axis block executes
`p.axes src (role w b) = [(src, a, role w b) | a ∈ finRange (A p.k)]`
by folding `p.advance prog` over the initial bank `x`.

This file proves, at general positive depth (only `p.hl : 0 < p.s.level`
and `p.hd` are used):

* on the selected lane, the read of the final fold at
  `projectionSlot p.hl p.hd g t w b z` is exactly a fold, over the same
  visit list, of child `walshArrayRecords` steps read in chart
  coordinates (`visitChart p.hl axis`), starting from the chart bank
  `c ↦ x (projectionSlot … c w b …)` — i.e. from the selected input
  slots only (`foldl_projectionSlot_on`, and its `p.axes` form
  `axes_projectionSlot_on`);
* consequently the final selected-lane read does not depend on any
  bank entries outside the selected lane (`axes_projectionSlot_on_selected_only`);
* every other lane `(w', b') ≠ (w, b)` is unchanged by the whole fold
  (`foldl_projectionSlot_off`, `axes_projectionSlot_off`).

The one-step identities are `VisitProjection.site_slot_records` and
`VisitProjection.site_slot_records_off`; the content here is the fold
bookkeeping over an arbitrary list of visits all carrying the selected
role, specialised to `p.axes src (role w b)`. -/
namespace AdaptiveTape.SharedExecution.VisitAxisProjection

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion KernelPass OAI.LinearAlgebra.FiniteFourier
open AdaptiveTape.SharedExecution AdaptiveTape.SharedExecution.VisitSplice

noncomputable section

variable {p : Parent}

/-- Chart coordinates of a bank: `(g, z, t)` ranges over
`Fin (groups …) × Addr … × Fin s.suff`, independently of the axis. -/
abbrev ChartBank (p : Parent) :=
  Fin (groups (W p.k) p.s) × Addr (A p.k) (H p.k p.s) × Fin p.s.suff → Record p.k

/-- The selected-lane chart bank of a parent bank `y` for role `role w b`:
only the `(w, b)` slots of `y` are read. -/
def selectedChart (p : Parent) (y : p.Bank) (w : WalshFilmLabel p.k)
    (b : Fin (walshShiftCount p.k)) : ChartBank p :=
  fun c => y (projectionSlot p.hl p.hd c.1 c.2.2 w b c.2.1)

/-- One child step in chart coordinates: reindex the chart bank to the
child bank of this visit's axis via `visitChart … |>.symm`, run the
child `walshArrayRecords`, and read at `visitChart … c`.  The child indices
are written as `Fin (p.site v).N` (the type of `prog v`) and transported to
the `descend` count of `visitChart` by `Fin.cast` along `rfl`. -/
def chartStep (p : Parent) (prog : p.Programs) (v : CoreVisit p.k)
    (Y : ChartBank p) : ChartBank p :=
  fun c => (prog v).run
    (fun j : Fin (p.site v).N =>
      Y ((visitChart p.hl v.2.1).symm (Fin.cast rfl j)))
    (Fin.cast rfl (visitChart p.hl v.2.1 c))

/-- **One-step on-lane chart identity.** After one `advance` along a visit
of role `role w b`, the selected chart bank is the chart step applied to
the previous selected chart bank. -/
theorem advance_selectedChart (prog : p.Programs) (v : CoreVisit p.k)
    (hv : v.2.2 = role w b) (y : p.Bank) :
    selectedChart p (p.advance prog y v) w b = chartStep p prog v (selectedChart p y w b) := by
  funext c
  obtain ⟨g, z, t⟩ := c
  -- RHS input: `fun j => y (slot ((visitChart …).symm (cast j)))`; by
  -- `visitChart_read` this is `y ∘ (p.site v).emb`.
  have hin : (fun j : Fin (p.site v).N =>
        selectedChart p y w b ((visitChart p.hl v.2.1).symm (Fin.cast rfl j))) =
      y ∘ (p.site v).emb := by
    funext j
    have hj := visitChart_read p.hl p.hd v.2.1
      (((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).1)
      (((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).2.2) w b
      (((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).2.1)
    rw [show visitChart p.hl v.2.1
        ((((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).1),
          (((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).2.1),
          (((visitChart p.hl v.2.1).symm (Fin.cast rfl j)).2.2)) = Fin.cast rfl j from
        Equiv.apply_symm_apply _ _] at hj
    show y (projectionSlot p.hl p.hd _ _ w b _) = y ((p.site v).emb j)
    rw [← hj]
    congr 1
    show childLaneEmb p.s p.hl p.hd v.2.1 (role w b) (Fin.cast rfl j) = (p.site v).emb j
    rw [← hv]
    rfl
  have hstep := VisitProjection.action_slot (p := p.site v) hv (prog v) y g t z
  show (p.advance prog y v) (projectionSlot p.hl p.hd g t w b z) =
    (prog v).run
      (fun j : Fin (p.site v).N =>
        selectedChart p y w b ((visitChart p.hl v.2.1).symm (Fin.cast rfl j)))
      (Fin.cast rfl (visitChart p.hl v.2.1 (g, z, t)))
  rw [hin]
  exact hstep.symm

/-- **Fold recurrence on the selected lane.** For any visit list all of
whose visits carry role `role w b`, the selected chart bank of the
`foldl (p.advance prog)` result is the chart-coordinate fold of child
`walshArrayRecords` steps from the selected input chart bank. -/
theorem foldl_selectedChart (prog : p.Programs) {vs : List (CoreVisit p.k)}
    (hvs : ∀ v ∈ vs, v.2.2 = role w b) (y : p.Bank) :
    selectedChart p (vs.foldl (p.advance prog) y) w b =
      vs.foldl (fun Y v => chartStep p prog v Y) (selectedChart p y w b) := by
  induction vs generalizing y with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih (fun u hu => hvs u (List.mem_cons_of_mem v hu)),
      List.foldl_cons, advance_selectedChart prog v (hvs v List.mem_cons_self) y]

/-- Pointwise form at a projection slot. -/
theorem foldl_projectionSlot_on (prog : p.Programs) {vs : List (CoreVisit p.k)}
    (hvs : ∀ v ∈ vs, v.2.2 = role w b) (y : p.Bank)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    (vs.foldl (p.advance prog) y) (projectionSlot p.hl p.hd g t w b z) =
      (vs.foldl (fun Y v => chartStep p prog v Y) (selectedChart p y w b)) (g, z, t) :=
  congrFun (foldl_selectedChart prog hvs y) (g, z, t)

/-- **Fold parking off the selected lane.** Every other label/shift slot
is unchanged by each step, hence by the whole fold. -/
theorem foldl_projectionSlot_off (prog : p.Programs) {vs : List (CoreVisit p.k)}
    (hvs : ∀ v ∈ vs, v.2.2 = role w b) (y : p.Bank)
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hne : (w', b') ≠ (w, b))
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    (vs.foldl (p.advance prog) y) (projectionSlot p.hl p.hd g t w' b' z) =
      y (projectionSlot p.hl p.hd g t w' b' z) := by
  induction vs generalizing y with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih (fun u hu => hvs u (List.mem_cons_of_mem v hu))]
    exact VisitProjection.action_off (p := p.site v)
      (hvs v List.mem_cons_self) (prog v) y w' b' hne g t z

variable (src : CoreSource) {w : WalshFilmLabel p.k} {b : Fin (walshShiftCount p.k)}

private theorem axes_role (src : CoreSource) :
    ∀ v ∈ p.axes src (role w b), v.2.2 = role w b := by
  intro v hv
  simp only [Parent.axes, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨a, rfl⟩ := hv
  rfl

/-- **Exact recurrence for the axis fold, selected lane.** The final
`foldl p.advance` over `p.axes src (role w b)` read at
`projectionSlot … w b …` equals the chart-coordinate fold of the child
`walshArrayRecords` steps, from the selected input chart bank only. -/
theorem axes_projectionSlot_on (prog : p.Programs) (x : p.Bank)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    ((p.axes src (role w b)).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w b z) =
      ((p.axes src (role w b)).foldl (fun Y v => chartStep p prog v Y)
        (selectedChart p x w b)) (g, z, t) :=
  foldl_projectionSlot_on prog (axes_role src) x g t z

/-- **Selected input only.** If two banks agree on every `(w, b)` slot,
the final axis-fold reads on the `(w, b)` lane agree. -/
theorem axes_projectionSlot_on_selected_only (prog : p.Programs) {x y : p.Bank}
    (hxy : ∀ (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
      (z : Addr (A p.k) (H p.k p.s)),
      x (projectionSlot p.hl p.hd g t w b z) = y (projectionSlot p.hl p.hd g t w b z))
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    ((p.axes src (role w b)).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w b z) =
      ((p.axes src (role w b)).foldl (p.advance prog) y)
        (projectionSlot p.hl p.hd g t w b z) := by
  rw [axes_projectionSlot_on src prog x g t z, axes_projectionSlot_on src prog y g t z]
  have hsel : selectedChart p x w b = selectedChart p y w b := by
    funext ⟨g', z', t'⟩
    exact hxy g' t' z'
  rw [hsel]

/-- **All other lanes unchanged by the axis fold.** -/
theorem axes_projectionSlot_off (prog : p.Programs) (x : p.Bank)
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hne : (w', b') ≠ (w, b))
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff) (z : Addr (A p.k) (H p.k p.s)) :
    ((p.axes src (role w b)).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w' b' z) =
      x (projectionSlot p.hl p.hd g t w' b' z) :=
  foldl_projectionSlot_off prog (axes_role src) x hne g t z

end

#print axioms advance_selectedChart
#print axioms foldl_selectedChart
#print axioms foldl_projectionSlot_on
#print axioms foldl_projectionSlot_off
#print axioms axes_projectionSlot_on
#print axioms axes_projectionSlot_on_selected_only
#print axioms axes_projectionSlot_off
end AdaptiveTape.SharedExecution.VisitAxisProjection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
