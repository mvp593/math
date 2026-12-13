/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckRun
import AdaptiveWalshVisitAxisProjection

/-! # Selected-chart projection of the full serial check fold

`p.serialChecks src` is, by definition, the flatMap over `serial p.k` of the
axis blocks `p.axes src (role a.1 (degree a.2))`.  The lane
`a₀ = (w, l)` occurs in `serial p.k` (it is a permutation of the finite
`lanes p.k`, via `serial_perm`), and it occurs exactly once (`lanes` is
`Finset.univ.toList`, hence nodup, and permutations preserve nodup).

This file proves, for that distinguished check lane `(w, degree l)`:

* `serialChecks_selectedChart`: the selected chart bank
  `selectedChart p (foldl (p.advance prog) (p.serialChecks src) x) w (degree l)`
  of the full serial fold is *exactly* the chart-coordinate fold
  (`chartStep`) over only the axes of `p.axes src (role w (degree l))`,
  starting from the selected input chart bank `selectedChart p x w (degree l)`.
  The proof is a block induction over the lane list: the distinguished
  block is handled by `foldl_selectedChart`
  (`AdaptiveWalshVisitAxisProjection`), and every other block leaves the
  selected chart bank unchanged (`foldl_projectionSlot_off`).

* `serialChecks_projectionSlot_on`: the pointwise form at
  `projectionSlot p.hl p.hd g t w (degree l) z`.

* `serialChecks_selectedChart_selected_only`: consequently the on-lane
  output depends only on the selected input lane; every other lane of the
  input bank is irrelevant.

* `serialChecks_projectionSlot_off` / `serialChecks_selectedChart_off`:
  off-check shifts are unchanged by the whole serial fold.  Precisely, for
  any shift `b'` with `b' ≠ degree l'` for every check degree `l'`
  (in particular whenever `walshRepairChecks p.k ≤ b'.val`), and any label
  `w'`, the slot at `(w', b')` after the full fold equals its input value. -/
namespace AdaptiveTape.SharedExecution.VisitCheckProjection

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint KernelPass
open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.SharedExecution AdaptiveTape.SharedExecution.VisitSplice
open AdaptiveTape.SharedExecution.VisitAxisProjection
open private lanes degree from AdaptiveWalshScheduledChecks

noncomputable section

variable {p : Parent} (prog : p.Programs) (src : CoreSource)
    {w : WalshFilmLabel p.k} {l : Fin (walshRepairChecks p.k)}

/-- Every visit of an axis block carries the block's role. -/
private theorem axes_role' (r : Fin (W p.k)) :
    ∀ v ∈ p.axes src r, v.2.2 = r := by
  intro v hv
  simp only [Parent.axes, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨a, rfl⟩ := hv
  rfl

/-- `degree` is injective: it is `Fin.castLE`, which preserves the value. -/
private theorem degree_injective {k : ℕ} {a b : Fin (walshRepairChecks k)}
    (h : degree a = degree b) : a = b :=
  Fin.ext (congrArg (fun x : Fin (walshShiftCount k) => x.val) h)

private theorem degree_val {k : ℕ} (a : Fin (walshRepairChecks k)) :
    (degree a).val = a.val := rfl

/-- A block whose lane is not the selected lane `(w, degree l)` leaves the
selected chart bank unchanged. -/
private theorem block_selectedChart_off (a : CheckLane p.k)
    (hne : (w, degree l) ≠ (a.1, degree a.2)) (y : p.Bank) :
    selectedChart p
        ((p.axes src (role a.1 (degree a.2))).foldl (p.advance prog) y) w (degree l) =
      selectedChart p y w (degree l) := by
  funext c
  obtain ⟨g, z, t⟩ := c
  exact foldl_projectionSlot_off prog (axes_role' src _) y hne g t z

/-- A flatMap of blocks none of which is the selected lane leaves the
selected chart bank unchanged. -/
private theorem flatMap_selectedChart_off (ls : List (CheckLane p.k))
    (hne : ∀ a ∈ ls, (w, degree l) ≠ (a.1, degree a.2)) (y : p.Bank) :
    selectedChart p
        ((ls.flatMap (fun a => p.axes src (role a.1 (degree a.2)))).foldl
          (p.advance prog) y) w (degree l) =
      selectedChart p y w (degree l) := by
  induction ls generalizing y with
  | nil => rfl
  | cons a ls ih =>
    rw [List.flatMap_cons, List.foldl_append,
      ih (fun a' ha' => hne a' (List.mem_cons_of_mem a ha')),
      block_selectedChart_off prog src a (hne a List.mem_cons_self) y]

/-- From pair-inequality of lanes to inequality of the `(w, degree l)` pair
against a block lane: if the pairs were equal, the check lanes would be
equal by injectivity of `degree`. -/
private theorem pair_ne_of_lane_ne {a : CheckLane p.k} (ha : a ≠ (w, l)) :
    (w, degree l) ≠ (a.1, degree a.2) := by
  intro h
  apply ha
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext h1.symm (degree_injective h2.symm)

/-- **Block-induction core (on-lane).** For any nodup lane list `ls`
containing `(w, l)`, the selected chart bank of the fold over the
flatMapped axis blocks depends only on the distinguished block, folded in
chart coordinates from the selected input chart bank. -/
private theorem flatMap_selectedChart_on (ls : List (CheckLane p.k))
    (hnd : ls.Nodup) (hmem : (w, l) ∈ ls) (y : p.Bank) :
    selectedChart p
        ((ls.flatMap (fun a => p.axes src (role a.1 (degree a.2)))).foldl
          (p.advance prog) y) w (degree l) =
      (p.axes src (role w (degree l))).foldl (fun Y v => chartStep p prog v Y)
        (selectedChart p y w (degree l)) := by
  induction ls generalizing y with
  | nil => simp at hmem
  | cons a ls ih =>
    obtain ⟨han, hndls⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.foldl_append]
    by_cases ha : a = (w, l)
    · subst ha
      rw [flatMap_selectedChart_off prog src]
      · exact foldl_selectedChart prog (axes_role' src _) y
      · intro a' ha' hpair
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨h1, h2⟩ := hpair
        have haa : a' = (w, l) := Prod.ext h1.symm (degree_injective h2.symm)
        exact han (haa ▸ ha')
    · have hmemls : (w, l) ∈ ls := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm ha
        · exact h
      rw [ih hndls hmemls,
        block_selectedChart_off prog src a (pair_ne_of_lane_ne ha) y]

/-- **Generic off-lane parking over a flatMap of blocks.** If no block lane
of `ls` is `(w', b')`, every slot of lane `(w', b')` is unchanged. -/
private theorem flatMap_projectionSlot_off (ls : List (CheckLane p.k))
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hne : ∀ a ∈ ls, (w', b') ≠ (a.1, degree a.2))
    (y : p.Bank)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Addr (A p.k) (H p.k p.s)) :
    ((ls.flatMap (fun a => p.axes src (role a.1 (degree a.2)))).foldl
        (p.advance prog) y) (projectionSlot p.hl p.hd g t w' b' z) =
      y (projectionSlot p.hl p.hd g t w' b' z) := by
  induction ls generalizing y with
  | nil => rfl
  | cons a ls ih =>
    rw [List.flatMap_cons, List.foldl_append,
      ih (fun a' ha' => hne a' (List.mem_cons_of_mem a ha'))]
    exact foldl_projectionSlot_off prog (axes_role' src _) y
      (hne a List.mem_cons_self) g t z

/-- `lanes p.k` is nodup: it is the `Finset.univ` list. -/
private theorem lanes_nodup (k : ℕ) : (lanes k).Nodup :=
  Finset.nodup_toList _

/-- Every check lane lies in `lanes p.k`. -/
private theorem mem_lanes (a : CheckLane p.k) : a ∈ lanes p.k := by
  simp [lanes]

/-- `serial p.k` is nodup, by `serial_perm` and nodup of `lanes`. -/
private theorem serial_nodup (k : ℕ) : (serial k).Nodup :=
  (serial_perm k).nodup_iff.mpr (lanes_nodup k)

/-- Every check lane lies in `serial p.k`, by `serial_perm`. -/
private theorem mem_serial (a : CheckLane p.k) : a ∈ serial p.k :=
  (serial_perm p.k).mem_iff.mpr (mem_lanes a)

/-- **Main formula (selected chart).** The selected chart bank of the
output of the full `serialChecks` fold at label `w` and shift `degree l`
is exactly the chart-coordinate fold over only the axes
`p.axes src (role w (degree l))`, starting from the selected chart bank
of the input. -/
theorem serialChecks_selectedChart (x : p.Bank) :
    selectedChart p ((p.serialChecks src).foldl (p.advance prog) x) w (degree l) =
      (p.axes src (role w (degree l))).foldl (fun Y v => chartStep p prog v Y)
        (selectedChart p x w (degree l)) := by
  show selectedChart p
      (((serial p.k).flatMap (fun a => p.axes src (role a.1 (degree a.2)))).foldl
        (p.advance prog) x) w (degree l) = _
  exact flatMap_selectedChart_on prog src _ (serial_nodup p.k) (mem_serial (w, l)) x

/-- **Pointwise form.** Reading the full serial fold output at a selected
projection slot equals reading the chart-coordinate axis fold at the
corresponding chart address. -/
theorem serialChecks_projectionSlot_on (x : p.Bank)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Addr (A p.k) (H p.k p.s)) :
    ((p.serialChecks src).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w (degree l) z) =
      ((p.axes src (role w (degree l))).foldl (fun Y v => chartStep p prog v Y)
        (selectedChart p x w (degree l))) (g, z, t) :=
  congrFun (serialChecks_selectedChart prog src x) (g, z, t)

/-- **Selected input only.** If two input banks agree on every
`(w, degree l)` slot, their full serial-fold outputs agree on the
`(w, degree l)` lane: every other lane is irrelevant. -/
theorem serialChecks_selectedChart_selected_only {x y : p.Bank}
    (hxy : selectedChart p x w (degree l) = selectedChart p y w (degree l)) :
    selectedChart p ((p.serialChecks src).foldl (p.advance prog) x) w (degree l) =
      selectedChart p ((p.serialChecks src).foldl (p.advance prog) y) w (degree l) := by
  rw [serialChecks_selectedChart prog src x, serialChecks_selectedChart prog src y, hxy]

/-- **Off-check shifts unchanged (pointwise).** For any label `w'` and any
shift `b'` that is not `degree l'` for any check degree `l'`, the slot at
`(w', b')` is unchanged by the full serial fold. -/
theorem serialChecks_projectionSlot_off (x : p.Bank)
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hb : ∀ l' : Fin (walshRepairChecks p.k), b' ≠ degree l')
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Addr (A p.k) (H p.k p.s)) :
    ((p.serialChecks src).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w' b' z) =
      x (projectionSlot p.hl p.hd g t w' b' z) := by
  show (((serial p.k).flatMap (fun a => p.axes src (role a.1 (degree a.2)))).foldl
      (p.advance prog) x) (projectionSlot p.hl p.hd g t w' b' z) = _
  refine flatMap_projectionSlot_off prog src _ ?_ x g t z
  intro a _ hpair
  simp only [Prod.mk.injEq] at hpair
  exact hb a.2 hpair.2

/-- **Off-check shifts unchanged (chart form).** The selected chart bank
at an off-check shift `b'` is unchanged by the full serial fold. -/
theorem serialChecks_selectedChart_off (x : p.Bank)
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hb : ∀ l' : Fin (walshRepairChecks p.k), b' ≠ degree l') :
    selectedChart p ((p.serialChecks src).foldl (p.advance prog) x) w' b' =
      selectedChart p x w' b' := by
  funext c
  obtain ⟨g, z, t⟩ := c
  exact serialChecks_projectionSlot_off prog src x hb g t z

/-- **Val criterion for off-check shifts.** Any shift with
`walshRepairChecks p.k ≤ b'.val` is off-check, hence unchanged. -/
theorem serialChecks_projectionSlot_off_of_val (x : p.Bank)
    {w' : WalshFilmLabel p.k} {b' : Fin (walshShiftCount p.k)}
    (hb : walshRepairChecks p.k ≤ b'.val)
    (g : Fin (groups (W p.k) p.s)) (t : Fin p.s.suff)
    (z : Addr (A p.k) (H p.k p.s)) :
    ((p.serialChecks src).foldl (p.advance prog) x)
        (projectionSlot p.hl p.hd g t w' b' z) =
      x (projectionSlot p.hl p.hd g t w' b' z) := by
  apply serialChecks_projectionSlot_off prog src x _ g t z
  intro l' hl'
  have hv : b'.val = (degree l').val := congrArg Fin.val hl'
  rw [degree_val] at hv
  exact absurd hv (by have := l'.isLt; omega)

#print axioms serialChecks_selectedChart
#print axioms serialChecks_projectionSlot_on
#print axioms serialChecks_selectedChart_selected_only
#print axioms serialChecks_projectionSlot_off
#print axioms serialChecks_selectedChart_off
#print axioms serialChecks_projectionSlot_off_of_val
end
end AdaptiveTape.SharedExecution.VisitCheckProjection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
