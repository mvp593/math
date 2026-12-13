/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile

/-! Explicit masked exchange (`03` §3, `04` §1): filter any ordered axis
list by the mask predicate and map `Gate.across`; no choice is used to
build the list. The run is `Compiles.twin (Both.partialSwap P)` once the
list is full, and both the list and its call trace fit in the number of
axes. All of `p k n m` vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeMask
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1200000
variable {p k n m : ℕ} (P : Axis p k → Prop) [DecidablePred P]

/-- The explicit masked-swap gate list over an ordered axis list `L`. -/
def maskGates (L : List (Axis p k)) : List (Gate p k n m) :=
  (L.filter P).map Gate.across

theorem run_filter_map_across (L : List (Axis p k)) (hnd : L.Nodup)
    (x : Addr p k n m) :
    Gate.run ((L.filter P).map Gate.across) x =
      Compiles.twin (Both.partialSwap (fun a => P a ∧ a ∈ L)) x := by
  revert hnd x
  induction L with
  | nil =>
    intro _ x
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;>
      simp [Compiles.twin, Both.partialSwap, Gate.run]
  | cons a L ih =>
    intro hnd x
    obtain ⟨haL, hndL⟩ := List.nodup_cons.mp hnd
    by_cases hPa : P a
    · have hf : ((a :: L).filter P).map (Gate.across (n := n) (m := m)) =
          (Gate.across (n := n) (m := m)) a ::
            (L.filter P).map (Gate.across (n := n) (m := m)) := by
        simp [List.filter_cons, hPa]
      rw [hf]
      show Gate.run ((L.filter P).map (Gate.across (n := n) (m := m)))
          (((Gate.across (n := n) (m := m)) a).step x) = _
      rw [ih hndL]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;>
        by_cases hta : t = a <;> by_cases hPt : P t <;> by_cases htL : t ∈ L <;>
        simp [Compiles.twin, Both.partialSwap, Gate.step, hta, hPt, htL, hPa, haL]
    · have hf : ((a :: L).filter P).map (Gate.across (n := n) (m := m)) =
          (L.filter P).map (Gate.across (n := n) (m := m)) := by
        simp [List.filter_cons, hPa]
      rw [hf, ih hndL]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;>
        by_cases hta : t = a <;> by_cases hPt : P t <;> by_cases htL : t ∈ L <;>
        simp [Compiles.twin, Both.partialSwap, hta, hPt, htL, hPa]

/-- For a full list `L` (every axis occurs), the masked list runs exactly
as the twin masked partial swap. -/
theorem run_maskGates (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) :
    Gate.run (maskGates (n := n) (m := m) P L) =
      Compiles.twin (n := n) (m := m) (Both.partialSwap (R := ZMod n) P) := by
  funext x
  unfold maskGates
  rw [run_filter_map_across P L hnd x]
  have he : (fun a => P a ∧ a ∈ L) = P := by
    funext a
    simp [hfull a]
  rw [he]

theorem length_maskGates_le_card (L : List (Axis p k)) (hnd : L.Nodup) :
    (maskGates (n := n) (m := m) P L).length ≤ Fintype.card (Axis p k) := by
  show ((L.filter P).map (Gate.across (n := n) (m := m))).length ≤ _
  rw [List.length_map]
  exact (List.length_filter_le P L).trans hnd.length_le_card

theorem trace_map_across_length (L : List (Axis p k)) :
    (Gate.trace (n := n) (m := m)
      (L.map (Gate.across (n := n) (m := m)))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hcons : Gate.trace (n := n) (m := m)
        ((a :: L).map (Gate.across (n := n) (m := m))) =
        ((Gate.across (n := n) (m := m)) a).calls ++
          Gate.trace (n := n) (m := m)
            (L.map (Gate.across (n := n) (m := m))) := rfl
    rw [hcons]
    simp [Gate.calls, ih]

theorem trace_length_maskGates_le_card (L : List (Axis p k)) (hnd : L.Nodup) :
    (Gate.trace (n := n) (m := m)
      (maskGates (n := n) (m := m) P L)).length ≤ Fintype.card (Axis p k) := by
  show (Gate.trace (n := n) (m := m)
      ((L.filter P).map (Gate.across (n := n) (m := m)))).length ≤ _
  rw [trace_map_across_length]
  exact (List.length_filter_le P L).trans hnd.length_le_card

/-- The explicit list also packages as a `Compiles` certificate at the
full axis count. -/
theorem compiles_maskGates (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) :
    Compiles (n := n) (m := m)
      (Compiles.twin (n := n) (m := m) (Both.partialSwap (R := ZMod n) P))
      (Fintype.card (Axis p k)) :=
  ⟨maskGates (n := n) (m := m) P L, run_maskGates P L hnd hfull,
    trace_length_maskGates_le_card P L hnd⟩

#print axioms run_maskGates
#print axioms length_maskGates_le_card
#print axioms trace_length_maskGates_le_card
#print axioms compiles_maskGates
end
end AdaptiveTape.NativeSite.AstraMint.StrokeMask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
