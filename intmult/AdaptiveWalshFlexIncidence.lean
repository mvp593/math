/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCross
import AdaptiveWalshFlexProduct

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Digits Tests
open private p queries_eq from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
variable {k : ℕ} {X : Type} {P : X → Parent} {r : Regime X} {f : (i : X) → Rect (P i).k}

def labels (s : Bool) (u : Rect k) := (Gather.labels k).filter fun v =>
  decide (if s then v ∈ bitSources u.val else v ∈ bitTargets u.val)

theorem select_eq (s : Bool) (u : Rect k) : AstraPredict.collect s (fixedFrame u,Gather.inventory k) =
    (labels s u).map Gather.key := by
  unfold Gather.inventory labels
  generalize Gather.labels k = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have e := Bool.eq_iff_iff.mpr (show accepts s (fixedFrame u,encode v) = true ↔
        decide (if s then v ∈ bitSources u.val else v ∈ bitTargets u.val) = true by
      rw [decide_eq_true_eq]; exact accepts_fixed u v s)
    simp only [AstraPredict.collect,polyPush,List.map_cons,List.flatten_cons] at ih ⊢
    rw [ih,AstraPredict.gate]
    simp only [e,List.filter_cons]
    cases decide (if s then v ∈ bitSources u.val else v ∈ bitTargets u.val) <;> simp

abbrev Code4 := Tally × Tally × Tally × Tally

def code (z : Cross k) : Code4 := (tally z.1.val,Gather.key z.src,Gather.key z.dst,tally z.shift.val)

theorem program_has (b : Environment r P) (frame : r.Has (fun i => fixedFrame (f i))) :
    r.Has (fun i => (program (f i)).map code) := by
  have sel (s : Bool) : r.Has (fun i => (labels s (f i)).map Gather.key) := by
    have z := (frame.pair (b.atWidth Gather.inventory_has)).thenDo (collect_poly s)
    simp only [select_eq] at z
    exact z
  have qs : r.Has (fun i => tally (walshQueryCount (P i).k)) := b.atWidth Mint.queries
  have sh : r.Has (fun i => tally (walshShiftCount (P i).k)) := b.atWidth Mint.shifts
  have q := qs.thenDo Iter.poly_line
  have t := sh.thenDo Iter.poly_line
  simp only [← queries_eq,Iter.lined,List.ofFn_eq_map] at q
  simp only [Iter.lined,List.ofFn_eq_map] at t
  have w := product_has (fun i => labels false (f i)) (fun i => List.finRange (walshShiftCount (P i).k))
    (fun _ => Gather.key) (fun _ j => tally j.val) (sel false) t
  have v := product_has (fun i => labels true (f i)) _ (fun _ => Gather.key) _ (sel true) w
  have all := product_has (fun i => List.finRange (p (P i).k+1)) _ (fun _ j => tally j.val) _ q v
  simp only [labels,Bool.false_eq_true,↓reduceIte] at all
  exact all

#print axioms program_has
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Cross
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
