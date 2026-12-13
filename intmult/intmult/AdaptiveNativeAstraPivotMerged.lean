/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotWalk
import AdaptiveNativeAstraPivotSchedule

/-! Full sparse row interpreter + emitted gates with a shared prepare and
shared restore. Every data-dependent arithmetic step is the result field
of a Rows.Row (and hence has the uniform `Recipe.Request.uniform` task).
Spectator dimensions are retained in all of the row streams. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute StageScript
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {p k m f d G S n : ℕ} [Fact p.Prime] (h : Capacity p k f m G S = n) (hp : 2 < p)

def back (op : Op p k m) (z : Fin n) :=
  let u := (layout h).symm z
  loc h u.1 u.2.1 (Gate.run (Gate.back (Pin.emit hp f op)) u.2.2)

theorem back_at (g : Fin G) (s : Fin S) (op : Op p k m) (x : Addr p k (2^f) m) :
    back h hp op (loc h g s x) = loc h g s ((Pin.route hp k m f op).symm x) := by
  change back h hp op (layout h (g,s,x)) = _
  simp only [back,Equiv.symm_apply_apply,Pin.run_undo]

variable (a : Vec p d →+ Vec p d) (b : Fin m → Vec p d →+ Vec p d)

def merged (h : Capacity p k f m G S = n) (hp : 2 < p)
    (a : Vec p d →+ Vec p d) (b : Fin m → Vec p d →+ Vec p d) :=
  walk (back h hp) (plan p k a b) (all a b).some

theorem merged_at (Y : Lbl p k → Fin n → Vec p d) (v : Lbl p k) (g : Fin G) (s : Fin S)
    (x : Addr p k (2^f) m) : merged h hp a b Y v (loc h g s x) =
    a (Y v (loc h g s x)) + ∑ j, b j (Y v (loc h g s (Q j x))) := by
  unfold merged
  rw [walk_eq (back h hp) (Pin.route hp k m f) (loc h g s) (back_at h hp g s)]
  let A := Pin.charts hp k m f
  let X := fun w t => Y w (loc h g s t)
  refine (eval_stage (select p k).row (select p k).col A X (select p k).middle
    (factor p k) a b v x).trans ?_
  exact congrArg (a (X v x) + ·) (Finset.sum_congr rfl (fun j _ =>
    congrArg (b j ∘ X v) (pivot _ (prime_unit hp f) (Fact.out : p.Prime).pos j v x)))

theorem merged_eq (Y : Lbl p k → Fin n → Vec p d) (v : Lbl p k) (z : Fin n) :
    merged h hp a b Y v z = a (Y v z) + ∑ j, b j (Y v ((NativeFourier.Axis.band h).Q j z)) := by
  obtain ⟨g,s,x,rfl⟩ := loc_surj h z
  rw [merged_at]; simp only [loc_Q]
end
#print axioms back_at
#print axioms merged_eq
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
