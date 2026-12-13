/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRecipe

/-! Actual clock and query accumulation before the destination undo.
Only the (m+1)d prescribed terms are read; the scalar coefficient is one
entry of the fixed row action, never a function of the input columns. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {p d K : ℕ} [Fact p.Prime] {A L B J : Type} [DecidableEq L] [Fintype B] [Fintype J]

def unit (s : Fin d) : Vec p d := fun i => if i = s then 1 else 0

theorem expand (F : Vec p d →+ Vec p d) (x : Vec p d) (t : Fin d) :
    (∑ i, (F (unit i)) t * x i) = (F x) t := by
  have he : (∑ i, x i • unit i : Vec p d) = x := by funext i; simp [unit,Finset.sum_apply,mul_ite]
  have h := congrArg (fun z => F z t) he
  simp only [map_sum,ZMod.map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [mul_comm (x _)] using h

theorem sumRows (src : J → A) (F : J → Vec p d →+ Vec p d) (t : Fin d)
    (h : Fintype.card J * d ≤ K) : Line K (fun X => ∑ j, F j (X (src j)) t) := by
  refine line (fun a : J × Fin d => (src a.1,a.2)) (fun a => F a.1 (unit a.2) t)
    (by simpa) ?_
  intro X; rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => expand (F j) (X (src j)) t

theorem accumulate (r : B → Rectangle L) (a : Vec p d →+ Vec p d) (F : J → Vec p d →+ Vec p d)
    (h : (Fintype.card J + 1) * d ≤ K) : Can K (sumQueries r a F) := by
  apply can
  rintro (w|e) t
  · let src : Option J → (L ⊕ J × L) ⊕ J × Endpoint r true := fun j =>
      j.elim (.inl (.inl w)) (fun i => .inl (.inr (i,w)))
    have he := sumRows src (fun j => j.elim a F) t (K := K) (by simpa)
    simpa only [Fintype.sum_option,src,Option.elim_none,Option.elim_some,sumQueries,Pi.add_apply,
      Finset.sum_apply] using he
  · let src : J → (L ⊕ J × L) ⊕ J × Endpoint r true := fun j => .inr (j,e)
    have he := sumRows src F t (K := K) (by rw [Nat.succ_mul] at h; omega)
    simpa only [sumQueries,Finset.sum_apply] using he
end
#print axioms expand
#print axioms accumulate
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
