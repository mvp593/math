/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPanel
import AdaptiveNativeAstraFourierAlign

/-! One chart permutation for each j; all s checks are spectators. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge
noncomputable section
set_option maxHeartbeats 1200000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))

/-- Permutation actually seen at the bit-within-record level. -/
def Q : Equiv.Perm (Index j hm) := extendPerm (panel j hm hJ k).perm (src j).w

variable (l : Fin (cols j)) (u : Fin (pre j)) (i : Fin (batch j hm).thin)
    (c : Fin (batch j hm).C) (t : Fin (tail j)) (d : Fin (src j).w)

theorem cell_step :
    (panel j hm hJ k).perm (cell j hm l u i c t) = cell j hm l u i c (step j k t) := by
  let b := Axis.cat u (Axis.cat l (Axis.cat i c))
  have e (v : Fin (tail j)) : (cell j hm l u i c v).val = b.val * tail j + v.val := by
    rw [cell_val]; simp only [b,Axis.cat_val,D]
  rw [perm]
  exact Fin.ext ((Axis.outer (slotCount j k) (extent j hm k) b t _ (e t)).trans (e _).symm)

theorem Q_cell : Q j hm hJ k (Axis.cat (cell j hm l u i c t) d) =
    Axis.cat (cell j hm l u i c (step j k t)) d := by
  unfold Q Axis.cat
  erw [extendPerm_at,cell_step]
  rfl

/-- All-depth projection: the chart exchanges the same suffix as the
prediction query, leaving the **check index** untouched. -/
theorem Q_order (z : Point j hm) :
    Q j hm hJ k (order j hm z) = order j hm (z.1,(batch j hm).checkQ k z.2) := by
  obtain ⟨l,u,i,c,t,d,rfl⟩ := point_surj j hm z
  have hs : (i,(batch j hm).checkQ k (point j hm l u i c t d).2) =
      point j hm l u i c (step j k t) d := by
    unfold point Axis.cat
    erw [Batch.checkQ_at,batch_step]
    rfl
  change _ = order j hm (i,_)
  rw [hs,order_at,order_at,Q_cell]

theorem Q_symm (z : Index j hm) :
    (order j hm).symm (Q j hm hJ k z) =
      ((order j hm).symm z |>.1,(batch j hm).checkQ k ((order j hm).symm z).2) := by
  obtain ⟨z,rfl⟩ := (order j hm).surjective z
  rw [Q_order,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- The coordinate presentation used by each row's `AstraSolve.route`. -/
theorem Q_route (r : Fin (batch j hm).span) (e : Fin (batch j hm).S) :
    Q j hm hJ k (order j hm (i,finProdFinEquiv (r,e))) =
      order j hm (i,finProdFinEquiv (r,(batch j hm).swaps.Q k e)) := by
  rw [Q_order]
  exact congrArg (fun y => order j hm (i,y)) ((batch j hm).checkQ_at k r e)

/-- Re-inserting any shift row gives the full predictor chart query,
including the original/destination ABI transport. -/
theorem Q_layout (hn : (batch j hm).N = (finalBits j).length) (a : Fin (batch j hm).R)
    (z : Index j hm) :
    (batch j hm).addr hn (a,((order j hm).symm (Q j hm hJ k z)).2) =
      Fin.cast (preserved j) (Layout.Q j k (Fin.cast (preserved j).symm
        ((batch j hm).addr hn (a,((order j hm).symm z).2)))) := by
  rw [Q_symm]
  exact ((batch j hm).checkQ_global hn k a _).trans (Wire.batch_Q j hm hJ k _ _)

#print axioms Q_cell
#print axioms Q_route
#print axioms Q_symm
#print axioms Q_layout
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
