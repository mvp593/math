/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierPosition

/-! A second equivalent ABI: check-major flat order, i.e. a simple
transpose of a list of local s-vectors. No label/prefix transposition.
The live exchange fixes every prefix up to the tail, so its behavior is
unchanged although the nominal prefix/depth boundary may be crossed. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))
    (i : Fin (batch j hm).thin) (r : Fin (batch j hm).span) (e : Fin (batch j hm).S)

theorem cardinal : (batch j hm).thin * ((batch j hm).span * (batch j hm).S) =
    cells j hm * (src j).w := by rw [volume]; ac_rfl

def flat : Point j hm ≃ Index j hm := finProdFinEquiv.trans (finCongr (cardinal j hm))

def plain : Index j hm := flat j hm (i,finProdFinEquiv (r,e))

theorem plain_rank : (plain j hm i r e).val =
    i.val * ((batch j hm).span * (batch j hm).S) + (r.val * (batch j hm).S + e.val) := by
  change (Axis.cat i (Axis.cat r e)).val = _
  rw [Axis.cat_val,Axis.cat_val]

private def prefixDigit : Fin (pre j * D j hm) :=
  Fin.cast (show (batch j hm).thin * (batch j hm).span = pre j * D j hm by
    change (batch j hm).thin * (cols j * pre j * (batch j hm).C) = _
    unfold D; ac_rfl) (Axis.cat i r)

private def plainCell (t : Fin (tail j)) : Fin (cells j hm) :=
  Fin.cast (Nat.mul_assoc (pre j) (D j hm) (tail j)) (Axis.cat (prefixDigit j hm i r) t)

private theorem plain_step (t : Fin (tail j)) :
    (panel j hm hJ k).perm (plainCell j hm i r t) = plainCell j hm i r (step j k t) := by
  have h (v : Fin (tail j)) : (plainCell j hm i r v).val =
      (prefixDigit j hm i r).val * tail j + v.val := Axis.cat_val _ _
  rw [perm]
  exact Fin.ext ((Axis.outer (slotCount j k) (extent j hm k) _ t _ (h t)).trans (h _).symm)

private theorem plain_at (t : Fin (tail j)) (d : Fin (src j).w) :
    plain j hm i r (Axis.cat t d) = Axis.cat (plainCell j hm i r t) d := by
  apply Fin.ext
  erw [plain_rank]
  simp only [plainCell,prefixDigit,Axis.cat_val,Fin.val_cast]
  change i.val * ((batch j hm).span * (tail j * (src j).w)) +
    (r.val * (tail j * (src j).w) + _) = _
  ring

theorem Q_plain : Q j hm hJ k (plain j hm i r e) =
    plain j hm i r ((batch j hm).swaps.Q k e) := by
  change Fin (tail j * (src j).w) at e
  obtain ⟨t,d,rfl⟩ := Axis.cat_surj e
  erw [batch_step,plain_at,plain_at]
  unfold Q Axis.cat
  erw [extendPerm_at,plain_step]
  rfl

theorem Q_flat (z : Point j hm) :
    Q j hm hJ k (flat j hm z) = flat j hm (z.1,(batch j hm).checkQ k z.2) := by
  obtain ⟨i,x⟩ := z
  obtain ⟨⟨r,e⟩,rfl⟩ := finProdFinEquiv.surjective x
  exact (Q_plain j hm hJ k i r e).trans
    (congrArg (fun v => flat j hm (i,v)) ((batch j hm).checkQ_at k r e).symm)

/-- Just an index comparison. The adapter need not be evaluated as a
reordering of the whole sheet. -/
def relabel : Equiv.Perm (Index j hm) := (flat j hm).symm.trans (order j hm)

theorem relabel_at : relabel j hm (plain j hm i r e) = loc j hm i r e := by
  simp only [relabel,plain,loc,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem commutes (z : Index j hm) :
    relabel j hm (Q j hm hJ k z) = Q j hm hJ k (relabel j hm z) := by
  obtain ⟨p,rfl⟩ := (flat j hm).surjective z
  simp only [Q_flat,relabel,Equiv.trans_apply,Equiv.symm_apply_apply,Q_order]

#print axioms plain_rank
#print axioms Q_plain
#print axioms Q_flat
#print axioms commutes
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
