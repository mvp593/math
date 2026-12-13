/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierCheckQ
import AdaptiveNativeAstraFourierChart
import AdaptiveNativeSlimABI

/-! Canonical physical check ordering. The depth includes *all* labels
in all batches; packet record bits stay as an innermost spectator. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)

abbrev D := cols j * ((batch j hm).thin * (batch j hm).C)
abbrev cells := pre j * (D j hm * tail j)
abbrev Index := Fin (cells j hm * (src j).w)
abbrev Point := Fin (batch j hm).thin × Fin ((batch j hm).span * (batch j hm).S)

theorem volume : cells j hm * (src j).w = (batch j hm).span * (batch j hm).thin * (batch j hm).S := by
  change pre j * (cols j * ((batch j hm).thin * (batch j hm).C) * tail j) * (src j).w =
    cols j * pre j * (batch j hm).C * (batch j hm).thin * (tail j * (src j).w)
  ac_rfl

private abbrev Split := Fin (batch j hm).thin × ((Fin (cols j) × Fin (pre j)) × Fin (batch j hm).C) ×
  (Fin (tail j) × Fin (src j).w)

private def undivide : Split j hm ≃ Point j hm :=
  Equiv.prodCongr (Equiv.refl _) (((((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv).prodCongr finProdFinEquiv)).trans finProdFinEquiv)

private def rearrange : Split j hm ≃
    (Fin (pre j) × ((Fin (cols j) × (Fin (batch j hm).thin × Fin (batch j hm).C)) ×
      Fin (tail j))) × Fin (src j).w where
  toFun | (i,((l,u),c),t,d) => ((u,(l,i,c),t),d)
  invFun | ((u,(l,i,c),t),d) => (i,((l,u),c),t,d)
  left_inv _ := rfl
  right_inv _ := rfl

private def depth : (Fin (cols j) × (Fin (batch j hm).thin × Fin (batch j hm).C)) ≃
    Fin (D j hm) := (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- Physical order: prefix, label, check, clock, tail, bit. -/
def order : Point j hm ≃ Index j hm :=
  let tailOrder := ((depth j hm).prodCongr (Equiv.refl (Fin (tail j)))).trans finProdFinEquiv
  let body := (Equiv.prodCongr (Equiv.refl (Fin (pre j))) tailOrder).trans finProdFinEquiv
  (undivide j hm).symm.trans ((rearrange j hm).trans
    ((body.prodCongr (Equiv.refl _)).trans finProdFinEquiv))

variable (l : Fin (cols j)) (u : Fin (pre j)) (i : Fin (batch j hm).thin)
    (c : Fin (batch j hm).C) (t : Fin (tail j)) (d : Fin (src j).w)

def point : Point j hm := (i,Axis.cat (Axis.cat (Axis.cat l u) c) (Axis.cat t d))

def cell : Fin (cells j hm) := Axis.cat u (Axis.cat (Axis.cat l (Axis.cat i c)) t)

theorem cell_val : (cell j hm l u i c t).val =
    (u.val * D j hm + (l.val * ((batch j hm).thin*(batch j hm).C) +
      (i.val * (batch j hm).C + c.val))) * tail j + t.val := by
  simp only [cell,Axis.cat_val,D]
  ring

theorem order_at : order j hm (point j hm l u i c t d) = Axis.cat (cell j hm l u i c t) d := by
  change order j hm (undivide j hm (i,((l,u),c),t,d)) = _
  rw [order,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem point_surj (z : Point j hm) :
    ∃ l u i c t d, z = point j hm l u i c t d := by
  obtain ⟨⟨i,⟨⟨l,u⟩,c⟩,t,d⟩,rfl⟩ := (undivide j hm).surjective z
  exact ⟨l,u,i,c,t,d,rfl⟩

theorem index_surj (z : Index j hm) :
    ∃ l u i c t d, z = Axis.cat (cell j hm l u i c t) d := by
  obtain ⟨p,rfl⟩ := (order j hm).surjective z
  obtain ⟨l,u,i,c,t,d,rfl⟩ := point_surj j hm p
  exact ⟨l,u,i,c,t,d,order_at j hm _ _ _ _ _ _⟩

#print axioms volume
#print axioms order_at
#print axioms point_surj
#print axioms index_surj
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
