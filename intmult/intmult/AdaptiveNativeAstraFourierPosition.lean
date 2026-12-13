/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierSkinny

/-! Low/high gate header bits from the actual skinny ordinal. -/
namespace AdaptiveTape.NativeFourier.Wire.Skinny
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge AstraSolve
noncomputable section
set_option maxHeartbeats 1000000
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter) (hm : 2 ≤ m j)
    (hJ : J j = rows (m j) * capacity (m j)) (k : Fin (m j))
    (i : Fin (batch j hm).thin) (r : Fin (batch j hm).span) (e : Fin (batch j hm).S)

/-- Physical position of one component pair of a packed check. -/
def loc : Index j hm := order j hm (i,finProdFinEquiv (r,e))

theorem loc_surj (z : Index j hm) : ∃ i r d, z = loc j hm i r d := by
  obtain ⟨⟨i,v⟩,rfl⟩ := (order j hm).surjective z
  obtain ⟨⟨u,d⟩,rfl⟩ := finProdFinEquiv.surjective v
  exact ⟨i,u,d,rfl⟩

theorem Q_loc : Q j hm hJ k (loc j hm i r e) =
    loc j hm i r ((batch j hm).swaps.Q k e) := Q_route j hm hJ k i r e

theorem loc_rank (l : Fin (cols j)) (u : Fin (pre j)) (c : Fin (batch j hm).C) :
    (loc j hm i (Axis.cat (Axis.cat l u) c) e).val =
      (u.val * D j hm + (l.val * ((batch j hm).thin*(batch j hm).C) +
        (i.val * (batch j hm).C + c.val))) * (batch j hm).S + e.val := by
  change Fin (tail j * (src j).w) at e
  obtain ⟨t,d,rfl⟩ := Axis.cat_surj e
  change (order j hm (point j hm l u i c t d)).val = _
  rw [order_at,Axis.cat_val,cell_val,Axis.cat_val]
  change _ = _ * (tail j * (src j).w) + _
  ring

theorem loc_strict : StrictMono (loc j hm i r) := by
  change Fin (cols j * pre j * (batch j hm).C) at r
  obtain ⟨z,c,rfl⟩ := Axis.cat_surj r
  obtain ⟨l,u,rfl⟩ := Axis.cat_surj z
  intro a b hab
  erw [Fin.lt_def,loc_rank,loc_rank]
  exact Nat.add_lt_add_left hab _

theorem gate_header (h : Header) (b : Bool) :
    headers h b (Q j hm hJ k) (loc j hm i r e) = headers h b ((batch j hm).swaps.Q k) e := by
  simp only [headers,Q_loc,(loc_strict j hm i r).lt_iff_lt]

theorem sign_read :
    (batch j hm).swaps.sign e k = if Q j hm hJ k (loc j hm i r e) < loc j hm i r e then 1 else 0 := by
  rw [Q_loc]; simp only [Swaps.sign,(loc_strict j hm i r).lt_iff_lt]

#print axioms loc_rank
#print axioms gate_header
#print axioms sign_read
end
end AdaptiveTape.NativeFourier.Wire.Skinny
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
