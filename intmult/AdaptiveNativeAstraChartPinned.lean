/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartScissor
import AdaptiveNativeAstraPivotCross

/-! The central, paid exchange in a pinned chart. For an absent side it
is the entire projection; for an occupied opposite side we give the
precise conjugated source and target ordinals of the head gathers. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.NearSquareRoot.Interchange
open NativeStrideGather Layout AstraPivot AstraPivot.Pt Walk
noncomputable section
set_option maxHeartbeats 760000
open scoped Classical
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter} (ha : a j = hammingReserve p k)
    {hp : 0 < p} {r : Key k hp} (b : Pin r)

def pinned : Face p k := if b.alt.side = b.ref.side then live r else fun a => live r a ∧ a ≠ b.z

def adapt {R : Type} [CommRing R] (u : Outer p k R) :=
  if b.alt.side = b.ref.side then u else b.head u

theorem on_exchange {R : Type} [CommRing R] (u v : Outer p k R) :
    Both.partialSwap (pinned b) (adapt b u,adapt b v) =
      Prod.map (adapt b) (adapt b) (Relative.exchange b.project b.idem (u,v)) := by
  by_cases h : b.alt.side = b.ref.side
  · simp only [pinned,Prod.map,adapt,ite_eq_left h,b.absent h]
  · simp only [pinned,Prod.map,adapt,ite_eq_right h]
    apply Prod.ext
    · refine Eq.trans ?_ (b.diag u v).symm
      funext t; by_cases hh : live r t ∧ t ≠ b.z <;> simp only [Both.partialSwap,hh,ite_true,ite_false]
    · refine Eq.trans ?_ (b.diag v u).symm
      funext t; by_cases hh : live r t ∧ t ≠ b.z <;> simp only [Both.partialSwap,hh,ite_true,ite_false]

variable (h : slack j) (row : Row j) (q : Fin (P j)) (g : Fin (G j)) (s : Fin (S j))
    (u v : Shelf j p k) (x : Mains j)

theorem pinned_reply :
    (answer h row (moves ha (pinned b))).x (atLoc ha q g s (adapt b u,x,adapt b v)) =
      let z := Relative.exchange b.project b.idem (u,v)
      row.x (atLoc ha q g s (adapt b z.1,x,adapt b z.2)) := by
  rw [at_mask,on_exchange]; rfl

theorem absent_reply (hb : b.alt.side = b.ref.side) :
    (answer h row (moves ha (live r))).x (atLoc ha q g s (u,x,v)) =
      row.x (atLoc ha q g s (onBanks (Relative.exchange b.project b.idem) (u,x,v))) := by
  have he := pinned_reply ha b h row q g s u v x
  simp only [pinned,adapt,ite_eq_left hb] at he; exact he

#print axioms on_exchange
#print axioms pinned_reply
#print axioms absent_reply
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
