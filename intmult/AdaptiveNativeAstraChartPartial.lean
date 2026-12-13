/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartAtLoc

/-! The actual mask in a pinned bank decomposition, with no bound on
its support except the genuine Hamming reserve. The enumeration is the
physical big-endian order of the early-left bank. -/
namespace AdaptiveTape.NativeAstraChart.Slab.Wing
open OAI.Computability.NearSquareRoot.Interchange
open NativeStrideGather Layout NativeFourier.Axis AstraPivot AstraPivot.Digits
noncomputable section
set_option maxHeartbeats 900000
open scoped Classical
variable {cutoff parameter p k : ℕ} {j : StrideStage cutoff parameter}
    (ha : a j = hammingReserve p k)

abbrev Face (p k : ℕ) := AstraPivot.Axis p k → Prop

def list (F : Face p k) := ((List.finRange (a j)).map (slot ha).symm).filter (fun b => decide (F b))

def moves (F : Face p k) := (list ha F).map (cross ha)

theorem few (F : Face p k) : (moves ha F).length ≤ a j := by
  rw [moves,List.length_map,list]
  exact List.length_filter_le _ _ |>.trans (by simp)

theorem once (F : Face p k) : (list ha F).Nodup :=
  ((List.nodup_finRange _).map (slot ha).symm.injective).filter _

theorem complete (F : Face p k) : (fun b => b ∈ list ha F) = F := by
  funext b; apply propext
  simp only [list,List.mem_filter,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
  exact ⟨And.right,fun h => ⟨(slot ha).symm.surjective b,h⟩⟩

private theorem head {U R : Type} [DecidableEq U] (b : U) (l : List U) (hb : b ∉ l)
    (x : Twin U R) : swapAt b (Both.partialSwap (· ∈ l) x) = Both.partialSwap (· ∈ b::l) x := by
  apply Prod.ext <;> funext t <;> by_cases ht : t = b <;> simp [swapAt,Both.partialSwap,ht,hb]

variable (h : slack j) (q : Fin (P j)) (g : Fin (G j)) (s : Fin (S j))
    (u v : Shelf j p k) (x : Mains j)

theorem at_list (row : Row j) (l : List (AstraPivot.Axis p k)) (hl : l.Nodup) :
    (Walk.answer h row (l.map (cross ha))).x (atLoc ha q g s (u,x,v)) =
      let z := Both.partialSwap (· ∈ l) (u,v)
      row.x (atLoc ha q g s (z.1,x,z.2)) := by
  induction l generalizing row with
  | nil =>
    have hm : Both.partialSwap (· ∈ ([] : List (AstraPivot.Axis p k))) (u,v) = (u,v) := by
      ext <;> simp [Both.partialSwap]
    dsimp only; rw [hm]; rfl
  | cons b l ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hl
    let y := Both.partialSwap (· ∈ l) (u,v)
    refine (ih (Walk.perform h row (cross ha b)) hs).trans ?_
    change row.x (act h (cross ha b).1 (cross ha b).2 (atLoc ha q g s (y.1,x,y.2))) = _
    rw [action,Prod.mk.eta,head b l hn (u,v)]

theorem at_mask (row : Row j) (F : Face p k) :
    (Walk.answer h row (moves ha F)).x (atLoc ha q g s (u,x,v)) =
      let z := Both.partialSwap F (u,v)
      row.x (atLoc ha q g s (z.1,x,z.2)) := by
  have hh := at_list ha h q g s u v x row (list ha F) (once ha F)
  rw [complete] at hh; exact hh

#print axioms few
#print axioms complete
#print axioms at_mask
end
end AdaptiveTape.NativeAstraChart.Slab.Wing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
