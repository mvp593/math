/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTransposeCut

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot KernelPass
open private fieldWord from AdaptiveWalshTapeQuadraticPhase
noncomputable section
set_option maxHeartbeats 420000
variable {X : Type} {r : Regime X} {d : X → ℕ}

private def retain (l : List (Bool × Bool)) := (l.filter Prod.fst).map Prod.snd

private theorem retain_eq {n : ℕ} (u : Finset (Fin n)) (f : Fin n → Bool) :
    retain (List.ofFn fun k => (decide (k ∈ u),f k)) = List.ofFn fun i => f (u.orderEmbOfFin rfl i) := by
  have e : u.sort = (List.finRange n).filter (fun k => decide (k ∈ u)) := by
    refine u.sortedLT_sort.eq_of_mem_iff ?_ (by simp)
    exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  rw [retain,List.ofFn_eq_map,List.filter_map,List.map_map,List.ofFn_eq_map]
  exact (congrArg (List.map f) (e.symm.trans (u.listMap_orderEmbOfFin_finRange rfl).symm)).trans List.map_map

def MaskAt (r : Regime X) {d : X → ℕ} (u : (i : X) → Finset (Fin (d i))) :=
  r.Has (fun i => List.ofFn (fun k => decide (k ∈ u i)))

variable {u : (i : X) → Finset (Fin (d i))}

theorem MaskAt.compl (a : MaskAt r u) : MaskAt r (d:=d) (fun i => (u i)ᶜ) := by
  unfold MaskAt at *
  have t := a.thenDo (Poly.maps _ (Easy.finite Bool.not).poly)
  simpa [List.map_ofFn,Function.comp_def] using t

theorem MaskAt.size (a : MaskAt r u) : r.Has (fun i => tally (u i).card) := by
  unfold MaskAt at a
  have z := (a.thenDo (Poly.filter _ Poly.identity)).ez (Easy.ruler Easy.identity)
  have e (i : X) : ruler ((List.ofFn (fun k => decide (k ∈ u i))).filter id) = tally (u i).card := by
    rw [← recover_tally (ruler _),ruler_length,List.ofFn_eq_map,List.filter_map,List.length_map]
    have w : (u i).sort = (List.finRange (d i)).filter (fun k => decide (k ∈ u i)) := by
      refine (u i).sortedLT_sort.eq_of_mem_iff ?_ (by simp)
      exact ((List.sortedLT_finRange _).pairwise.filter _).sortedLT
    simpa only [Function.comp_def,id_eq,← w,Finset.length_sort]
  simp_rw [← e]; exact z

theorem MaskAt.select (a : MaskAt r u) (hd : r.Has (fun i => tally (d i)))
    {x : (i : X) → KernelPass.Bits (d i)} (hx : VectorAt r x) :
    VectorAt r (n:=fun i => (u i).card) (fun i k => x i ((u i).orderEmbOfFin rfl k)) := by
  unfold VectorAt fieldWord
  have eq i := retain_eq (u i) (fun k => x i k == 1)
  simp_rw [← eq]
  apply Regime.Has.thenDo (f:=retain) _ ((Poly.filter _ Easy.fst.poly).compose (Poly.maps _ Easy.snd.poly))
  apply tableBy hd
  intro I s j g k hk
  unfold MaskAt at a
  have flag := ((g.get a).pair hk).ez (Iter.facile false)
  simp only [Iter.entry] at flag
  exact flag.pair ((hx.pull g).get (k:=k) hk)

#print axioms MaskAt.select
#print axioms MaskAt.size
#print axioms MaskAt.compl
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
