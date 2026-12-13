/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeQueryBlocks
import AdaptiveNativeStrokeRankLink
import AdaptiveNativePriceStep

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code NativePrice
open PrepareOrder35 RankLinkSlim37 FunctionOrder
noncomputable section
open scoped Classical
set_option maxHeartbeats 530000

/-- Ordinal of a query-major row following a retained prefix. -/
def blockRank (q : (Tally × Tally) × Tally × Tally) :=
  addTally (q.1.1,addTally (mulTally (q.2.1,q.1.2),q.2.2))

theorem blockRank_poly : Poly blockRank := by unfold blockRank; fun_prop

theorem queryRank {n : ℕ} (i : Fin n) : rank (queries n) i = i.val := by
  have h := rank_get (List.nodup_ofFn_ofInjective (f := (id : Fin n → Fin n)) Function.injective_id)
    ⟨i.val,by simp [i.isLt]⟩
  simp only [List.get_eq_getElem,List.getElem_ofFn,id_eq] at h
  exact h

theorem queryPos {n : ℕ} (i : Fin n) : ((posEquiv (queries_perm n)).symm i).val = i.val := by
  rw [← rank_eq_posEquiv_symm_val,queryRank]

variable {A B : Type} [Fintype A] [Fintype B] {xs : List A} {ys : List B}

theorem leftPos (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList) (a : A) :
    ((posEquiv (perm_sumBank_univ hx hy)).symm (.inl a)).val = ((posEquiv hx).symm a).val := by
  rw [← rank_eq_posEquiv_symm_val,← rank_eq_posEquiv_symm_val]
  exact rank_sumBank_inl (mem_of_perm_univ hx a)

theorem blockRank_eq {m : ℕ} (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList)
    (j : Fin m) (b : B) :
    blockRank ((tally xs.length,tally ys.length),tally j.val,tally ((posEquiv hy).symm b).val) =
      tally ((posEquiv (perm_sumBank_univ hx (perm_prodBank_univ (queries_perm m) hy))).symm
        (Sum.inr (j,b))).val := by
  have hp := perm_prodBank_univ (queries_perm m) hy
  rw [← rank_eq_posEquiv_symm_val,← rank_eq_posEquiv_symm_val,
    rank_sumBank_inr (mem_of_perm_univ hp (j,b)),rank_prodBank (nodup (queries_perm m)) (nodup hy)
      (mem_of_perm_univ (queries_perm m) j) (mem_of_perm_univ hy b),queryRank]
  simp only [blockRank,mulTally_tally,addTally_tally]

#print axioms blockRank_poly
#print axioms leftPos
#print axioms blockRank_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
