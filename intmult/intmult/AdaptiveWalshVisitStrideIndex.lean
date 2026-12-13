/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLevelRecursion

set_option autoImplicit false

/-! # Strided (physical-layout) terminal embedding at level 0

Standalone extraction: for arbitrary arity `A` and level-zero `σ`, the
transpose equivalence putting terminal fiber `(q, r)` (`q < pref`,
`r < suff` spectator) at slot `b` on physical ordinal
`(q * 4 + b) * suff + r`, and its records relation to
`terminalSegGeneral_records`. No `run` identification is made. -/

namespace AdaptiveTape.VisitStrideIndex

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open AdaptiveTape.ContractAgenda
open AdaptiveTape.LevelRecursion
open AdaptiveTape.SharedExecution

/-- Transpose embedding: terminal fiber `(q, r)` at slot `b` maps to the
physical flat ordinal `(q * 4 + b) * suff + r`. Full-bank equivalence. -/
def stridedEquiv (A : ℕ) (σ : Shape) (h : σ.level = 0) :
    Fin ((σ.pref * σ.suff) * 4) ≃ Fin (count A σ) :=
  ((terminalCells (σ.pref * σ.suff)).symm.trans
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin 4)))).trans
  ((Equiv.prodAssoc (Fin σ.pref) (Fin σ.suff) (Fin 4)).trans
  ((Equiv.prodCongr (Equiv.refl (Fin σ.pref)) (Equiv.prodComm (Fin σ.suff) (Fin 4))).trans
  ((Equiv.prodAssoc (Fin σ.pref) (Fin 4) (Fin σ.suff)).symm.trans
  ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin σ.suff))).trans
    (finProdFinEquiv.trans (finCongr (show σ.pref * 4 * σ.suff = count A σ by
      rw [count_level_zero (a := A) σ h]; ring)))))))

/-- Indexing: `stridedEquiv` sends `(q, r), b` to physical ordinal
`(q * 4 + b) * suff + r`. -/
theorem stridedEquiv_terminalCells_val (A : ℕ) (σ : Shape) (h : σ.level = 0)
    (q : Fin σ.pref) (r : Fin σ.suff) (b : Fin 4) :
    (stridedEquiv A σ h (terminalCells (σ.pref * σ.suff)
      (finProdFinEquiv (q, r), b))).val = (q.val * 4 + b.val) * σ.suff + r.val := by
  simp only [stridedEquiv, terminalCells, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply,
    Equiv.prodComm_apply, finCongr_apply, Fin.val_cast]
  show r.val + σ.suff * (b.val + 4 * q.val) = (q.val * 4 + b.val) * σ.suff + r.val
  ring

/-- Records relation: `terminalSegGeneral` on `stridedEquiv` has records
given by `terminalSegGeneral_records` at this embedding. -/
theorem terminalSegGeneral_strided_records {A k : ℕ} (σ : Shape)
    (h : σ.level = 0) (x : Fin (count A σ) → Record k) :
    walshArrayRecords (terminalSegGeneral (stridedEquiv A σ h).toEmbedding x).2 x
        (terminalSegGeneral (stridedEquiv A σ h).toEmbedding x).1 =
      (terminalLane (I := Unit) (precision := k)
        (stridedEquiv A σ h).toEmbedding (fun _ => x)).out () :=
  terminalSegGeneral_records _ _

/-- Pointwise form at the strided physical ordinal
`(q * 4 + b) * suff + r`. -/
theorem terminalSegGeneral_strided_records_apply {A k : ℕ} (σ : Shape)
    (h : σ.level = 0) (x : Fin (count A σ) → Record k)
    (q : Fin σ.pref) (r : Fin σ.suff) (b : Fin 4) :
    walshArrayRecords (terminalSegGeneral (stridedEquiv A σ h).toEmbedding x).2 x
        (terminalSegGeneral (stridedEquiv A σ h).toEmbedding x).1
        ((stridedEquiv A σ h).toEmbedding
          (terminalCells (σ.pref * σ.suff) (finProdFinEquiv (q, r), b))) =
      (terminalLane (I := Unit) (precision := k)
        (stridedEquiv A σ h).toEmbedding (fun _ => x)).out ()
        ((stridedEquiv A σ h).toEmbedding
          (terminalCells (σ.pref * σ.suff) (finProdFinEquiv (q, r), b))) := by
  rw [terminalSegGeneral_strided_records]

#print axioms stridedEquiv_terminalCells_val
#print axioms terminalSegGeneral_strided_records
#print axioms terminalSegGeneral_strided_records_apply

end AdaptiveTape.VisitStrideIndex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
