/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFinalCombine

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- The two degree columns of one solved component, at one physical address. -/
abbrev WalshLiftColumns := List Dusk.Pair × List Dusk.Pair
/-- Precision, compensation, live ordinal, source mark, and the two inverse columns. -/
abbrev WalshFinalComponentInput := HermiteFraction × (Tally × ((Word × Tally) × (Dusk.Pair × WalshLiftColumns)))

def walshFinalComponent (part coord : Bool) (p : WalshFinalComponentInput) : HermiteFraction :=
  walshComponentMarked part coord (p.1,(p.2.1,(p.2.2.2.1,
    (walshMarkedHorner coord (p.2.2.2.2.1,p.2.2.1),
     walshMarkedHorner coord (p.2.2.2.2.2,p.2.2.1)))))

theorem walshFinalComponent_poly (part coord : Bool) : Poly (walshFinalComponent part coord) := by
  have l : Poly (fun p : WalshFinalComponentInput => walshMarkedHorner coord (p.2.2.2.2.1,p.2.2.1)) :=
    (by fun_prop : Poly (fun p : WalshFinalComponentInput => (p.2.2.2.2.1,p.2.2.1))).compose (walshMarkedHorner_poly coord)
  have r : Poly (fun p : WalshFinalComponentInput => walshMarkedHorner coord (p.2.2.2.2.2,p.2.2.1)) :=
    (by fun_prop : Poly (fun p : WalshFinalComponentInput => (p.2.2.2.2.2,p.2.2.1))).compose (walshMarkedHorner_poly coord)
  exact (Easy.fst.poly.pair ((by fun_prop : Poly (fun p : WalshFinalComponentInput => p.2.1)).pair
    ((by fun_prop : Poly (fun p : WalshFinalComponentInput => p.2.2.2.1)).pair (l.pair r)))).compose
    (walshComponentMarked_poly part coord)

/-- Both real and imaginary solved components share the source record and
predictor, but their two degree columns remain distinct. -/
abbrev WalshFinalCellInput := WalshFinalComponentInput × WalshFinalComponentInput

def walshFinalCell (p : WalshFinalCellInput) : HermiteFraction × HermiteFraction :=
  (hermiteFractionAdd (walshFinalComponent true true p.1, walshFractionNeg (walshFinalComponent false false p.2)),
   hermiteFractionAdd (walshFinalComponent true false p.1, walshFinalComponent false true p.2))

theorem walshFinalCell_poly : Poly walshFinalCell := by
  have rr : Poly (fun p : WalshFinalCellInput => walshFinalComponent true true p.1) := Easy.fst.poly.compose (walshFinalComponent_poly true true)
  have ri : Poly (fun p : WalshFinalCellInput => walshFinalComponent true false p.1) := Easy.fst.poly.compose (walshFinalComponent_poly true false)
  have ir : Poly (fun p : WalshFinalCellInput => walshFinalComponent false true p.2) := Easy.snd.poly.compose (walshFinalComponent_poly false true)
  have ii : Poly (fun p : WalshFinalCellInput => walshFinalComponent false false p.2) := Easy.snd.poly.compose (walshFinalComponent_poly false false)
  exact ((rr.pair (ii.compose walshFractionNeg_poly)).compose hermiteFractionAdd_poly).pair
    ((ri.pair ir).compose hermiteFractionAdd_poly)

theorem walshFinalCell_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshFinalCellInput) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshFinalCell p)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshFinalCell_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

theorem walshFinalComponent_valid (part coord : Bool) (p : WalshFinalComponentInput)
    (hp : hermiteFractionValid p.1) : hermiteFractionValid (walshFinalComponent part coord p) :=
  (walshComponentMarked_value part coord _ hp).1

theorem walshFinalCell_value (p : WalshFinalCellInput)
    (hr : hermiteFractionValid p.1.1) (hi : hermiteFractionValid p.2.1) :
    hermiteFractionValid (walshFinalCell p).1 ∧ hermiteFractionValid (walshFinalCell p).2 ∧
    hermiteFractionValue (walshFinalCell p).1 = hermiteFractionValue (walshFinalComponent true true p.1) -
      hermiteFractionValue (walshFinalComponent false false p.2) ∧
    hermiteFractionValue (walshFinalCell p).2 = hermiteFractionValue (walshFinalComponent true false p.1) +
      hermiteFractionValue (walshFinalComponent false true p.2) := by
  have hrr := walshFinalComponent_valid true true p.1 hr
  have hri := walshFinalComponent_valid true false p.1 hr
  have hir := walshFinalComponent_valid false true p.2 hi
  have hii := walshFractionNeg_valid _ (walshFinalComponent_valid false false p.2 hi)
  unfold walshFinalCell
  dsimp only
  refine ⟨hermiteFractionAdd_valid _ _ hrr hii, hermiteFractionAdd_valid _ _ hri hir, ?_, ?_⟩
  · rw [hermiteFractionAdd_value _ _ hrr hii, walshFractionNeg_value, sub_eq_add_neg]
  · exact hermiteFractionAdd_value _ _ hri hir

#print axioms walshFinalCell_value
#print axioms walshFinalCell_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
