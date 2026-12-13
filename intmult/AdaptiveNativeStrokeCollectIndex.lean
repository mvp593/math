/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOrdinalBlocks

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code FunctionOrder PrepareOrder35 RankLinkSlim37
noncomputable section
set_option maxHeartbeats 570000
set_option synthInstance.maxSize 512

abbrev Pick := Bool × Tally × List Tally
abbrev PickPlan := (Tally × Tally) × List Tally

def onePick (q : ((Tally × Tally) × Tally) × Tally) := blockRank (q.1.1,q.2,q.1.2)

def pickLine (direct : Bool) (q : PickPlan × Tally) : Pick :=
  (direct,if direct then q.2 else [],polyPush onePick ((q.1.1,q.2),q.1.2))

def pickBlock (direct : Bool) (q : PickPlan) := polyPush (pickLine direct) (q,Iter.lineup q.1.2)

theorem pickBlock_poly (d : Bool) : Poly (pickBlock d) := by
  have a : Poly (fun q : ((Tally × Tally) × Tally) × Tally => (q.1.1,q.2,q.1.2)) := by fun_prop
  have b : Poly (fun q : PickPlan × Tally => ((q.1.1,q.2),q.1.2)) := by fun_prop
  have c : Poly (fun q : PickPlan × Tally => if d then q.2 else ([] : Tally)) := by cases d <;> simp <;> fun_prop
  have h : Poly (pickLine d) := (Easy.const d).poly.pair
    (c.pair (b.compose (Poly.push default default (a.compose blockRank_poly))))
  exact (Poly.identity.pair ((Easy.fst.poly.compose Easy.snd.poly).compose Iter.poly_line)).compose
    (Poly.push default default h)

variable {A B : Type} [Fintype A] [Fintype B] {xs : List A} {ys : List B}

theorem lineupPos (hy : ys.Perm Finset.univ.toList) :
    Iter.lineup (tally ys.length) = ys.map (fun y => tally ((posEquiv hy).symm y).val) := by
  rw [Iter.lined]
  apply List.ext_getElem
  · simp
  intro i hi hj
  have lt : i < ys.length := by simpa using hi
  simp only [List.getElem_ofFn,List.getElem_map]
  exact congrArg (fun j : Fin ys.length => tally j.val) (posEquiv_symm_get hy ⟨i,lt⟩).symm

theorem pickBlock_eq (d : Bool) (hx : xs.Perm Finset.univ.toList) (hy : ys.Perm Finset.univ.toList)
    (m : ℕ) : pickBlock d ((tally xs.length,tally ys.length),Iter.lineup (tally m)) =
      ys.map fun y => (d,if d then tally ((posEquiv hy).symm y).val else [],
        List.ofFn fun j : Fin m => tally ((posEquiv (perm_sumBank_univ hx
          (perm_prodBank_univ (queries_perm m) hy))).symm (Sum.inr (j,y))).val) := by
  simp only [pickBlock,lineupPos hy,polyPush,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro y _
  simp only [pickLine,polyPush,Iter.lined,List.map_ofFn,Function.comp_def,onePick,blockRank_eq hx hy]

#print axioms pickBlock_poly
#print axioms pickBlock_eq
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
