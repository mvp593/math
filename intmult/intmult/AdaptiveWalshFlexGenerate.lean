/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChart
import AdaptiveWalshFlexReduce

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot KernelPass
open WalshGeneratedPhysical VisitSplice AstraWeighted
noncomputable section
set_option maxHeartbeats 490000

def linearRows {k : ℕ} (s : Chart k) := List.ofFn fun j : Fin (labelWidth k) =>
  walshQuadraticRows (s ((label k).symm j)).address.toLinearMap.toMatrix'

def instructionsFor (p : List Gauss.Rows × Tally) : List Tag :=
  polyPush id (p.2,Gauss.compile (Iter.pick [] p))

theorem instructionsFor_poly : Poly instructionsFor :=
  (Easy.snd.poly.pair ((Iter.facile []).poly.compose Gauss.compile_poly)).compose
    (Poly.push [] default Poly.identity)

def assemble (v : List Gauss.Rows) :=
  (polyPush instructionsFor (v,Iter.lineup (ruler v))).flatten

theorem assemble_poly : Poly assemble :=
  ((Poly.identity.pair ((Easy.ruler Easy.identity).poly.compose Iter.poly_line)).compose
    (Poly.push [] [] instructionsFor_poly)).compose Easy.flatten.poly

theorem assemble_eq {k : ℕ} (s : Chart k) : assemble (linearRows s) = (program s).map tag := by
  have e : Iter.lineup (ruler (linearRows s)) = List.ofFn (fun j : Fin (labelWidth k) => tally j.val) := by
    rw [← recover_tally (ruler _),ruler_length,linearRows,List.length_ofFn,Iter.lined]
  have line (j : Fin (labelWidth k)) : instructionsFor (linearRows s,tally j.val) =
      ((columns (k:=k) (s ((label k).symm j))).map (Prod.mk ((label k).symm j))).map tag := by
    simp only [instructionsFor,linearRows,Iter.entry,Gauss.compile_eq,polyPush,List.map_map,
      Function.comp_def,tag,Equiv.apply_symm_apply,Gauss.op,columns]; rfl
  rw [assemble,e]
  simp only [polyPush,List.ofFn_eq_map,List.map_map,Function.comp_def,line,program,gates,Gather.labels,
    List.map_flatten,List.flatMap_def,labelWidth]

variable {X : Type} {r : Regime X} {k : X → ℕ} {s : (i : X) → Chart (k i)}

theorem generated_of_rows (lin : r.Has (fun i => linearRows (s i)))
    (q : (i : X) → Forms (k i)) (hq : ∀ i, Quadratic (s i) (q i)) (phase : r.Has (fun i => matrices (q i))) :
    Generated r s := by
  have run := lin.thenDo assemble_poly
  simp only [assemble_eq] at run
  exact ⟨run,q,hq,phase⟩

#print axioms generated_of_rows
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
