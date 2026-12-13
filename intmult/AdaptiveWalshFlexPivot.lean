/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexGauss

namespace AdaptiveTape.SharedExecution.AstraPredict.Gauss
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot KernelPass KernelColumn
open private xorRows rowWord eliminationStep swapRows from AdaptiveWalshXorElimination
noncomputable section
set_option maxHeartbeats 500000

variable {a : ℕ}

def applyOps (p : List Op × Rows) := p.1.foldl (fun m g => update (m,g)) p.2

theorem applyOps_size (w : List Op) (m : Rows) : size (applyOps (w,m)) ≤ size m := by
  induction w generalizing m with
  | nil => exact le_rfl
  | cons g w ih => exact (ih _).trans (update_size m g)

@[fun_prop] theorem applyOps_poly : Poly applyOps := by
  apply Poly.fold_left update_poly 1 1
  intro p l _
  exact (applyOps_size l p.2).trans (by rw [size_prod p]; simp; omega)

theorem applyOps_eq (w : KernelColumn.Word a) (M : BinaryMatrix a) :
    applyOps (w.map op,walshQuadraticRows M) = walshQuadraticRows (rowWord M w) := by
  induction w generalizing M with
  | nil => rfl
  | cons g w ih =>
    change applyOps (w.map op,update (walshQuadraticRows M,op g)) = _
    rw [update_eq,ih]; rfl

def test (pivot : Bool) (p : (Rows × Tally) × Tally) :=
  let bit := Iter.pick false (Iter.pick [] (p.1.1,p.2),p.1.2)
  let skip := bif pivot then Iter.small (p.2,p.1.2) else eqb (p.2,p.1.2)
  (bif skip then false else bit,p.2)

@[fun_prop] theorem test_poly (pivot : Bool) : Poly (test pivot) := by
  have h : Poly (Iter.small (X:=Unit) (Y:=Unit)) := Iter.small_easy.poly
  cases pivot <;> unfold test <;> simp only [Bool.cond_true,Bool.cond_false] <;> fun_prop

def select (pivot : Bool) (p : Rows × Tally) :=
  ((polyPush (test pivot) (p,numbers p.1)).filter Prod.fst).map Prod.snd

@[fun_prop] theorem select_poly (pivot : Bool) : Poly (select pivot) :=
  (((Poly.identity.pair (Easy.fst.poly.compose numbers_poly)).compose
    (Poly.push default default (test_poly pivot))).compose (Poly.filter _ Easy.fst.poly)).compose
    (Poly.maps _ Easy.snd.poly)

def condition (pivot : Bool) (M : BinaryMatrix a) (k i : Fin a) :=
  decide ((if pivot then k.val ≤ i.val else i ≠ k) ∧ M i k = 1)

theorem select_eq (pivot : Bool) (M : BinaryMatrix a) (k : Fin a) :
    select pivot (walshQuadraticRows M,tally k.val) =
      ((List.finRange a).filter (condition pivot M k)).map (fun i => tally i.val) := by
  have e (i : Fin a) : test pivot ((walshQuadraticRows M,tally k.val),tally i.val) =
      (condition pivot M k i,tally i.val) := by
    simp only [test,walshQuadraticRows,Iter.entry,Iter.small,eqb,tally_length,Fin.val_inj,condition]
    have bit (z : ZMod 2) : (z == 1) = decide (z = 1) := by decide +revert
    cases pivot <;> by_cases h : i.val < k.val <;> by_cases g : i = k <;>
      simp [bit,h,g,show (k.val ≤ i.val) = (¬ i.val < k.val) from propext (not_lt.symm)]
  have nums' : numbers (walshQuadraticRows M) = List.ofFn (fun i : Fin a => tally i.val) := nums _
  simp only [select,polyPush,nums',List.ofFn_eq_map,List.map_map,Function.comp_def,e,List.filter_map]

private theorem firstMatch (l : List (Fin a)) (f : Fin a → Bool) (k : Fin a) :
    ((((l.filter f).map (fun i => tally i.val)) ++ [tally k.val]).headD []) =
      tally ((l.find? f).getD k).val := by
  induction l with
  | nil => rfl
  | cons j l ih => cases e : f j <;> simp [e,ih]

def pivot (p : Rows × Tally) := (select true p ++ [p.2]).headD []
@[fun_prop] theorem pivot_poly : Poly pivot :=
  ((select_poly true).app (Easy.snd.pair (Easy.const []) |>.compose Easy.cons).poly).compose (Iter.leader []).poly

def swap (p : Rows × Tally) : List Op := [(p.2,pivot p),(pivot p,p.2),(p.2,pivot p)]
@[fun_prop] theorem swap_poly : Poly swap := by unfold swap; fun_prop

def step (p : Rows × Tally) :=
  let dest := select false (applyOps (swap p,p.1),p.2)
  swap p ++ polyPush Prod.swap (p.2,dest)

@[fun_prop] theorem step_poly : Poly step := by
  have h : Poly (fun p : Rows × Tally => select false (applyOps (swap p,p.1),p.2)) := by fun_prop
  exact swap_poly.app ((Easy.snd.poly.pair h).compose (Poly.push [] [] Easy.exchange.poly))

theorem step_eq (M : BinaryMatrix a) (k : Fin a) :
    step (walshQuadraticRows M,tally k.val) = (eliminationStep M k).map op := by
  let j := ((List.finRange a).find? (condition true M k)).getD k
  have p : pivot (walshQuadraticRows M,tally k.val) = tally j.val := by
    rw [pivot,select_eq]; exact firstMatch _ _ _
  have sw : swap (walshQuadraticRows M,tally k.val) = (swapRows k j).map op := by
    simp only [swap,p]; rfl
  simp only [step,sw,applyOps_eq,select_eq,polyPush,List.map_map,eliminationStep,List.map_append]
  rfl

#print axioms step_eq
#print axioms step_poly
#print axioms applyOps_poly
end
end AdaptiveTape.SharedExecution.AstraPredict.Gauss
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
