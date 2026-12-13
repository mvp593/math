/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLedger

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Film
noncomputable section
set_option maxHeartbeats 470000
variable {P : Parent}

def chargedTerm (x : P.Bank) (i : Film.Index P.k) (q : Query P.k) (v : View P) : Sheet P :=
  Gauge.changeRows (entryQ (extract v (read (Gauge.push x))) i q)

def freeTerm (x : P.Bank) (g : Rect P.k) (v : View P) : Sheet P :=
  Gauge.changeRows (freeQ (extract v (read (Gauge.push x))) g)

def increments (x : P.Bank) (v : View P) : Sheet P :=
  ((List.finRange (chargedRectCount P.k)).map fun i =>
    ((scheduledChargedEntries P.k).map fun q => chargedTerm x i q v).sum).sum +
  ((freeList P.k).map fun g => freeTerm x g v).sum

private theorem fold_add {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) (a : β) :
    l.foldl (fun s i => s + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih,add_assoc]

private theorem gauge_sum {α : Type} (l : List α) (f : α → Sheet P) :
    (l.map (fun i => Gauge.changeRows (f i))).sum = Gauge.changeRows (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]; rfl

theorem ideal_sum (x : P.Bank) (v : View P) :
    startQ (extract v (read x)) + increments x v = pencilQ (extract v (read x)) := by
  let y := extract v (read (Gauge.push x))
  have e : Gauge.changeRows y = extract v (read x) := by
    funext w b z
    simp only [Gauge.changeRows,y,Film.extract,Gauge.push,liftRows,read_write,Equiv.symm_apply_apply]
  have row (i : Film.Index P.k) : ((scheduledChargedEntries P.k).map (fun q => chargedTerm x i q v)).sum =
      Gauge.changeRows (chargedQ y (rowAt i)) := by
    have t := charged_fold y 0 i
    rw [fold_add,zero_add,zero_add] at t
    exact (gauge_sum (P:=P) _ (entryQ y i)).trans (congrArg Gauge.changeRows t)
  have p : pencilQ (extract v (read x)) = Gauge.changeRows (pencilQ y) := by
    rw [pencil_exact,pencil_exact,← Gauge.pencil,e]
  rw [p,increments]
  simp_rw [row]
  have ft : ((freeList P.k).map (fun g => freeTerm x g v)).sum = Gauge.changeRows ((freeList P.k).map (freeQ y)).sum :=
    gauge_sum (P:=P) (freeList P.k) (freeQ y)
  rw [gauge_sum (P:=P) _ (fun i => chargedQ y (rowAt i)),ft,pencilQ,← list_eq,List.foldl_map,fold_add,fold_add,← add_assoc]
  have init : startQ (extract v (read x)) = Gauge.changeRows (startQ y) := by rw [← e]; rfl
  rw [init]; rfl

#print axioms ideal_sum
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
