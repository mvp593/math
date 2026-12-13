/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import BoundedStages
import OAI.Computability.NearSquareRoot.BoundedProductRight
import OAI.Computability.IntegerMultiplication.Code.Fold
import OAI.Computability.IntegerMultiplication.Code.Auto

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Push
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 550000
variable {I D X Y : Type} [Codec D] [Codec X] [Codec Y]
variable (ds : I → List D) (x : I → X) (f : D × X → Y) (T V : I → ℕ)

def output (i : I) := (ds i).map (fun d => f (d,x i))
def advance (d : D) (a : X × List Y) := (a.1,a.2 ++ [f (d,a.1)])
private def ok (i : I) (d : D) (a : X × List Y) :=
  d ∈ ds i ∧ a.1 = x i ∧ size (d,a) ≤ V i ∧ size (advance f d a) ≤ V i

private theorem step (hv : ∀ i, V i ≤ T i)
    (run : BoundedTask (fun p : {p : I × D // p.2 ∈ ds p.1} => T p.val.1)
      (fun p => V p.val.1) (fun p => send (p.val.2,x p.val.1)) (fun p => send (f (p.val.2,x p.val.1)))) :
    BoundedTask (fun p : {p : I × D × X × List Y // ok ds x f V p.1 p.2.1 p.2.2} => T p.val.1)
      (fun p => V p.val.1) (fun p => send p.val.2) (fun p => send (advance f p.val.2.1 p.val.2.2)) := by
  let J := {p : I × D × X × List Y // ok ds x f V p.1 p.2.1 p.2.2}
  let a (p : J) := p.val.2
  let b (p : J) := (f ((a p).1,(a p).2.1),(a p).2)
  have prep : Easy (fun q : D × X × List Y => ((q.1,q.2.1),q.2)) := by fun_prop
  have finish : Easy (fun q : Y × X × List Y => (q.2.1,q.2.2 ++ [q.1])) := by fun_prop
  have mid : BoundedTask (fun p : J => T p.val.1) (fun p => V p.val.1)
      (fun p => send ((a p).1,(a p).2.1)) (fun p => send (b p).1) := by
    refine (run.on (fun p : J => ⟨(p.val.1,p.val.2.1),p.property.1⟩)).conform
      (fun _ => rfl) (fun _ => rfl) ?_ ?_ <;> intro p <;> simp only [a,b,p.property.2.1]
  refine (((BoundedTask.of_time prep).on a).compose (mid.left (fun p => send (a p).2))
    |>.compose ((BoundedTask.of_time finish).on b)).bound 5 5 ?_ ?_
  all_goals
    intro p
    have ha : size (a p) ≤ V p.val.1 := p.property.2.2.1
    have hb : size (b p) ≤ V p.val.1 := by
      have h : size (advance f (a p).1 (a p).2) ≤ V p.val.1 := p.property.2.2.2
      have e := size_append_right (a p).2.2 [f ((a p).1,(a p).2.1)]
      simp only [advance,b,size_prod,size_cons,size_nil] at e h ⊢; omega
    have hc := hv p.val.1
  · change size (a p)+T p.val.1+size (b p)+1 ≤ _; omega
  · change max (max (size (a p)+size (a p)) (V p.val.1+size (a p).2)) (size (b p)+size (b p))+1 ≤ _
    have : size (a p).2 ≤ size (a p) := by simp only [size_prod]; omega
    omega

private theorem stages (i : I) (l : List D) (ys : List Y)
    (hl : ∀ d ∈ l, d ∈ ds i) (hv : V i ≤ T i)
    (cap : size l + size (x i,ys) + size (l.map (fun d => f (d,x i))) ≤ V i) :
    ValidStages (ok ds x f V i) (advance f) l (x i,ys) ∧
    StageBudget (fun _ _ => V i) (V i) (advance f) l (x i,ys) ∧
    StageBudget (fun _ _ => T i) (T i) (advance f) l (x i,ys) ∧
    runStages (advance f) l (x i,ys) = (x i,ys ++ l.map (fun d => f (d,x i))) := by
  induction l generalizing ys with
  | nil =>
    have h : size (x i,ys) ≤ V i := by omega
    exact ⟨trivial,h,h.trans hv,by simp [runStages]⟩
  | cons d l ih =>
    have ha : size (x i,ys) ≤ V i := by omega
    have hc : size l + size (x i,ys ++ [f (d,x i)]) + size (l.map (fun d => f (d,x i))) ≤ V i := by
      have e := size_append_right ys [f (d,x i)]
      simp only [List.map_cons,size_cons,size_nil,size_prod] at e cap ⊢; omega
    obtain ⟨v,s,t,r⟩ := ih _ (fun e he => hl e (List.mem_cons_of_mem _ he)) hc
    have hd : size (d,x i,ys) ≤ V i := by simp only [size_prod,size_cons] at cap ⊢; omega
    have he : size (x i,ys ++ [f (d,x i)]) ≤ V i := by omega
    refine ⟨⟨⟨hl d (by simp),rfl,hd,he⟩,v⟩,⟨ha,by dsimp; omega,s⟩,⟨ha.trans hv,by dsimp; omega,t⟩,?_⟩
    rw [runStages,advance,r,List.append_assoc,List.map_cons]; rfl

/-- One shared operand remains resident. The row list does not contain copies of it. -/
theorem scan (hv : ∀ i, V i ≤ T i)
    (cap : ∀ i, size (ds i) + size (x i) + size (output ds x f i) + 2 ≤ V i)
    (run : BoundedTask (fun p : {p : I × D // p.2 ∈ ds p.1} => T p.val.1)
      (fun p => V p.val.1) (fun p => send (p.val.2,x p.val.1)) (fun p => send (f (p.val.2,x p.val.1)))) :
    BoundedTask (fun i => (T i+1)*((ds i).length+1)) V
      (fun i => send (ds i,x i)) (fun i => send (output ds x f i)) := by
  have prep : Easy (fun q : List D × X => (q.1,q.2,([] : List Y))) := by fun_prop
  have h i := stages ds x f T V i (ds i) [] (fun _ h => h) (hv i) (by
    have e := cap i; unfold output at e; simp only [size_prod,size_nil] at e ⊢; omega)
  have loop := runStages_bounded_separate (ok ds x f V) (advance f) (fun i _ _ => T i) (fun i _ _ => V i)
    (step ds x f T V hv run)
  have mid : BoundedTask (fun i => (T i+1)*(ds i).length+size (ds i)) (fun i => V i+size (ds i))
      (fun i => send (ds i,x i,([] : List Y))) (fun i => send (x i,output ds x f i)) := by
    refine (loop.on (fun i => ⟨(i,T i,V i,ds i,x i,[]),(h i).1,(h i).2.1,(h i).2.2.1⟩)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro i; simp only [(h i).2.2.2,List.nil_append,output]
  have a := (BoundedTask.of_time prep).on (fun i => (ds i,x i))
  have c := (BoundedTask.of_time (Easy.snd (X := X) (Y := List Y))).on (fun i => (x i,output ds x f i))
  refine ((a.compose mid).compose c).bound 5 5 ?_ ?_ <;> intro i
  all_goals
    have he := cap i
    have ht := hv i
  · change size (ds i,x i)+((T i+1)*(ds i).length+size (ds i))+size (x i,output ds x f i)+1 ≤ _
    rw [Nat.mul_succ (T i+1)]; simp only [size_prod]; omega
  · change max (max (size (ds i,x i)+size (ds i,x i)) (V i+size (ds i)))
      (size (x i,output ds x f i)+size (x i,output ds x f i))+1 ≤ _
    simp only [size_prod]; omega

#print axioms scan
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Push
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
