/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeMac
import BoundedStages

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 570000

abbrev TermPair := Grid.S × Grid.S
def bump (d : TermPair) (a : Grid.S) := update (a,d)
def total (ds : List TermPair) (a : Grid.S) := runStages bump ds a

theorem total_whole (ds : List TermPair) (a : Grid.S)
    (h : ∀ d ∈ ds, d.2.2.length ≤ a.2.length) :
    Grid.whole (total ds a) = Grid.whole a + (ds.map fun d => Grid.whole d.1 * Grid.whole d.2).sum := by
  induction ds generalizing a with
  | nil => simp [total,runStages]
  | cons d ds ih =>
    rw [show total (d::ds) a = total ds (bump d a) from rfl,ih _ (by
      intro e he
      rw [bump,update_width]
      exact (h e (List.mem_cons_of_mem _ he)).trans (by omega)),bump,
      update_whole _ _ _ (h d (by simp)),List.map_cons,List.sum_cons,add_assoc]

private def ok (g : ℕ × ℕ) (d : TermPair) (a : Grid.S) :=
  size (d,a) ≤ g.1 ∧ d.1.2.length ≤ g.2
private def ticks (g : ℕ × ℕ) := 8200*((g.1+1)*(g.2+2))
private def room (g : ℕ × ℕ) := 8200*(g.1+1)

private theorem step_task : BoundedTask
    (fun p : {p : (ℕ × ℕ) × TermPair × Grid.S // ok p.1 p.2.1 p.2.2} => ticks p.val.1)
    (fun p => room p.val.1) (fun p => send p.val.2) (fun p => send (bump p.val.2.1 p.val.2.2)) := by
  have swap : Easy (fun p : TermPair × Grid.S => (p.2,p.1)) := by fun_prop
  refine (((BoundedTask.of_time swap).compose (update_task.on (fun p : TermPair × Grid.S => (p.2,p.1)))).on
    (fun p : {p : (ℕ × ℕ) × TermPair × Grid.S // ok p.1 p.2.1 p.2.2} => p.val.2)).mono ?_ ?_ <;> rintro ⟨⟨⟨m,b⟩,d,a⟩,hm,hb⟩
  · change size (d,a) + 8192*((size (a,d)+1)*(d.1.2.length+2)) ≤ 8200*((m+1)*(b+2))
    change size (d,a) ≤ m at hm
    have h : size (a,d)+1 ≤ m+1 := by simp only [size_prod] at hm ⊢; omega
    have l := Nat.mul_le_mul h (Nat.add_le_add_right (show d.1.2.length ≤ b from hb) 2)
    have : m+1 ≤ (m+1)*(b+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · change max (size (d,a)+size (d,a)) (8192*(size (a,d)+1)) ≤ 8200*(m+1)
    change size (d,a) ≤ m at hm
    simp only [size_prod] at hm ⊢; omega

private theorem safe (g : ℕ × ℕ) (ds : List TermPair) (a : Grid.S)
    (hm : size (ds,a) ≤ g.1) (hb : ∀ d ∈ ds, d.1.2.length ≤ g.2) :
    ValidStages (ok g) bump ds a ∧ StageBudget (fun _ _ => room g) (room g) bump ds a ∧
      StageBudget (fun _ _ => ticks g) (ticks g) bump ds a ∧ size (total ds a) ≤ g.1 := by
  have hr : g.1 ≤ room g := by unfold room; omega
  have ht : g.1 ≤ ticks g := by
    have : g.1+1 ≤ (g.1+1)*(g.2+2) := Nat.le_mul_of_pos_right _ (by omega)
    unfold ticks; omega
  have ha : size a ≤ g.1 := by simp only [size_prod] at hm ⊢; omega
  induction ds generalizing a with
  | nil => exact ⟨trivial,ha.trans hr,ha.trans ht,ha⟩
  | cons d ds ih =>
    have hl : size (ds,bump d a) ≤ g.1 := by
      have hu : (bump d a).2.length = a.2.length + d.1.2.length + 1 := update_width a d.1 d.2
      simp only [size_prod,size_cons,size_word,size_bit,hu] at hm ⊢; omega
    obtain ⟨v,s,t,last⟩ := ih _ hl (fun e he => hb e (List.mem_cons_of_mem _ he))
      (by simp only [size_prod] at hl ⊢; omega)
    exact ⟨⟨⟨by simp only [size_prod,size_cons] at hm ⊢; omega,hb d (by simp)⟩,v⟩,
      ⟨ha.trans hr,by dsimp; omega,s⟩,⟨ha.trans ht,by dsimp; omega,t⟩,last⟩

theorem total_size (ds : List TermPair) (a : Grid.S) (b : ℕ) (hb : ∀ d ∈ ds, d.1.2.length ≤ b) :
    size (total ds a) ≤ size (ds,a) := (safe (size (ds,a),b) ds a le_rfl hb).2.2.2

theorem total_task {I : Type} (ds : I → List TermPair) (a : I → Grid.S) (b : I → ℕ)
    (hb : ∀ i d, d ∈ ds i → d.1.2.length ≤ b i) :
    BoundedTask (fun i => 8210*((size (ds i,a i)+1)*(b i+2))*((ds i).length+1))
      (fun i => 8210*(size (ds i,a i)+1)) (fun i => send (ds i,a i)) (fun i => send (total (ds i) (a i))) := by
  let g i := (size (ds i,a i),b i)
  have h i := safe (g i) (ds i) (a i) le_rfl (hb i)
  have loop := runStages_bounded_separate ok bump (fun g _ _ => ticks g) (fun g _ _ => room g) step_task
  refine (loop.on (fun i => ⟨(g i,ticks (g i),room (g i),ds i,a i),(h i).1,(h i).2.1,(h i).2.2.1⟩)).mono ?_ ?_ <;> intro i
  · change (ticks (g i)+1)*(ds i).length+size (ds i) ≤ _
    dsimp only [ticks,g]
    have hl : size (ds i)+1 ≤ (size (ds i,a i)+1)*(b i+2) :=
      le_trans (by simp only [size_prod]; omega : size (ds i)+1 ≤ size (ds i,a i)+1) (Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.mul_add _ (ds i).length 1,Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  · change room (g i)+size (ds i) ≤ _
    simp only [room,g,size_prod]; omega

#print axioms total_task
#print axioms total_whole
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
