/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitPlacement
import AdaptiveWalshStateEqL0
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileBase

/-! Identify the stored strided base command with a three-MAC trajectory
on the same physical cells. Both arithmetic guards are explicit. -/
namespace AdaptiveTape.SharedExecution.VisitBase
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint Space
open LevelRecursion StateEqL0 VisitPlacement PhysicalWalshCompile
noncomputable section

private theorem digit_div (q : ℕ) {s : ℕ} (r : Fin s) : (q*s+r.val)/s = q := by
  rw [Nat.add_comm,Nat.mul_comm q,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt r.isLt),
    Nat.div_eq_of_lt r.isLt,Nat.zero_add]

private theorem base_at {s : Shape} (x : Data s) (q : ℕ) (r : Fin s.suff) (b : Fin 4) :
    base s x ((q*4+b.val)*s.suff+r.val) =
      PhysicalWalshBase.transform (fun j => x ((q*4+j.val)*s.suff+r.val)) b := by
  have div : ((q*4+b.val)*s.suff+r.val)/s.suff = q*4+b.val := digit_div _ r
  have rem : ((q*4+b.val)*s.suff+r.val)%s.suff = r.val := Nat.mul_add_mod_of_lt r.isLt
  have eq : (⟨((q*4+b.val)*s.suff+r.val)/s.suff%4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = b := by
    apply Fin.ext; simp only [div,Nat.mul_add_mod_of_lt b.isLt]
  rw [base_apply,eq]
  apply congrArg (fun z => PhysicalWalshBase.transform z b)
  funext j
  rw [div,rem,digit_div _ b]

private theorem cast_transform {m n : ℕ} (h : m = n) (x : Fin 4 → Dusk.Grain m) (b : Fin 4) :
    PhysicalWalshBase.transform (fun j => cast (congrArg Dusk.Grain h) (x j)) b =
      cast (congrArg Dusk.Grain h) (PhysicalWalshBase.transform x b) := by cases h; rfl

private theorem mark_cast {m n : ℕ} (h : m = n) (x : Dusk.Grain m) :
    Dusk.mark (cast (congrArg Dusk.Grain h) x) = Dusk.mark x := by cases h; rfl

variable {A k : ℕ} {s : Shape} (w : s.w = componentBits k)
    (e : Fin (s.pref*s.suff*4) ≃ Fin (count A s))
    (index : ∀ (q : Fin s.pref) (r : Fin s.suff) (b : Fin 4),
      (e (terminalCells _ (finProdFinEquiv (q,r),b))).val = (q.val*4+b.val)*s.suff+r.val)
    (x : Fin (count A s) → Record k)

def finished := walshArrayRecords (terminalSegGeneral e.toEmbedding x).2 x
  (terminalSegGeneral e.toEmbedding x).1

include index in
theorem at_record (fit : SeqFitsAtLevelZero e.toEmbedding x) (i : Fin (count A s)) :
    base s (bankToData w x) i.val = cast (congrArg Dusk.Grain w.symm) (finished e x i) := by
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨⟨g,b⟩,rfl⟩ := (terminalCells (s.pref*s.suff)).surjective a
  obtain ⟨⟨q,r⟩,rfl⟩ := (finProdFinEquiv (m := s.pref) (n := s.suff)).surjective g
  let pos (j : Fin 4) := e (terminalCells _ (finProdFinEquiv (q,r),j))
  have eq : (fun j : Fin 4 => bankToData w x ((q.val*4+j.val)*s.suff+r.val)) =
      (fun j => cast (congrArg Dusk.Grain w.symm) (x (pos j))) := by
    funext j
    rw [← index q r j]
    exact bankToData_val w x (pos j)
  have h : finished e x (pos b) = PhysicalWalshBase.transform (fun j => x (pos j)) b := by
    unfold finished
    rw [terminalSegGeneral_records]
    exact terminalLane_out_eq_transform_level_zero e.toEmbedding x _ b fit
  rw [index,base_at,eq]
  exact (cast_transform w.symm (fun j => x (pos j)) b).trans (congrArg _ h.symm)

private theorem flat_of_records (y : Data s) (z : Fin (count A s) → Record k)
    (h : ∀ i : Fin (count A s), y i.val = cast (congrArg Dusk.Grain w.symm) (z i)) :
    flat A s y = List.ofFn (Dusk.mark ∘ z) := by
  apply List.ext_getElem
  · simp [flat]
  intro i hi hj
  have ht : i < count A s := by simpa [flat] using hi
  simp only [flat,List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply]
  exact (congrArg Dusk.mark (h ⟨i,ht⟩)).trans (mark_cast w.symm _)

include index in
theorem run_terminal (hz : s.level = 0) (fit : SeqFitsAtLevelZero e.toEmbedding x)
    (room : baseGuard s (bankToData w x)) (env : Env) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
    let budget := terminal.factor * (allowance A terminal.degree s + 1)
    BoundedFits env terminal.command
      (pile 0 (send (Header.wire A s,List.ofFn (Dusk.mark ∘ x))) r)
      (pile 0 (send (Header.wire A s,List.ofFn (Dusk.mark ∘ finished e x))) r)
      budget (b+budget) budget := by
  have h := terminal.run A s (bankToData w x) hz room env r b hr
  rw [buffer,buffer,flat_of_records w _ x (bankToData_val w x),
    flat_of_records w _ (finished e x) (at_record w e index x fit)] at h
  exact h

#print axioms run_terminal
end
end AdaptiveTape.SharedExecution.VisitBase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
