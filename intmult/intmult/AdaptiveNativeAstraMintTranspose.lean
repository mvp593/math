/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintColumn

namespace AdaptiveTape.NativeSite.AstraMint.Narrow
open OAI.Computability.IntegerMultiplication Code Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 900000

variable {I A : Type} [Codec A]

def overhead (p r b : ℕ) := 1+p*(1+r*(b+1)+1) + (1+r*(1+p*(b+1)+1)) + 1

theorem state_le {p r b : ℕ} (cs : List (Fin p → A)) (h : cs.length = r)
    (hb : ∀ a ∈ cs, ∀ u, size (a u) ≤ b) (j : ℕ) : size (state cs j) ≤ overhead p r b := by
  have hr : size (rows (cs.drop j)) ≤ 1+p*(1+r*(b+1)+1) := by
    apply sizeTab; intro u
    refine (sizeList _ (B := b) ?_).trans ?_
    · intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      exact hb _ (List.mem_of_mem_drop hc) _
    rw [List.length_map,List.length_drop,h]; gcongr; omega
  have hc : size (cols (cs.take j).reverse) ≤ 1+r*(1+p*(b+1)+1) := by
    refine (sizeList _ (B := 1+p*(b+1)) ?_).trans ?_
    · intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      exact sizeTab _ (hb _ (List.mem_of_mem_take (List.mem_reverse.mp hc)))
    rw [cols,List.length_map,List.length_reverse,List.length_take,h]; gcongr; omega
  exact Nat.add_le_add (Nat.add_le_add hr hc) le_rfl

variable {P R B : I → ℕ} (f : (i : I) → Fin (R i) → Fin (P i) → A)

def outer (i : I) := List.ofFn (fun u : Fin (P i) => List.ofFn (fun j => f i j u))
def inner (i : I) := List.ofFn (fun j => List.ofFn (f i j))

omit [Codec A] in
theorem endpoints (i : I) : state (List.ofFn (f i)) 0 = (outer f i,[]) ∧
    state (List.ofFn (f i)) (R i) = (fill [] (tally (P i)),(inner f i).reverse) := by
  have nilRows : rows ([] : List (Fin (P i) → A)) = fill [] (tally (P i)) := by
    rw [rows,fill_eq,tally_length]; apply List.ext_getElem (by simp); intros; simp
  have t : (List.ofFn (f i)).take (R i) = List.ofFn (f i) := List.take_of_length_le (by simp)
  have d : (List.ofFn (f i)).drop (R i) = [] := List.drop_eq_nil_of_le (by simp)
  constructor
  · simp only [state,rows,outer,cols,List.drop_zero,List.take_zero,List.reverse_nil,List.map_nil,
      List.map_ofFn,Function.comp_def]
  · simp only [state,t,d,nilRows,cols,inner,List.map_reverse,List.map_ofFn,Function.comp_def]

variable [Inhabited A]

def budget (P R B : I → ℕ) (i : I) := (R i+1)*(overhead (P i) (R i) (B i)+1)

theorem transpose (hb : ∀ i j u, size (f i j u) ≤ B i) :
    BoundedTask (budget P R B) (budget P R B)
      (fun i => send (tally (R i),(outer f i,([] : Rect A))))
      (fun i => send (fill ([] : List A) (tally (P i)),(inner f i).reverse)) ∧
    BoundedTask (budget P R B) (budget P R B)
      (fun i => send (tally (R i),fill ([] : List A) (tally (P i)),(inner f i).reverse))
      (fun i => send (outer f i,([] : Rect A))) := by
  have sz i := state_le (List.ofFn (f i)) (List.length_ofFn) (b := B i) (by
    intro c hc; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc; exact hb i j)
  constructor
  · have h := repeatPass (n := R) (fun i j => state (List.ofFn (f i)) j) pop_easy
      (fun i j _ => sz i j) (fun i _ hj => (transitions _ (by rwa [List.length_ofFn])).1)
    exact h.conform (fun _ => rfl) (fun _ => rfl)
      (fun i => by rw [(endpoints f i).1]) (fun i => congrArg send (endpoints f i).2)
  have h := repeatPass (n := R) (fun i j => state (List.ofFn (f i)) (R i-j)) undo_easy
    (fun i _ _ => sz i _) (fun i j hj => by
      rw [show R i-j = R i-(j+1)+1 by omega]
      exact (transitions _ (by rw [List.length_ofFn]; omega)).2)
  exact h.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [Nat.sub_zero,(endpoints f i).2])
    (fun i => by rw [Nat.sub_self,(endpoints f i).1])

#print axioms transpose
end AdaptiveTape.NativeSite.AstraMint.Narrow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
