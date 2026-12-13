/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintNarrow

/-! A single reversible pass from the front of every row to one contiguous
column. The column (shift) index is short, row count arbitrary. -/
namespace AdaptiveTape.NativeSite.AstraMint.Narrow
open OAI.Computability.IntegerMultiplication Code
set_option maxHeartbeats 900000

variable {A : Type} [Codec A] [Inhabited A] {P : ℕ}

abbrev Rect (A : Type) := List (List A)
abbrev State (A : Type) := Rect A × Rect A

def rows (cs : List (Fin P → A)) : Rect A := List.ofFn fun i => cs.map (fun c => c i)
def cols (cs : List (Fin P → A)) : Rect A := cs.map List.ofFn

def pop (x : State A) : State A :=
  (x.1.map List.tail, x.1.map (fun l => l.headD default) :: x.2)

def trim (x : List A × Rect A) : List (A × List A) :=
  (cutLists (ruler x.1,zipSafe default [] x)).1

def undo (x : State A) : State A :=
  ((trim (x.2.headD [],x.1)).map (fun y => y.1 :: y.2),x.2.tail)

omit [Inhabited A] in
private theorem tail_easy : Easy (List.tail (α := A)) := by
  suffices e : List.tail (α := A) = (fun l => List.casesOn (motive := fun _ => List A) l [] (fun _ t => t))
    from e ▸ Easy.listCase [] Easy.snd
  funext l; cases l <;> rfl

theorem pop_easy : Easy (pop (A := A)) := by
  exact (Easy.fst.compose (Easy.mapping tail_easy)).pair
    (((Easy.fst.compose (Easy.mapping (Iter.leader default))).pair Easy.snd).compose Easy.cons)

private theorem trim_easy : Easy (trim (A := A)) :=
  (easy_cut (Easy.fst.ruler.pair (Easy.zipSafe default []))).fstCompose

theorem undo_easy : Easy (undo (A := A)) := by
  have h : Easy (fun x : State A => (x.2.headD [], x.1)) :=
    (Easy.snd.compose (Iter.leader [])).pair Easy.fst
  exact ((h.compose trim_easy).compose (Easy.mapping Easy.cons)).pair (Easy.snd.compose tail_easy)

omit [Codec A] in
private theorem trim_eq (a : List A) (b : Rect A) (h : a.length = b.length) :
    trim (a,b) = a.zip b := by
  simp only [trim,cutLists,ruler_length,zipSafe]
  rw [List.zip_append h,← show (a.zip b).length = a.length by simp [h]]
  simp

omit [Codec A] in
theorem pop_eq (c : Fin P → A) (l : List (Fin P → A)) (rest : Rect A) :
    pop (rows (c::l),rest) = (rows l,List.ofFn c :: rest) := by
  simp only [pop,rows,List.map_ofFn,Function.comp_def,List.map_cons,List.tail_cons,List.headD_cons]

omit [Codec A] in
theorem undo_eq (c : Fin P → A) (l : List (Fin P → A)) (rest : Rect A) :
    undo (rows l,List.ofFn c :: rest) = (rows (c::l),rest) := by
  simp only [undo,List.headD_cons,List.tail_cons,rows]
  rw [trim_eq _ _ (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp

def state (cs : List (Fin P → A)) (j : ℕ) : State A :=
  (rows (cs.drop j),cols ((cs.take j).reverse))

omit [Codec A] in
theorem transitions (cs : List (Fin P → A)) {j : ℕ} (hj : j < cs.length) :
    pop (state cs j) = state cs (j+1) ∧ undo (state cs (j+1)) = state cs j := by
  have h₁ : state cs j = (rows (cs[j] :: cs.drop (j+1)),cols (cs.take j).reverse) := by
    rw [state,List.drop_eq_getElem_cons hj]
  have h₂ : state cs (j+1) = (rows (cs.drop (j+1)),List.ofFn cs[j] :: cols (cs.take j).reverse) := by
    simp only [state,List.take_succ_eq_append_getElem hj,List.reverse_append,List.reverse_singleton,
      List.singleton_append,cols,List.map_cons]
  rw [h₁,h₂,pop_eq,undo_eq]; exact ⟨rfl,rfl⟩

#print axioms pop_easy
#print axioms undo_easy
#print axioms transitions
end AdaptiveTape.NativeSite.AstraMint.Narrow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
