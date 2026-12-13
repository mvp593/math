/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookTick
import OAI.Computability.NearSquareRoot.BoundedProgramForget

/-! Local closed summation. A query ticket or a ticket plus a prepared
bank can be consumed by the same combinator. No clock matrix is input. -/
namespace AdaptiveTape.NativeSite.AstraMint.BookSum
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
open NativeFieldCommon
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 512
variable {I X Y : Type} [Codec X] [Codec Y] {R N : I → ℕ}
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (S : I → Type) [∀ i, AddCommMonoid (S i)]
    (sendKey : ∀ i, Fin (n i) → X) (store : ∀ i, S i → Y) (term : ∀ i, Fin (n i) → S i)
    (seed : ∀ i, S i)

abbrev Index := Σ i, Fin (n i) × S i

def next (_ : I) (l : List ℕ) (j : ℕ) := l ++ [j]

theorem fold (i : I) (l b : List ℕ) : l.foldl (next i) b = b ++ l := by
  induction l generalizing b with
  | nil => simp
  | cons j l ih => rw [List.foldl_cons,ih]; simp [next]

def key (i : I) (j : ℕ) : Fin (n i) := if h : j < n i then ⟨j,h⟩ else ⟨0,hn i⟩

omit [Codec X] in
theorem packed (i : I) : (List.range (n i)).map (sendKey i ∘ key n hn i) = List.ofFn (sendKey i) := by
  apply List.ext_getElem <;> simp [key]
  intro j hj; rw [dite_eq_left hj]

def acc (i : I) (l : List ℕ) := seed i + (l.map (term i ∘ key n hn i)).sum

theorem step (i : I) (l : List ℕ) (j : ℕ) :
    acc n hn S term seed i l + term i (key n hn i j) = acc n hn S term seed i (next i l j) := by
  simp [acc,next,add_assoc]

theorem sum (i : I) : acc n hn S term seed i (List.range (n i)) = seed i + ∑ j, term i j := by
  have h : List.range (n i) = List.ofFn (fun j : Fin (n i) => j.val) := by
    apply List.ext_getElem <;> simp
  unfold acc; rw [h,List.map_ofFn,List.sum_ofFn]; simp [key]

variable {n S}

include hn in
theorem fast (width : Dom R n)
    (h : Fast (fun a : Index n S => R a.1) (fun a => N a.1)
      (fun a => (sendKey a.1 a.2.1,store a.1 a.2.2)) (fun a => store a.1 (a.2.2 + term a.1 a.2.1))) :
    Fast R N (fun i => (List.ofFn (sendKey i),store i (seed i)))
      (fun i => store i (seed i + ∑ j, term i j)) := by
  obtain ⟨C,e,hC⟩ := h.start
  have hs (i : I) (j : Fin (n i)) : size (sendKey i j,store i (seed i)) ≤ C*bill R N e i :=
    hC ⟨i,j,seed i⟩
  have hy : Fits R N (fun i => store i (seed i)) := by
    refine ⟨C,e,fun i => le_trans ?_ (hs i ⟨0,hn i⟩)⟩
    rw [size_prod]; dsimp; omega
  have hx : Fits R N (fun i => List.ofFn (sendKey i)) := by
    refine (((((Cost.clock R N e).times C).add (Cost.const _ _ 1)).factor width).add (Cost.const _ _ 1)).mono ?_
    intro i; rw [Nat.mul_comm _ (n i)]
    have h : ∀ x ∈ List.ofFn (sendKey i), size x ≤ C*bill R N e i := by
      intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact le_trans (by rw [size_prod]; dsimp; omega) (hs i j)
    simpa only [List.length_ofFn] using listSize_le h
  obtain ⟨d,t⟩ := h
  let P := fun i j => send (sendKey i (key n hn i j))
  let U := fun i l => send (store i (acc n hn S term seed i l))
  let tag := fun a : {s : ℕ × List ℕ × I // True} =>
    (⟨a.val.2.2,key n hn a.val.2.2 a.val.1,acc n hn S term seed a.val.2.2 a.val.2.1⟩ : Index n S)
  have f := Task.foldLeft P U next (fun i _ => bill R N d i) (D := fun _ _ => True)
    ((t.forget.on tag).conform (fun _ => rfl) (fun _ => rfl)
      (fun a => congrArg (send ∘ store a.val.2.2) (step n hn S term seed _ _ _)))
  refine Fast.task (hx.pair hy) (((Cost.clock R N d).factor width).add hx)
    ((f.on (fun i => ⟨(List.range (n i),[],i),fun _ _ => trivial⟩)).conform ?_ ?_ ?_)
  · intro i; simp only [Code.size,NativeFieldRowRate.costSum_const_local,List.length_range,← packed n hn sendKey i,
      ← Task.forest_send,Task.forest_map]; rfl
  · intro i; simp only [send_prod,← packed n hn sendKey i,← Task.forest_send,Task.forest_map,
      U,acc,List.map_nil,List.sum_nil,add_zero]; rfl
  · intro i; simp only [U,fold,List.nil_append,sum]
end
#print axioms fast
end AdaptiveTape.NativeSite.AstraMint.BookSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
