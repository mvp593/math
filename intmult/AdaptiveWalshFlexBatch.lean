/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFlow
import ScalingRunWords

/-! A single encoded row machine can be applied to a dependent family of
rows, charging the sum of its times plus one input traversal. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space
noncomputable section
set_option maxHeartbeats 400000

variable {I X Y : Type} [Codec X] [Codec Y]

private theorem batch {u : I → X} {v : I → Y} {t : I → ℕ}
    (e : Task t (send ∘ u) (send ∘ v)) :
    Task (fun l : List I => costSum t l + size (l.map u))
      (fun l => send (l.map u)) (fun l => send (l.map v)) := by
  have r := Task.mapTask (X := I) Unit (fun _ => send ∘ u) (fun _ => send ∘ v) (a := fun _ => t)
    (B := fun _ _ => True) (e.on (fun i : {x : Unit × I // True} => i.val.2))
  refine (r.on (fun l : List I => ⟨((),l),by simp⟩)).conform ?_ ?_ ?_ <;> intro l <;>
    simp only [Function.comp_def,← Task.forest_map,Task.forest_send,size]

theorem batchRows {n t : I → ℕ} (u : (i : I) → Fin (n i) → X) (v : (i : I) → Fin (n i) → Y)
    (e : Task (fun j : (i : I) × Fin (n i) => t j.1) (fun j => send (u j.1 j.2))
      (fun j => send (v j.1 j.2))) :
    Task (fun i => n i * t i + size (List.ofFn (u i)))
      (fun i => send (List.ofFn (u i))) (fun i => send (List.ofFn (v i))) := by
  let ix i : List ((j : I) × Fin (n j)) := (List.finRange (n i)).map (fun k => ⟨i,k⟩)
  have h := batch (u:=fun j : (i : I) × Fin (n i) => u j.1 j.2) (v:=fun j => v j.1 j.2) e
  refine (h.on ix).conform ?_ ?_ ?_ <;> intro i <;>
    simp only [ix,List.map_map,Function.comp_def,List.ofFn_eq_map,costSum,List.map_const',
      List.length_finRange,List.sum_replicate_nat]

/-- Enumerate *only* active ordinals; all copies along spectator axes are
made after evaluating the row, never by invoking it again. -/
theorem enumerate [Inhabited X] (x : I → Tally × X) (t : I → ℕ)
    (v : (i : I) → Fin (2^(x i).1.length) → Y)
    (e : Task (fun j : (i : I) × Fin (2^(x i).1.length) => t j.1)
      (fun j => send (x j.1,phrase (x j.1).1.length j.2.val)) (fun j => send (v j.1 j.2))) :
    Task (fun i => 2^(x i).1.length * (t i + size (x i)+1)) (fun i => send (x i))
      (fun i => send (List.ofFn (v i))) := by
  let u (i : I) (j : Fin (2^(x i).1.length)) := (x i,phrase (x i).1.length j.val)
  have step := batchRows u v e
  have gen := (rowInputs_task (Prod.fst : Tally × X → Tally) Easy.fst
    (fun p => by rw [size_prod]; omega) default).on x
  have eq i : rowInputs Prod.fst (x i) = List.ofFn (u i) := by
    apply List.ext_getElem <;> simp [rowInputs,scalingRunWords,u]
  simp only [eq] at gen
  apply (gen.compose step).bound 5
  intro i
  let n := 2^(x i).1.length
  have hx : size (x i).1 ≤ size (x i) := by rw [size_prod (x i)]; omega
  have s : size (List.ofFn (u i)) ≤ n*(2*size (x i)+2)+1 := by
    apply PhysicalWalshBank.size_rows_le _ (2*size (x i)+1)
    intro j
    unfold u
    rw [size_prod]; dsimp only
    rw [size_word,phrase_length]
    rw [size_tally] at hx; omega
  change n*(size (x i)+1) + (n*t i + size (List.ofFn (u i))) + 1 ≤ 5*(n*(t i+size (x i)+1)+1)
  ring_nf at s ⊢; omega

#print axioms enumerate
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
