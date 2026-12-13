/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationFold

/-! Serial outer output pass for interpolation. A caller supplies one bounded
per-coefficient task (sample scan, signed accumulation, and exact division).
The output pass preserves the sample bank as shared state and appends each
completed coefficient before advancing to the next one. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- Run a bounded per-coefficient computation serially over the coefficient
indices. The per-step task receives the shared sample bank and current output
prefix alongside one index. No coefficient results are accumulated in a
second bank. -/
theorem sharedCoefficientOutput_bounded
    {A D : Type*} [Codec A] [Codec D] [Inhabited A]
    (nodes : List A) (samples : D)
    (coefficientValue : A × D → Word)
    (time space : A × (D × List Word) → ℕ)
    (consume : BoundedTask time space
      (fun p : A × (D × List Word) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1,
        p.2.2 ++ [coefficientValue (p.1, p.2.1)]))) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun _ : Unit => send (nodes, samples))
      (fun _ => send (samples,
        nodes.map (fun node => coefficientValue (node, samples)))) := by
  let update (data : D) (node : A) (out : List Word) : List Word :=
    out ++ [coefficientValue (node, data)]
  obtain ⟨taskTime, taskSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded time space [] update consume
  have fold_map : ∀ (xs : List A) (data : D) (acc : List Word),
      xs.foldl (fun out node => update data node out) acc =
        acc ++ xs.map (fun node => coefficientValue (node, data)) := by
    intro xs
    induction xs with
    | nil => intro data acc; simp
    | cons node rest ih =>
        intro data acc
        simp only [List.foldl_cons]
        rw [ih]
        simp [update, List.append_assoc]
  have resultEq :
      nodes.foldl (fun out node => update samples node out) [] =
        nodes.map (fun node => coefficientValue (node, samples)) := by
    simpa using fold_map nodes samples []
  have task := fold.on (fun _ : Unit => (nodes, samples))
  refine ⟨(fun _ : Unit => taskTime (nodes, samples)),
    (fun _ : Unit => taskSpace (nodes, samples)), ?_⟩
  exact task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by
      change send (samples,
        nodes.foldl (fun out node => update samples node out) []) = _
      exact congrArg send (congrArg (Prod.mk samples) resultEq))

#print axioms sharedCoefficientOutput_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
