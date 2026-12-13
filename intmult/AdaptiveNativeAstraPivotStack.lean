/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotRecipe

/-! One command per entire list of sparse coefficient-row invocations.
It consumes precisely the listed coefficient/source forests. There is
no uniform arity requirement across rows, and prices sum, not multiply. -/
namespace AdaptiveTape.AstraPivot.Recipe.Request
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot.Space
open Rows
noncomputable section
set_option maxHeartbeats 1200000

def source (j : Request) := j.work.wire

def answer (j : Request) := encode j.target

def bill (d : ℕ) (l : List Request) := costSum (fun j => j.work.meter d) l + 1

theorem input_size {d : ℕ} (hd : 2 ≤ d) (l : List Request) : size (l.map source) ≤ 21*bill d l := by
  induction l with
  | nil => exact (by change 1 ≤ 21*1; omega)
  | cons j t ih =>
    have hj : size (source j) ≤ 20*j.work.meter d := j.work.wire_size hd
    have hp : 0 < j.work.meter d := Nat.mul_pos (Nat.succ_pos _) (Row.unit_pos _ _)
    rw [List.map_cons,size_cons,show bill d (j::t) = j.work.meter d + bill d t by
      simp [bill,costSum,add_assoc]]; omega

theorem batch : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (bill d) (bill d)
    (fun l => send (l.map source)) (fun l => send (l.map answer)) := by
  obtain ⟨d,hd,t⟩ := uniform
  let a := fun j : Request => j.work.meter d
  have r := Task.mapTask (X := Request) Unit (fun _ => send ∘ source) (fun _ => send ∘ answer)
    (a := fun _ => a) (B := fun _ _ => True)
    (t.forget.on (fun i : {x : Unit × Request // True} => i.val.2))
  have h : Task (fun l : List Request => costSum a l + size (l.map source))
      (fun l => send (l.map source)) (fun l => send (l.map answer)) := by
    refine (r.on (fun l : List Request => ⟨((),l),by simp⟩)).conform ?_ ?_ ?_ <;> intro l <;>
      simp only [Function.comp_def,← Task.forest_map,Task.forest_send,size]
  refine ⟨d,hd,(BoundedTask.of_time h).bound 22 44 ?_ ?_⟩
  · intro l; have := input_size hd l; unfold bill at *; unfold a; omega
  · intro l; change size (l.map source) + (costSum a l + size (l.map source)) + 1 ≤ _
    have := input_size hd l; unfold bill at *; unfold a; omega
end
#print axioms batch
end AdaptiveTape.AstraPivot.Recipe.Request
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
