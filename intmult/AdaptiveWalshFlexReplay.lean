/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.CRTPositionRowCommandScan

/-! Charge a varying list of dependent passes once for its complete forest,
not once per pass. The instruction type can depend on the array geometry. -/
namespace AdaptiveTape.SharedExecution
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open private forest_cost from OAI.Computability.NearSquareRoot.CRTPositionRowCommandScan

theorem replay {I : Type} {A D : I → Type} (ops : (i : I) → List (A i))
    (key : (i : I) → A i → Tree) (box : (i : I) → D i → Tree)
    (next : (i : I) → D i → A i → D i) (x : (i : I) → D i) (time space : I → ℕ)
    (step : BoundedTask (fun z : (i : I) × {a // a ∈ ops i} × D i => time z.1)
      (fun z => space z.1) (fun z => .fork (key z.1 z.2.1) (box z.1 z.2.2))
      (fun z => box z.1 (next z.1 z.2.2 z.2.1)))
    (cap : ∀ i, (Task.forest (key i) (ops i)).count ≤ space i)
    (live : ∀ i d, (box i d).count ≤ space i) :
    BoundedTask (fun i => (ops i).length * time i + space i) space
      (fun i => .fork (Task.forest (key i) (ops i)) (box i (x i)))
      (fun i => box i ((ops i).foldl (next i) (x i))) := by
  let n i := (ops i).length
  let tag (i : I) (j : ℕ) := (((ops i).map (key i))[j]?).getD (Tree.atom false)
  let data i j := ((ops i).take j).foldl (next i) (x i)
  let visit (z : (i : I) × Fin (n i)) : (i : I) × {a // a ∈ ops i} × D i :=
    ⟨z.1, ⟨(ops z.1)[z.2.val],List.getElem_mem z.2.isLt⟩,data z.1 z.2.val⟩
  have elem i j (hj : j < n i) : tag i j = key i ((ops i)[j]) := by
    simp only [tag,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
  have forest i : Task.forest (tag i) (List.range (n i)) = Task.forest (key i) (ops i) := by
    have same : (List.range (n i)).map (tag i) = (ops i).map (key i) := by
      apply List.ext_getElem
      · simp [n]
      · intro j h₁ h₂
        rw [List.getElem_map,List.getElem_range,List.getElem_map]
        exact elem i j (by simpa only [List.length_map] using h₂)
    trans Task.forest id ((List.range (n i)).map (tag i))
    · exact (Task.forest_map id (tag i) _).symm
    rw [same, Task.forest_map]
    rfl
  have sweep := BoundedTask.indexedPasses n tag (fun i j => box i (data i j))
    (fun i _ => time i) (fun i _ => space i) space
    ((step.on visit).conform (fun _ => rfl) (fun _ => rfl)
      (fun z => by rw [elem _ _ z.2.isLt])
      (fun z => by dsimp only [visit,data]; rw [List.take_succ_eq_append_getElem z.2.isLt,List.foldl_append]; rfl))
    (fun i => (congrArg Tree.count (forest i)).trans_le (cap i)) (fun i _ _ => live i _) (fun _ _ _ => le_rfl)
  refine (sweep.mono (time' := fun i => (ops i).length * time i + space i) ?_ (fun _ => le_rfl)).conform
    (fun _ => rfl) (fun _ => rfl) (fun i => by simp [forest,data]) (fun i => by simp [data,n])
  intro i
  have h := (congrArg Tree.count (forest i)).trans_le (cap i)
  rw [forest_cost] at h
  simp only [Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul] at h ⊢
  unfold n at *
  omega

#print axioms replay
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
