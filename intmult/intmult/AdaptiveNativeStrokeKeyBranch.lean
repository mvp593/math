/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAssignFuel
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokeKeyProducts

namespace AdaptiveTape.StrokeMinor.Incidence
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot
open FunctionOrder KeyProducts
noncomputable section
set_option maxHeartbeats 560000

abbrev BranchInput := (List RowKey × List Row × Tally) × List Tally × List Tally

def branch (q : BranchInput) : List Key :=
  (assignments (q.2.1,q.1.1,q.1.2.2)).product (assignments (q.2.2,q.1.2.1,q.1.2.2))

theorem branch_poly : Poly branch := by
  have ha : Poly (fun q : BranchInput => (q.2.1,q.1.1,q.1.2.2)) := by fun_prop
  have hb : Poly (fun q : BranchInput => (q.2.2,q.1.2.1,q.1.2.2)) := by fun_prop
  exact ((ha.compose assignments_poly).pair (hb.compose assignments_poly)).compose productLists_poly

theorem product_map {A B C D : Type} (f : A → B) (g : C → D) (xs : List A) (ys : List C) :
    (xs.map f).product (ys.map g) = (xs.product ys).map (fun z => (f z.1,g z.2)) := by
  simp only [List.product, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

variable {h p k M N : ℕ} {hp : 0 < p} (s : FarRectangles.Support h p)

abbrev Active := coords (fun i => i ∈ s.val)
abbrev Inactive := coords (fun i => i ∉ s.val)

def tags (a : {i : Fin h // i ∈ s.val}) := tally a.val.val
def other (a : {i : Fin h // i ∉ s.val}) := tally a.val.val

theorem branch_eq (ha : (Active s).Perm Finset.univ.toList) (hb : (Inactive s).Perm Finset.univ.toList)
    (e : FarRectangles.Key h p k hp ≃ Fin M) (w : FarRectangles.Word h k ≃ Fin N)
    {fuel : ℕ} (hm : M ^ (Active s).length ≤ fuel) (hn : N ^ (Inactive s).length ≤ fuel) :
    branch ((List.ofFn (fun i => rowKey (e.symm i)),List.ofFn (fun i => row (w.symm i)),tally fuel),
      (Active s).map (tags s),(Inactive s).map (other s)) =
      ((functionsList ha e).product (functionsList hb w)).map
        (fun z => key (⟨s,z⟩ : FarRectangles.LabelKey h p k hp)) := by
  simp only [branch]
  rw [assignments_eq ha e (tags s) rowKey hm,assignments_eq hb w (other s) row hn,product_map]
  rfl

#print axioms branch_poly
#print axioms branch_eq
end
end AdaptiveTape.StrokeMinor.Incidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
