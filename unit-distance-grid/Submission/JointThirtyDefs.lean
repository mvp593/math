/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.UnitDistanceStatement

namespace GridRefinement.JointThirty

abbrev Edges := Fin 6 × Fin 5
abbrev Vertices := Fin 6 ⊕ Fin 5

def tree : Finset Edges :=
  {(0,3), (1,3), (2,4), (3,4), (4,0), (4,1), (5,2), (5,3), (5,4), (4,4)}

def bar {F : Type*} [Field F] (p q H U : F × F) : F :=
  (p.2 - q.2) * (H.1 - U.1) + (p.1 - q.1) * (H.2 - U.2)

def area {F : Type*} [Field F] (x y z : F × F) : F :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

def quad {F : Type*} [Field F] (c : Fin 6 → F) (x : F × F) : F :=
  c 0 + c 1 * x.1 + c 2 * x.2 + c 3 * x.1 ^ 2 + c 4 * x.1 * x.2 + c 5 * x.2 ^ 2

def OnLine {F : Type*} [Field F] {n : ℕ} [NeZero n] (x : Fin n → F × F) : Prop :=
  ∀ i, area (x 0) (x 1) (x i) = 0

def QuadClosure {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  ∀ c : Fin 6 → F,
    (∀ i : Fin 6, i.val < 4 → quad c (p i) = 0) →
    (∀ j : Fin 5, j.val < 3 → quad c (q j) = 0) →
    (∀ i, quad c (p i) = 0) ∧ (∀ j, quad c (q j) = 0)

def CoreData {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  Function.Injective (fun i => (p i).1) ∧ Function.Injective (fun j => (q j).1) ∧
  (∀ i j, (p i).1 ≠ (q j).1) ∧
  ((OnLine p ∧ ∀ j, area (p 0) (p 1) (q j) = 0) ∨
   ((∀ i i' j, i ≠ i' → area (p i) (p i') (q j) ≠ 0) ∧
    (∀ j j' i, j ≠ j' → area (q j) (q j') (p i) ≠ 0) ∧
    ((OnLine p ∧ OnLine q) ∨
     (OnLine p ∧ area (q 0) (q 1) (q 2) ≠ 0) ∨
     (area (p 0) (p 1) (p 2) ≠ 0 ∧ OnLine q) ∨
     (area (p 0) (p 1) (p 2) ≠ 0 ∧ area (q 0) (q 1) (q 2) ≠ 0 ∧ QuadClosure p q))))

def eqOnComplement {F : Type*} [Field F] (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Prop :=
  ∀ (H : Fin 6 → F × F) (U : Fin 5 → F × F),
    (∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (H e.1) (U e.2) = 0) →
    ∀ i j, bar (p i) (q j) (H i) (U j) = 0

end GridRefinement.JointThirty
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
