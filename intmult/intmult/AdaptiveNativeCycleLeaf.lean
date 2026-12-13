/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace AdaptiveTape.NativeCycle

open NativePairLoop.Path

/-- Weight of a token on the leaf paths: `coeff q c` contributes
`c * termVal x q`, exactly its leaf summand; the other tokens never occur
on `.leaf` paths at stage `0` and are given weight `0`. -/
def leafWeight {K : Type*} [CommRing K] (x : ℕ → K) : Tok → K
  | .coeff q c => (c : K) * Formula.termVal x q
  | .clockTest _ _ _ _ => 0
  | .phase _ => 0
  | .advance _ _ => 0

/-- Group a list sum by the first coordinate of its entries, over all
`q < m`, assuming every entry has first coordinate `< m`. -/
theorem list_sum_map_fiberwise_range {K : Type*} [CommRing K] (a : ℕ × ℤ → K)
    (m : ℕ) (cs : List (ℕ × ℤ)) (hcs : ∀ p ∈ cs, p.1 < m) :
    (cs.map a).sum =
      ∑ q ∈ Finset.range m, ((cs.filter (fun c => c.1 = q)).map a).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    have hp : p.1 < m := hcs p (by simp)
    have hcs' : ∀ q ∈ cs, q.1 < m := fun q hq => hcs q (List.mem_cons_of_mem p hq)
    have hsplit : ∀ q : ℕ,
        (((p :: cs).filter (fun c => c.1 = q)).map a).sum =
          (if p.1 = q then a p else 0) +
            ((cs.filter (fun c => c.1 = q)).map a).sum := by
      intro q
      by_cases h : p.1 = q <;> simp [h]
    simp only [List.map_cons, List.sum_cons, ih hcs']
    rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib]
    have hsum : (∑ q ∈ Finset.range m, (if p.1 = q then a p else 0)) = a p := by
      rw [Finset.sum_ite_eq]
      simp [hp]
    rw [hsum]

/-- Evaluation of a leaf, as a sum over queries `q < m` and over the paths of
the leaf at stage `0` for query `q`, of the product of the weights
`coeff q c ↦ c * termVal x q` along the path.  Assumption: every query index
occurring in `cs` is `< m`. -/
theorem Formula.eval_leaf_eq_sum_paths {K : Type*} [CommRing K]
    (x : ℕ → K) (m : ℕ) (cs : List (ℕ × ℤ))
    (hcs : ∀ p ∈ cs, p.1 < m) :
    Formula.eval x (.leaf cs) =
      ∑ q ∈ Finset.range m,
        ((Formula.paths (.leaf cs) 0 q).map
          (fun path => (path.map (leafWeight x)).prod)).sum := by
  have hpath : ∀ q : ℕ, Formula.paths (.leaf cs) 0 q =
      (cs.filter (fun c => c.1 = q)).map (fun c => [Tok.coeff c.1 c.2]) := by
    intro q
    simp only [Formula.paths, Formula.clauses]
    have hself : ((cs.filter (fun c => c.1 = q)).map
          (fun c => (⟨0, 1, [Tok.coeff c.1 c.2]⟩ : Formula.Clause))).filter
            (Formula.Clause.active 0) =
        (cs.filter (fun c => c.1 = q)).map
          (fun c => (⟨0, 1, [Tok.coeff c.1 c.2]⟩ : Formula.Clause)) := by
      rw [List.filter_eq_self]
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨c, _, rfl⟩ := hy
      rfl
    rw [hself, List.map_map]
    rfl
  rw [Formula.eval, list_sum_map_fiberwise_range _ m cs hcs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [hpath q, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [leafWeight]

#print axioms list_sum_map_fiberwise_range
#print axioms Formula.eval_leaf_eq_sum_paths

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
