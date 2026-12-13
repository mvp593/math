/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI
import AdaptiveNativeCompilerLeaf
import AdaptiveNativeCycleLeaf

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveTape.NativeFieldZmod

variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Leaf action at stage `0` (03 §2 leaf invariant, 04 §1 trace on the leaf):
the compiled action of a leaf is scalar multiplication by its formula
evaluation, provided every leaf query index is `≤ m` (so it is covered by
the ABI sum over `range (m+1)`) and every coefficient word represents its
integer coefficient in `ZMod p`. -/
theorem action_leaf_apply (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (cs : List (ℕ × ℤ)) (y : Vec p l.n)
    (hcs : ∀ pair ∈ cs, pair.1 ≤ m)
    (hcoeff : ∀ (q : ℕ) (z : ℤ), wordValZ p (a.coeff q z) = (z : ZMod p)) :
    action a w m x (.leaf cs) 0 y = (Formula.eval x (.leaf cs)) • y := by
  -- Unfold the ABI action and push the application through the finite sum.
  have h1 : action a w m x (.leaf cs) 0 y
      = ∑ q ∈ Finset.range (m + 1),
          Formula.termVal x q •
            evalPaths (tokAct (M := p) a.emit w) y
              (Formula.paths (.leaf cs) 0 q) := by
    rw [action, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro q _hq
    rw [LinearMap.smul_apply, evalPathsLinearMap_apply]
  rw [h1]
  -- The CompilerLeaf theorem evaluates each query path list as a scalar
  -- multiple of `y` by the integer coefficients selected by `q`.
  have hq : ∀ q ∈ Finset.range (m + 1),
      Formula.termVal x q •
          evalPaths (tokAct (M := p) a.emit w) y
            (Formula.paths (.leaf cs) 0 q)
        = ((cs.filter fun c => c.1 = q).map
            fun c => (c.2 : ZMod p) * Formula.termVal x q).sum • y := by
    intro q _hq
    rw [evalPaths_leaf_zero_int (M := p) a w q cs y hcoeff]
    rw [smul_smul]
    congr 1
    rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro c _hc
    simp [mul_comm]
  rw [Finset.sum_congr rfl hq, ← Finset.sum_smul]
  congr 1
  -- The CycleLeaf theorem groups the leaf sum over all queries `< m+1`;
  -- the bound `≤ m` is exactly `< m+1`.  `Formula.eval` on a leaf is the
  -- ungrouped list sum over `cs`.
  have hcs' : ∀ pair ∈ cs, pair.1 < m + 1 := by
    intro pair hpair
    have := hcs pair hpair
    omega
  have h2 := Formula.eval_leaf_eq_sum_paths (K := ZMod p) x (m + 1) cs hcs'
  rw [Formula.eval] at h2 ⊢
  rw [h2]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [Formula.paths_leaf_zero]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hc1 : c.1 = q := by simpa using (List.mem_filter.mp hc).2
  simp [leafWeight, hc1]

#print axioms action_leaf_apply

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
