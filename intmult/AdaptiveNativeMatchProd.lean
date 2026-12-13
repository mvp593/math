/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal
open scoped TensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Stage action of a product formula splits at the left factor's length. -/
theorem action_prod (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (u v : Formula) (s : ℕ) :
    action a w m x (.prod u v) s =
      if s < u.stageLen then action a w m x u s
      else action a w m x v (s - u.stageLen) := by
  by_cases hs : s < u.stageLen <;> simp [action, hs, Formula.paths_prod]

/-- The tensor-product basis used in `Pencil.prod`, reindexed to `Fin (m * n)`. -/
def prodBasis (m n : ℕ) :
    Module.Basis (Fin (m * n)) (ZMod p) (Vec p m ⊗[ZMod p] Vec p n) :=
  ((Pi.basisFun (ZMod p) (Fin m)).tensorProduct
    (Pi.basisFun (ZMod p) (Fin n))).reindex finProdFinEquiv

variable {m n s t : ℕ} {a c : ZMod p} (L : Pencil p m s a) (R : Pencil p n t c)

/-- The operator list of a product pencil is the conjugated site list. -/
theorem pencil_prod_ops :
    (L.prod R).ops =
      (siteList L.ops R.ops).map (conjByEquivFun (prodBasis m n)).toAlgHom := rfl

/-- Left interval (`i < s`): a left tensor factor, conjugated to coordinates. -/
theorem pencil_prod_ops_getElem?_left {i : ℕ} (hi : i < s) :
    (L.prod R).ops[i]? =
      Option.map (fun f => conjByEquivFun (prodBasis m n) (leftTensorEnd f)) L.ops[i]? := by
  have hi' : i < L.ops.length := by rw [L.len]; exact hi
  rw [pencil_prod_ops, List.getElem?_map, siteList_getElem?_left hi', Option.map_map]
  rfl

/-- Right interval (`s ≤ i`): a right tensor factor at `i - s`, conjugated. -/
theorem pencil_prod_ops_getElem?_right {i : ℕ} (hi : s ≤ i) :
    (L.prod R).ops[i]? =
      Option.map (fun f => conjByEquivFun (prodBasis m n) (rightTensorEnd f)) R.ops[i - s]? := by
  have hi' : L.ops.length ≤ i := by rw [L.len]; exact hi
  rw [pencil_prod_ops, List.getElem?_map, siteList_getElem?_right hi', Option.map_map]
  rw [L.len]
  rfl

/-- Combined `getElem?` formula, split at the left factor length `s`. -/
theorem pencil_prod_ops_getElem? {i : ℕ} :
    (L.prod R).ops[i]? =
      if i < s then
        Option.map (fun f => conjByEquivFun (prodBasis m n) (leftTensorEnd f)) L.ops[i]?
      else
        Option.map (fun f => conjByEquivFun (prodBasis m n) (rightTensorEnd f)) R.ops[i - s]? := by
  by_cases hi : i < s
  · rw [if_pos hi]; exact pencil_prod_ops_getElem?_left L R hi
  · rw [if_neg hi]; exact pencil_prod_ops_getElem?_right L R (Nat.le_of_not_lt hi)

#print axioms action_prod
#print axioms pencil_prod_ops
#print axioms pencil_prod_ops_getElem?_left
#print axioms pencil_prod_ops_getElem?_right
#print axioms pencil_prod_ops_getElem?
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
