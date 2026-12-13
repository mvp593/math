/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchLeaf
import AdaptiveNativeMatchProd
import AdaptiveNativeMatchRead

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge NativeFieldZmod
noncomputable section
variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- Each compiled stage intertwines with the corresponding private pencil
on every pair of fixed spectator indices. The query bound is global. -/
def Matches (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (f : Formula) (hf : f.valid) {P S : ℕ}
    (hn : P * largeRadixProd (phaseRadixAt p) f * S = l.n) : Prop :=
  ∀ s, s < f.stageLen → ∀ (u : Fin P) (v : Fin S) y,
    action a w m x f s (embed hn u v y) =
      embed hn u v (((realize x f hf).ops[s]?.getD 1) y)

theorem matches_leaf (a : Compiler l) (w m : ℕ) (x : ℕ → ZMod p)
    (cs : List (ℕ × ℤ)) (hcs : ∀ q ∈ queryIndices (.leaf cs), q ≤ m)
    (hcoeff : ∀ q z, wordValZ p (a.coeff q z) = (z : ZMod p))
    {P S : ℕ} (hn : P * 1 * S = l.n) :
    Matches a w m x (.leaf cs) trivial (P := P) (S := S) hn := by
  intro s hs u v y
  have hzero : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
  subst s
  rw [action_leaf_apply a w m x cs _ (fun t ht => hcs _ (List.mem_map_of_mem ht)) hcoeff]
  let z := Formula.eval x (.leaf cs)
  change Vec p 1 at y
  change z • embed hn u v y = embed hn u v (z • y)
  unfold embed
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j
  simp only [column,Pi.smul_apply,Pi.single_apply]
  split <;> simp

#print axioms matches_leaf
end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
