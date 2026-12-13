/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch
open NativeCycle

variable {p P m n S N : ℕ} [Fact p.Prime]

/-- A column with scalar `0` is the zero vector. -/
private theorem column_zero {P b S N : ℕ} (hn : P * b * S = N) (u : Fin P) (i : Fin b)
    (v : Fin S) : column hn u i v (0 : ZMod p) = 0 := by
  simp [column]

/-- Left embedding of a vector supported on the fixed right digit `j`:
the embed sum over `Fin (m * n)`, reindexed by `finProdFinEquiv`, collapses
to the sum over the left digit `i` at right digit `j`. -/
theorem embed_left_supported {P m n S N : ℕ} (hn : P * (m * n) * S = N)
    (u : Fin P) (v : Fin S) (y : NativeCycle.Vec p (m * n)) (j : Fin n) (Y : Fin m → ZMod p)
    (hy : ∀ i k, y (finProdFinEquiv (i, k)) = if k = j then Y i else 0) :
    embed hn u v y =
      ∑ i, column hn u (finProdFinEquiv (i, j)) v (Y i) := by
  have hswap :
      (∑ ik : Fin m × Fin n, column hn u (finProdFinEquiv ik) v
          (y (finProdFinEquiv ik))) =
        ∑ t : Fin (m * n), column hn u t v (y t) :=
    Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  unfold embed
  rw [← hswap, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · rw [hy i j]
    simp
  · intro k _ hk
    rw [hy i k]
    simp [hk, column_zero hn u (finProdFinEquiv (i, k)) v]
  · simp

#print axioms column_zero
#print axioms embed_left_supported

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
