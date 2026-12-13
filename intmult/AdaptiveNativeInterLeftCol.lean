/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch

open AdaptiveTape.NativeCycle
open AdaptiveNativeDigitOrdinal

variable {p : ℕ} [Fact p.Prime] {P m n S N : ℕ}

/-- Left regrouping of columns: `P*(m*n)*S = P*m*(n*S)` at the flat ordinal. -/
theorem column_inter_left {hn : P * (m * n) * S = N} {hl : P * m * (n * S) = N}
    (u : Fin P) (i : Fin m) (j : Fin n) (v : Fin S) (z : ZMod p) :
    column hn u (finProdFinEquiv (i, j)) v z =
      column hl u i (finProdFinEquiv (j, v)) z := by
  have hidx : Fin.cast hn (idx u (finProdFinEquiv (i, j)) v) =
      Fin.cast hl (idx u i (finProdFinEquiv (j, v))) := by
    apply Fin.ext
    simp only [Fin.val_cast, idx_val, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  simp [column, hidx]

/-- Summing the left-regrouping column identity over `i` gives the left embedding. -/
theorem sum_column_inter_left {hn : P * (m * n) * S = N} {hl : P * m * (n * S) = N}
    (u : Fin P) (j : Fin n) (v : Fin S) (Y : Vec p m) :
    (∑ i, column hn u (finProdFinEquiv (i, j)) v (Y i)) =
      embed hl u (finProdFinEquiv (j, v)) Y := by
  unfold embed
  apply Finset.sum_congr rfl
  intro i _
  exact column_inter_left u i j v (Y i)

#print axioms column_inter_left
#print axioms sum_column_inter_left

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
