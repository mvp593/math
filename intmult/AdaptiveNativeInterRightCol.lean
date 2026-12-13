/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal

variable {p : ℕ} [Fact p.Prime] {P m n S N : ℕ}

/-- Right regrouping of columns: `P*(m*n)*S = (P*m)*n*S` at the flat ordinal. -/
theorem column_inter_right {hn : P * (m * n) * S = N} {hr : (P * m) * n * S = N}
    (u : Fin P) (i : Fin m) (j : Fin n) (v : Fin S) (z : ZMod p) :
    column hn u (finProdFinEquiv (i, j)) v z =
      column hr (finProdFinEquiv (u, i)) j v z := by
  have hidx : Fin.cast hn (idx u (finProdFinEquiv (i, j)) v) =
      Fin.cast hr (idx (finProdFinEquiv (u, i)) j v) := by
    apply Fin.ext
    simp only [Fin.val_cast, idx_val, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  simp [column, hidx]

/-- Summing the right-regrouping column identity over `j` gives the right embedding. -/
theorem sum_column_inter_right {hn : P * (m * n) * S = N} {hr : (P * m) * n * S = N}
    (u : Fin P) (i : Fin m) (v : Fin S) (Y : Vec p n) :
    (∑ j, column hn u (finProdFinEquiv (i, j)) v (Y j)) =
      embed hr (finProdFinEquiv (u, i)) v Y := by
  unfold embed
  apply Finset.sum_congr rfl
  intro j _
  exact column_inter_right u i j v (Y j)

#print axioms column_inter_right
#print axioms sum_column_inter_right

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
