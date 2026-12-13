/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch
open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal

variable {p : ℕ} [Fact p.Prime]

/-- Right embedding on a fixed left digit: if `y` is supported on the
left digit `i` (with right-digit values `Y j`), then embedding `y`
is the sum of the columns indexed by `finProdFinEquiv (i, j)`. -/
theorem embed_right_supported {P m n S N : ℕ} (hn : P * (m * n) * S = N)
    (u : Fin P) (v : Fin S) (i : Fin m) (Y : Fin n → ZMod p)
    (y : Vec p (m * n))
    (hy : ∀ (k : Fin m) (j : Fin n),
      y (finProdFinEquiv (k, j)) = if k = i then Y j else 0) :
    embed hn u v y =
      ∑ j, column hn u (finProdFinEquiv (i, j)) v (Y j) := by
  unfold embed
  have step1 :
      (∑ t : Fin (m * n), column hn u t v (y t)) =
        ∑ x : Fin m × Fin n,
          column hn u (finProdFinEquiv x) v (y (finProdFinEquiv x)) := by
    exact
      (Fintype.sum_equiv finProdFinEquiv
        (fun x : Fin m × Fin n =>
          column hn u (finProdFinEquiv x) v (y (finProdFinEquiv x)))
        (fun t : Fin (m * n) => column hn u t v (y t))
        (fun _ => rfl)).symm
  rw [step1, Fintype.sum_prod_type]
  simp_rw [hy]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro j _
    simp [column, hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

#print axioms embed_right_supported

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
