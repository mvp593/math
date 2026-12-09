/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.LinearMiddleOptimalEnvelope

set_option autoImplicit false

/-! # Closing the ledger with an arbitrary setup coefficient

`AdaptiveRootFreeDriver.normalized_bound_for` fixes the ordinary (setup)
coefficient at `5/8`. The multiscale ledger needs a larger one, so this is the
same closure through `AdaptiveWalshRecurrence.closeRepairFree`, with the
setup coefficient as a parameter. -/

namespace Multiscale.Closure
open AdaptiveDFT AdaptiveDFT.AdaptiveRootFreeDriver
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope closeRepairFree)
open Finset Filter
noncomputable section

private theorem normalized_eq' (L : Ledger) (k : ℕ) :
    normalized L k = ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k +
      ∑ i ∈ range (L.count k), L.weight k i * normalized L (L.width k i) := by
  have hx (i : ℕ) : (fullWork L (L.width k i) : ℝ) / scale k =
      L.weight k i * normalized L (L.width k i) := by
    unfold Ledger.weight normalized
    field_simp [ne_of_gt (scale_pos _)]
  unfold normalized at ⊢
  rw [fullWork_eq, Ledger.charge]
  push_cast
  rw [add_right_comm, add_div, Finset.sum_div]
  apply congrArg (fun y => (((L.ordinary k : ℝ) + (entryToll k : ℝ)) / scale k) + y)
  apply sum_congr rfl
  intro i _
  change _ = L.weight k i * normalized L (L.width k i)
  exact hx i

theorem normalized_bound_gen (L : Ledger) {rho a s C : ℝ}
    (hrho : 0 ≤ rho) (hC : 0 ≤ C) (hSetup : s < C)
    (hMargin : a + C * Real.sqrt rho < C)
    (h : ∀ᶠ k : ℕ in atTop,
      ((L.ordinary k+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope s k ∧
      (∀ i < L.count k, logWidth (L.width k i) ≤ rho * logWidth k) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope a k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized L k ≤ M * squareRootEnvelope C k := by
  apply closeRepairFree (normalized L) L.count L.width L.weight rho s a C
    hrho hC hSetup hMargin
  filter_upwards [h] with k hk
  rcases hk with ⟨hOrd,hWidth,hSum⟩
  refine ⟨?_, ?_, hSum⟩
  · rw [normalized_eq']
    have hx : ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k ≤ squareRootEnvelope s k :=
      (div_le_iff₀ (scale_pos k)).mpr (by rw [mul_comm]; exact hOrd)
    exact add_le_add_left hx _
  · intro i hi
    have hin := mem_range.mp hi
    exact ⟨div_nonneg (scale_pos _).le (scale_pos _).le, L.descends k i hin, hWidth i hin⟩

end
end Multiscale.Closure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
