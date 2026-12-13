/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69a
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram-Schmidt: `E32 = Tᵀ diag(1/g) T` over ℚ. -/
theorem gs32 : ∀ i < 32, ∀ l < 32,
    ((E32num.getD i []).getD l 0 : ℚ) / DE32 =
      (Finset.range 32).sum (fun j => (((rnumTab32.getD j []).getD i 0 : ℚ) / ((rdenTab32.getD j []).getD i 0 : ℚ)) *
        (((rnumTab32.getD j []).getD l 0 : ℚ) / ((rdenTab32.getD j []).getD l 0 : ℚ)) *
        (((gdenTab32.getD j 0 : ℚ)) / ((gnumTab32.getD j 0 : ℚ)))) := by decide +kernel

/-- Gram-Schmidt 6×6: `DN/QD = T₆ᵀ diag(1/g) T₆` over ℚ. -/
theorem gs6 : ∀ i < 6, ∀ l < 6,
    ((D.cert.DN.getD i []).getD l 0 : ℚ) / D.cert.QD =
      (Finset.range 6).sum (fun j => (((rnumTab32.getD j []).getD i 0 : ℚ) / ((rdenTab32.getD j []).getD i 0 : ℚ)) *
        (((rnumTab32.getD j []).getD l 0 : ℚ) / ((rdenTab32.getD j []).getD l 0 : ℚ)) *
        (((gdenTab32.getD j 0 : ℚ)) / ((gnumTab32.getD j 0 : ℚ)))) := by decide +kernel

/-- `LN32` restricts to `LN` on the first six rows, after clearing denominators. -/
theorem lnscale : ∀ i < 6, ∀ a < 249,
    ((LN32tab.getD i []).getD a 0) * (D.cert.QL : ℤ) =
      ((D.cert.LN.getD i []).getD a 0) * (QL32 : ℤ) := by decide +kernel

theorem gs_row_scale : ∀ jj < 26, ∀ i < 32,
    ((rnumTab32.getD (6 + jj) []).getD i 0 : ℤ) * (MjTab32.getD jj 0 : ℤ) =
      ((ccoef32.getD jj []).getD i 0) * ((rdenTab32.getD (6 + jj) []).getD i 0) := by decide +kernel

theorem invg_int : ∀ jj < 26,
    ((gdenTab32.getD (6 + jj) 0 : ℤ)) = (NjTab32.getD jj 0 : ℤ) * (gnumTab32.getD (6 + jj) 0 : ℤ) := by decide +kernel

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
