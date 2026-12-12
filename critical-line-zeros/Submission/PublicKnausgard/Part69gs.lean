/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69a
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram-Schmidt: `E24 = Tᵀ diag(1/g) T` over ℚ. -/
theorem gs24 : ∀ i < 24, ∀ l < 24,
    ((E24num.getD i []).getD l 0 : ℚ) / DE24 =
      (Finset.range 24).sum (fun j => (((rnumTab24.getD j []).getD i 0 : ℚ) / ((rdenTab24.getD j []).getD i 0 : ℚ)) *
        (((rnumTab24.getD j []).getD l 0 : ℚ) / ((rdenTab24.getD j []).getD l 0 : ℚ)) *
        (((gdenTab24.getD j 0 : ℚ)) / ((gnumTab24.getD j 0 : ℚ)))) := by decide +kernel

/-- Gram-Schmidt 6×6: `DN/QD = T₆ᵀ diag(1/g) T₆` over ℚ. -/
theorem gs6 : ∀ i < 6, ∀ l < 6,
    ((D.cert.DN.getD i []).getD l 0 : ℚ) / D.cert.QD =
      (Finset.range 6).sum (fun j => (((rnumTab24.getD j []).getD i 0 : ℚ) / ((rdenTab24.getD j []).getD i 0 : ℚ)) *
        (((rnumTab24.getD j []).getD l 0 : ℚ) / ((rdenTab24.getD j []).getD l 0 : ℚ)) *
        (((gdenTab24.getD j 0 : ℚ)) / ((gnumTab24.getD j 0 : ℚ)))) := by decide +kernel

/-- `LN24` restricts to `LN` on the first six rows, after clearing denominators. -/
theorem lnscale : ∀ i < 6, ∀ a < 249,
    ((LN24tab.getD i []).getD a 0) * (D.cert.QL : ℤ) =
      ((D.cert.LN.getD i []).getD a 0) * (QL24 : ℤ) := by decide +kernel

theorem gs_row_scale : ∀ jj < 18, ∀ i < 24,
    ((rnumTab24.getD (6 + jj) []).getD i 0 : ℤ) * (MjTab24.getD jj 0 : ℤ) =
      ((ccoef24.getD jj []).getD i 0) * ((rdenTab24.getD (6 + jj) []).getD i 0) := by decide +kernel

theorem invg_int : ∀ jj < 18,
    ((gdenTab24.getD (6 + jj) 0 : ℤ)) = (NjTab24.getD jj 0 : ℤ) * (gnumTab24.getD (6 + jj) 0 : ℤ) := by decide +kernel

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
