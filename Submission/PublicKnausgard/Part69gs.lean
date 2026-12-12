/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69a
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
open Finset

/-- Gram-Schmidt: `E16 = Tᵀ diag(1/g) T` over ℚ. -/
theorem gs16 : ∀ i < 16, ∀ l < 16,
    ((E16num.getD i []).getD l 0 : ℚ) / DE16 =
      (Finset.range 16).sum (fun j => (((rnumTab.getD j []).getD i 0 : ℚ) / ((rdenTab.getD j []).getD i 0 : ℚ)) *
        (((rnumTab.getD j []).getD l 0 : ℚ) / ((rdenTab.getD j []).getD l 0 : ℚ)) *
        (((gdenTab.getD j 0 : ℚ)) / ((gnumTab.getD j 0 : ℚ)))) := by decide +kernel

/-- Gram-Schmidt 6×6: `DN/QD = T₆ᵀ diag(1/g) T₆` over ℚ. -/
theorem gs6 : ∀ i < 6, ∀ l < 6,
    ((D.cert.DN.getD i []).getD l 0 : ℚ) / D.cert.QD =
      (Finset.range 6).sum (fun j => (((rnumTab.getD j []).getD i 0 : ℚ) / ((rdenTab.getD j []).getD i 0 : ℚ)) *
        (((rnumTab.getD j []).getD l 0 : ℚ) / ((rdenTab.getD j []).getD l 0 : ℚ)) *
        (((gdenTab.getD j 0 : ℚ)) / ((gnumTab.getD j 0 : ℚ)))) := by decide +kernel

/-- `LN16` restricts to `LN` on the first six rows, after clearing denominators. -/
theorem lnscale : ∀ i < 6, ∀ a < 249,
    ((LN16tab.getD i []).getD a 0) * (D.cert.QL : ℤ) =
      ((D.cert.LN.getD i []).getD a 0) * (QL16 : ℤ) := by decide +kernel

/-- For `j ≥ 7`, row `j` of `T` over ℚ is `ccoeff[j-7] / MjTab[j-7]`: the
numerators `rnumTab[j]` are `ccoeff[j-7]` and denominators `rdenTab[j]` are all `MjTab[j-7]/gcd`…
precisely: `rnumTab[j][i] * MjTab[j-7] = ccoef[j-7][i] * rdenTab[j][i]` (checked in Python data). -/
theorem gs_row_scale : ∀ jj < 10, ∀ i < 16,
    ((rnumTab.getD (6 + jj) []).getD i 0 : ℤ) * (MjTab.getD jj 0 : ℤ) =
      ((ccoef.getD jj []).getD i 0) * ((rdenTab.getD (6 + jj) []).getD i 0) := by decide +kernel

/-- `1/g_j = NjTab[j-6]` for `j ≥ 7` (integer), i.e. `gdenTab[j]/gnumTab[j] = Nj`. -/
theorem invg_int : ∀ jj < 10,
    ((gdenTab.getD (6 + jj) 0 : ℤ)) = (NjTab.getD jj 0 : ℤ) * (gnumTab.getD (6 + jj) 0 : ℤ) := by decide +kernel

end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
