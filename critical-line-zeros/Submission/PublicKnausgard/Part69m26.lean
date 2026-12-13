/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n26
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM32 row 26 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE26 : List (ℤ × ℕ) := (NUM32r26).map fun n => (n, 0)
theorem chkL26 : MT.allL QL32 DL32 MT.cvD [LN32tab.getD 26 []] [numRowE26] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL26` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow32_26 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE26)) * (QL32 : ℤ) =
      ((LN32tab.getD 26 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL32 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL32 DL32 MT.cvD [LN32tab.getD 26 []] [numRowE26] chkL26 0 (by simp)
  have h := MT.lrowOK_sound QL32 DL32 (numRowE26) (LN32tab.getD 26 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
