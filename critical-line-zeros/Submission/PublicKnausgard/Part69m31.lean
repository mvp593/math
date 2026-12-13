/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n31
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM32 row 31 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE31 : List (ℤ × ℕ) := (NUM32r31).map fun n => (n, 0)
theorem chkL31 : MT.allL QL32 DL32 MT.cvD [LN32tab.getD 31 []] [numRowE31] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL31` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow32_31 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE31)) * (QL32 : ℤ) =
      ((LN32tab.getD 31 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL32 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL32 DL32 MT.cvD [LN32tab.getD 31 []] [numRowE31] chkL31 0 (by simp)
  have h := MT.lrowOK_sound QL32 DL32 (numRowE31) (LN32tab.getD 31 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
