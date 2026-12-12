/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n15
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM24 row 15 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE15 : List (ℤ × ℕ) := (NUM24r15).map fun n => (n, 0)
theorem chkL15 : MT.allL QL24 DL24 MT.cvD [LN24tab.getD 15 []] [numRowE15] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL15` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow24_15 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE15)) * (QL24 : ℤ) =
      ((LN24tab.getD 15 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL24 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL24 DL24 MT.cvD [LN24tab.getD 15 []] [numRowE15] chkL15 0 (by simp)
  have h := MT.lrowOK_sound QL24 DL24 (numRowE15) (LN24tab.getD 15 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
