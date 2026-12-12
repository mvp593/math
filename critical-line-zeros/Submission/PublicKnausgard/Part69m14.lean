/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n14
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM24 row 14 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE14 : List (ℤ × ℕ) := (NUM24r14).map fun n => (n, 0)
theorem chkL14 : MT.allL QL24 DL24 MT.cvD [LN24tab.getD 14 []] [numRowE14] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL14` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow24_14 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE14)) * (QL24 : ℤ) =
      ((LN24tab.getD 14 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL24 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL24 DL24 MT.cvD [LN24tab.getD 14 []] [numRowE14] chkL14 0 (by simp)
  have h := MT.lrowOK_sound QL24 DL24 (numRowE14) (LN24tab.getD 14 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
