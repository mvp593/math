/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n11
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM24 row 11 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE11 : List (ℤ × ℕ) := (NUM24r11).map fun n => (n, 0)
theorem chkL11 : MT.allL QL24 DL24 MT.cvD [LN24tab.getD 11 []] [numRowE11] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL11` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow24_11 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE11)) * (QL24 : ℤ) =
      ((LN24tab.getD 11 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL24 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL24 DL24 MT.cvD [LN24tab.getD 11 []] [numRowE11] chkL11 0 (by simp)
  have h := MT.lrowOK_sound QL24 DL24 (numRowE11) (LN24tab.getD 11 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
