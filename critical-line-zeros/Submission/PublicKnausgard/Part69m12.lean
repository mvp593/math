/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69n12
import Submission.PublicKnausgard.Part69L
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF
/-- NUM16 row 12 wrapped as `(n, 0)` pairs for use with `MT.allL`/`MT.dotPN`. -/
def numRowE12 : List (ℤ × ℕ) := (NUM16r12).map fun n => (n, 0)
theorem chkL12 : MT.allL QL16 DL16 MT.cvD [LN16tab.getD 12 []] [numRowE12] = true := by decide +kernel
/-- Per-entry identity extracted from `chkL12` via `MT.allL_sound`/`MT.lrowOK_sound`. -/
theorem lrow16_12 (a : ℕ) (ha : a < 249) :
    MT.pnv (MT.dotPN (MT.cvD.getD a MT.cv0).1 (numRowE12)) * (QL16 : ℤ) =
      ((LN16tab.getD 12 []).getD a 0) * ((MT.ddN (MT.cvD.getD a MT.cv0).2 * DL16 : ℕ) : ℤ) := by
  have hrow := MT.allL_sound QL16 DL16 MT.cvD [LN16tab.getD 12 []] [numRowE12] chkL12 0 (by simp)
  have h := MT.lrowOK_sound QL16 DL16 (numRowE12) (LN16tab.getD 12 []) MT.cvD
    (by simpa using hrow) a (by rw [show MT.cvD.length = 249 from by decide +kernel]; exact ha)
  exact_mod_cast h
end Distinct67.WPF
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
