/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63c3c2
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
theorem chkJ4 : ∀ i < 259, 45 ≤ i → detWFast kq (rawW.getD i []) 5 = lQ 4 i := by decide +kernel
theorem chkJ5 : ∀ i < 259, 45 ≤ i → detWFast kq (rawW.getD i []) 6 = lQ 5 i := by decide +kernel
end FastJ
theorem checkJ0 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 1 = lQ 0 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ0 i hi h45
theorem checkJ1 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 2 = lQ 1 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ1 i hi h45
theorem checkJ2 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 3 = lQ 2 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ2 i hi h45
theorem checkJ3 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 4 = lQ 3 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ3 i hi h45
theorem checkJ4 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 5 = lQ 4 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ4 i hi h45
theorem checkJ5 : ∀ i < 259, 45 ≤ i → detW kq (rawW.getD i []) 6 = lQ 5 i := fun i hi h45 => by
  rw [FastJ.detW_eq_detWFast]; exact FastJ.chkJ5 i hi h45
theorem det_check {t : ℕ} (ht : t < 6) {i : ℕ} (hi : i < 259) : detW kq (rawW.getD i []) (t + 1) = lQ t i := by
  by_cases h45 : i < 45
  · exact detA_check ht h45
  · have h45' : 45 ≤ i := by omega
    match t, ht with
    | 0, _ => exact checkJ0 i hi h45'
    | 1, _ => exact checkJ1 i hi h45'
    | 2, _ => exact checkJ2 i hi h45'
    | 3, _ => exact checkJ3 i hi h45'
    | 4, _ => exact checkJ4 i hi h45'
    | 5, _ => exact checkJ5 i hi h45'
    | n + 6, h => exact absurd h (by omega)
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDSCheckJ
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
