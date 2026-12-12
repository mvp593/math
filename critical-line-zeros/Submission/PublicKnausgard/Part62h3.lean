/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62h2
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDetACheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
theorem check2 : ∀ i < 45, detW kq (rawW.getD i []) 3 = lQ 2 i := by decide +kernel
theorem check3 : ∀ i < 45, detW kq (rawW.getD i []) 4 = lQ 3 i := by decide +kernel
theorem check4 : ∀ i < 45, detW kq (rawW.getD i []) 5 = lQ 4 i := by decide +kernel
theorem check5 : ∀ i < 45, detW kq (rawW.getD i []) 6 = lQ 5 i := by decide +kernel
theorem detA_check {t : ℕ} (ht : t < 6) {i : ℕ} (hi : i < 45) : detW kq (rawW.getD i []) (t + 1) = lQ t i := by
  match t, ht with
  | 0, _ => exact check0 i hi
  | 1, _ => exact check1 i hi
  | 2, _ => exact check2 i hi
  | 3, _ => exact check3 i hi
  | 4, _ => exact check4 i hi
  | 5, _ => exact check5 i hi
  | n + 6, h => exact absurd h (by omega)
end Distinct67.WPF.MD
end Src_Distinct67_WPF_MomDetACheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
