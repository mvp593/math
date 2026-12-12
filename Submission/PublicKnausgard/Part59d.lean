/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59c
section Src_Distinct67_WPF_MomJSTbl
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MJ
set_option maxRecDepth 100000
theorem wts_len : Mom.wts.length = 51 := by rfl
theorem wts_ok : ∀ n, n < 51 → Mom.wts.getD n 0 * (n + 2) = 3099044504245996706400 := by decide +kernel
theorem pfs_len : Mom.pfs.length = 24 := by rfl
theorem pfs_deg : ∀ a, a < 24 → ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := by decide +kernel
theorem tblJ_ok : ∀ a, a < 24 → Mom.tblJ.getD a 0 = Mom.meanP Mom.wts (Mom.pfs.getD a []) := by decide +kernel
theorem tblI_ok : ∀ a, a < 24 → ∀ b, b < 24 →
    (Mom.tblI.getD a []).getD b 0 = Mom.oneP Mom.wts (Mom.pfs.getD a []) (Mom.pfs.getD b []) := by
  decide +kernel
end Distinct67.WPF.MJ
end Src_Distinct67_WPF_MomJSTbl
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
