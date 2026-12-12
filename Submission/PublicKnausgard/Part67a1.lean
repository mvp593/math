/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part66
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTCheck
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MT
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
theorem chk_lens : oLow.length = 259 ∧ oTab.length = 259 ∧ rawW.length = 259 ∧ cvD.length = 249 ∧
    rD.length = 249 ∧ lTab.length = 6 ∧ D.LN.length = 6 ∧ nTab.length = nTab.length ∧
    (∀ v ∈ cvD, v.1.length = 259) ∧ (∀ r ∈ lTab, r.length = 259) ∧ (∀ r ∈ rD, r.length = 259) := by
  decide +kernel
theorem chk_pos : 0 < D.QO ∧ 0 < oDen ∧ 0 < D.QL ∧ 0 < lDen ∧ 0 < nDen ∧
    (∀ nm ∈ D.norms, 0 < nm.qn) ∧ 0 < D.sigD.1 ∧ D.sigD.2 ≤ GQ ∧
    (∀ x ∈ D.coords.zip D.cqD, x.2.2 + EF * (fsOf x.1.code).length ≤ GQ) := by
  decide +kernel
theorem chk_nodup : nodupW rawW = true := by decide +kernel
end Distinct67.WPF.MT
end Src_Distinct67_WPF_MomTCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
