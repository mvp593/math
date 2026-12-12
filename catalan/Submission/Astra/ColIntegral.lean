/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColRef0
import Submission.Astra.ColRef1
import Submission.Astra.ColRef2
import Submission.CatalanMeasure.GenD.Signed.RouteI.AnchorE2Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 2200000
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI AnchorE2 AnchorE2Core AnchorE2Data
noncomputable section

theorem integral : colSum colZ Lc (CapSourceData.sumP CapSourceData.col0) CapSourceData.col0 =
    (-12285944439583934140156631605501439004357894411052917452434942339842839287359817573196183513542530945908079458862463408880996791535876030421251002635532512854363 : ℚ) / 2^200 := by
  have h := colSum_flat colZ Lc (CapSourceData.sumP CapSourceData.col0) Lcol0
  rw [Lcol0_flat] at h
  rw [h,Lcol0,colSumL_app,ref0,colSumL_app,ref1,colSumL_app,ref2,colSumL_app,ref3,colSumL_app,ref4,colSumL_app,ref5,colSumL_app,ref6,colSumL_app,ref7,colSumL_app,ref8,colSumL_app,ref9,colSumL_app,ref10,colSumL_app,ref11,colSumL_app,ref12,ref13]
  decide +kernel

theorem cost : ((intercept : ℚ) - 2 * ((-12285944439583934140156631605501439004357894411052917452434942339842839287359817573196183513542530945908079458862463408880996791535876030421251002635532512854363 : ℚ) / 2^200)) / (2^120 * (Lc:ℚ)) ≤ 821/10000000 := by decide +kernel
#print axioms integral

end
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
