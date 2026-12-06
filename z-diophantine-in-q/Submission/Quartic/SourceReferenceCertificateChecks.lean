/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceCertificateData

/-! Kept separate from the chart semantics so edits to those proofs do not
repeat the finite coefficient checks. -/
namespace Quartic.SourceReferenceReflection

set_option maxHeartbeats 0 in
theorem check_curve : checkIdeal refCertCurveTarget refCertQ1 refCertQ3
    refCertCurveU refCertCurveV = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check_first : checkIdeal refCertFirstTarget refCertQ1 refCertQ3
    refCertFirstU refCertFirstV = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check_second : checkIdeal refCertSecondTarget refCertQ1 refCertQ3
    refCertSecondU refCertSecondV = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check_third : checkIdeal refCertThirdTarget refCertQ1 refCertQ3
    refCertThirdU refCertThirdV = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check_weight : checkIdeal refCertWeightTarget refCertQ1 refCertQ3
    refCertWeightU refCertWeightV = true := by decide +kernel

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
