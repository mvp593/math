/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69gain
import Submission.PublicKnausgard.Part67f
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Distinct67
open Distinct67.WPF

/-- The extended (16-monomial) programme. -/
noncomputable def prog16 : Programme := toProgramme16 B16.base16 D.cert

theorem prog16_wellFormed : prog16.WellFormed := base16_wellFormed16

theorem prog16_verified : prog16.Verified ((857507304417251 : ℝ) / 1000000000000000) :=
  verified16_of_check B16.base16 D.cert cert_check structOK16 moment16 cert_finalOK
    (hgain_thm cert_check structOK16 moment16)

theorem bound16 (hRH : RiemannHypothesis) :
    DistinctBound ((857507304417251 : ℝ) / 1000000000000000) :=
  verification_lemma (inputs_of_RH hRH) prog16 prog16_wellFormed prog16_verified

theorem record16 (hRH : RiemannHypothesis) :
    ShortProbe.Dyadic ((857507304417251 : ℝ) / 1000000000000000) ∧
    ShortProbe.Cumulative ((857507304417251 : ℝ) / 1000000000000000) :=
  record_of_bound hRH (bound16 hRH)

end Distinct67

#print axioms Distinct67.bound16
#print axioms Distinct67.record16
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
