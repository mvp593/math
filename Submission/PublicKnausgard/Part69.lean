/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69gain
import Submission.PublicKnausgard.Part67f
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Distinct67
open Distinct67.WPF

/-- The extended (24-monomial) programme. -/
noncomputable def prog24 : Programme := toProgramme24 B16.base16 D.cert

theorem prog24_wellFormed : prog24.WellFormed := base24_wellFormed24

theorem prog24_verified : prog24.Verified ((857507305230272 : ℝ) / 1000000000000000) :=
  verified24_of_check B16.base16 D.cert cert_check structOK16 moment16 cert_finalOK
    (hgain_thm cert_check structOK16 moment16)

theorem bound24 (hRH : RiemannHypothesis) :
    DistinctBound ((857507305230272 : ℝ) / 1000000000000000) :=
  verification_lemma (inputs_of_RH hRH) prog24 prog24_wellFormed prog24_verified

theorem record24 (hRH : RiemannHypothesis) :
    ShortProbe.Dyadic ((857507305230272 : ℝ) / 1000000000000000) ∧
    ShortProbe.Cumulative ((857507305230272 : ℝ) / 1000000000000000) :=
  record_of_bound hRH (bound24 hRH)

end Distinct67

#print axioms Distinct67.bound24
#print axioms Distinct67.record24
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
