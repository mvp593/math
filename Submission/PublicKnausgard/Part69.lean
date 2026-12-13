/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part69gain
import Submission.PublicKnausgard.Part67f
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Distinct67
open Distinct67.WPF

/-- The extended (32-monomial) programme. -/
noncomputable def prog32 : Programme := toProgramme32 B16.base16 D.cert

theorem prog32_wellFormed : prog32.WellFormed := base32_wellFormed32

theorem prog32_verified : prog32.Verified ((857507306445001 : ℝ) / 1000000000000000) :=
  verified32_of_check B16.base16 D.cert cert_check structOK16 moment16 cert_finalOK
    (hgain_thm cert_check structOK16 moment16)

theorem bound32 (hRH : RiemannHypothesis) :
    DistinctBound ((857507306445001 : ℝ) / 1000000000000000) :=
  verification_lemma (inputs_of_RH hRH) prog32 prog32_wellFormed prog32_verified

theorem record32 (hRH : RiemannHypothesis) :
    ShortProbe.Dyadic ((857507306445001 : ℝ) / 1000000000000000) ∧
    ShortProbe.Cumulative ((857507306445001 : ℝ) / 1000000000000000) :=
  record_of_bound hRH (bound32 hRH)

end Distinct67

#print axioms Distinct67.bound32
#print axioms Distinct67.record32
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
