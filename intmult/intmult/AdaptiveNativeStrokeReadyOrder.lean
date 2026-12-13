/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialRows
import AdaptiveNativeStrokeFirstRows

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
noncomputable section

/-- Use exactly the rectangle sequence manufactured by the preparation pass. -/
def readyOrder : RectOrder where
  keys := keyOrder
  perm u := (Classical.choose_spec u.ranked).1
  code u := (Classical.choose_spec u.ranked).2.1

#print axioms readyOrder
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
