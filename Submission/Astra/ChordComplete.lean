/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordPoint
import Submission.Astra.ColChecks
import Submission.Astra.ColEq

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Astra.Column

theorem verified : Evidence := ⟨move0_eq,move1_eq,pass0,pass385,checked_all⟩

#print axioms verified
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
