/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib

namespace Quartic

/-- At `N=9682`, the forced scalar exponent is `45988`. -/
theorem sourceScalarExponent_9682 : (19 * (2 * 9682 - 1) / 8 + 1 : ℕ) = 45988 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Exact finite comparisons for §Soundness of the explicit source. These
    are checked by kernel reflection, not floating-point approximations. -/
theorem sourceSoundnessThresholds_9682 :
    (2 : ℕ)^331969 + 1 ≤ 149^45988 ∧
    40 * (2 : ℕ)^221234 < 149^45988 ∧
    4640000 < (149 : ℕ)^45988 ∧
    (13 : ℕ)^3 * (345+7*331969)^6 < 2^(2*331969-663822)*15^6 := by
  decide +kernel

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
