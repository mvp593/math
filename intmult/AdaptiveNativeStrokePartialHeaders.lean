/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialRows

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StrokeMinor StrokeMinor.Control StrokeMinor.LinearRows NativeAstraChart.Layout
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

def partialCoeff (d : u.PartialDest) (a : Aligned u) :=
  LinearRows.indicator u.prime d (partialTag hammingRectangle a)

theorem partialHeaders : partialFeed (planHeader u.params) = (o.partialRows u).map fun d =>
    (o.aligned u).map fun a => (tally u.prime,tally (partialCoeff u d a).val) :=
  (congrArg partialFeed u.planEq).trans
    (partialFeed_eq (rs := o.keys u) (m := m u.j) u.exp_pos _ (o.code u))

#print axioms partialHeaders
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
