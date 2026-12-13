/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScatterDest
import AdaptiveNativeStrokeTermWidth

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control StrokeMinor.LinearRows
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 560000
set_option cleanup.letToHave false
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev Spread := ScatterDest u.prime u.exponent (m u.j)

def spreadRows : List (Spread u) := scatterRows (m u.j) (o.keys u)

theorem spreadPerm : (o.spreadRows u).Perm Finset.univ.toList := scatterPerm (o.perm u)

theorem spreadDom : Dom R (fun v => (o.spreadRows v).length) := by
  refine ((labelsDom.add (arityDom.mul labelsDom)).add (arityDom.mul keyDom)).mono fun v => ?_
  rw [(o.spreadPerm v).length_eq,Finset.length_toList,Finset.card_univ]
  unfold Spread ScatterDest Scattered
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact le_rfl

#print axioms spreadPerm
#print axioms spreadDom
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
