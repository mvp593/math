/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialRows

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Interchange
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control PrepareOrder35 RankLinkSlim37
noncomputable section
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime
variable (o : RectOrder)

theorem alignedPerm (u : BankJob) : (o.aligned u).Perm Finset.univ.toList := by
  have hl := LabelOrderEqSlim39.labelOrder_perm_univ u.prime u.exponent
  exact perm_sumBank_univ hl (perm_prodBank_univ (queries_perm _)
    (EndpointOrder.endpointList_perm_univ hl (o.perm u)))

theorem alignedDom : Dom R (fun v => (o.aligned v).length) := by
  refine (labelsDom.add (arityDom.mul destDom)).mono fun v => ?_
  refine (o.alignedPerm v).length_eq.le.trans ?_
  rw [Finset.length_toList,Finset.card_univ]
  unfold Aligned Dest
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

#print axioms alignedPerm
#print axioms alignedDom
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
