/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialPrice

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange StageRoute
open NativeFourier NativeAstraChart.Layout NativeAstraChart.Slab.Wing
open StrokeMinor StrokeMinor.Control StrokeMinor.LinearRows PrepareOrder35 AstraPivot RankLinkSlim37
noncomputable section
open scoped Classical
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime

/-- Parametric in the proof selecting the order, not in any extra tape field.
The compact key stream forces the order and coefficients. -/
structure RectOrder where
  keys : ∀ u : BankJob, List u.Rects
  perm : ∀ u, (keys u).Perm Finset.univ.toList
  code : ∀ u, packetKeys u.coreOf = (keys u).map Incidence.key

namespace RectOrder
variable (o : RectOrder) (u : BankJob)

abbrev Aligned (v : BankJob) := Lbl v.prime v.exponent ⊕ (Fin (m v.j) × StageLedger.Endpoint
  (hammingRectangle (k := v.exponent) (hp := (Fact.out : v.prime.Prime).pos)) false)

def aligned : List (Aligned u) :=
  sumBank (LabelOrder.labelOrder u.prime u.exponent) (prodBank (queries (m u.j)) (leftEnds (o.keys u)))
def partialRows : List u.PartialDest := afterPartial (m u.j) (o.keys u)

theorem partialPerm : (o.partialRows u).Perm Finset.univ.toList :=
  perm_sumBank_univ (LabelOrderEqSlim39.labelOrder_perm_univ u.prime u.exponent)
    (perm_prodBank_univ (queries_perm _) (o.perm u))

theorem partialDom : Dom R (fun v => (o.partialRows v).length) := by
  refine partialCard.mono fun v => ?_
  rw [(o.partialPerm v).length_eq,Finset.length_toList,Finset.card_univ]

#print axioms partialPerm
#print axioms partialDom
end RectOrder
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
