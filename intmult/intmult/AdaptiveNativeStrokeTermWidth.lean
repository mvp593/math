/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePartialRows
import AdaptiveNativeStrokeTermOrders

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 570000
attribute [local instance] partialPrime
variable (o : RectOrder) (s : Bool) (u : BankJob)

abbrev T (s : Bool) (u : BankJob) := Term u.prime u.exponent s
abbrev Terms (s : Bool) (u : BankJob) := TermDest u.prime u.exponent (m u.j) s

def terms : List (Terms s u) := termRows (m u.j) s (o.keys u)

theorem termsPerm : (o.terms s u).Perm Finset.univ.toList := termRows_perm s (o.perm u)

private theorem ticketSize (l : List PrepTicket) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [size_cons,List.length_cons]; have := size_pos a; omega

include o in
theorem termCard : Dom R (fun v => Fintype.card (T s v)) := by
  have h : Dom R (fun v => size (termFeed s v.coreOf)) :=
    ((termFeed_poly s).on (q := coreOf) coreDom).length coreDom
  refine h.mono fun v => ?_
  apply le_trans _ (ticketSize _)
  unfold coreOf
  rw [orderedTerms_eq s v.exp_pos (o.code v),List.length_map,
    (orderedTerms_perm s (o.perm v)).length_eq,Finset.length_toList,Finset.card_univ]

theorem termsDom : Dom R (fun v => (o.terms s v).length) := by
  refine (partialCard.add (arityDom.mul (o.termCard s))).mono fun v => ?_
  rw [(o.termsPerm s v).length_eq,Finset.length_toList,Finset.card_univ]
  unfold Terms TermDest
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

#print axioms termsPerm
#print axioms termsDom
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
