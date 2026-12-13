/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixTags
import AdaptiveNativeStrokeTermWidth

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 560000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev Middle := MixDest u.prime u.exponent (m u.j)

def mixedRows : List (Middle u) := mixRows (m u.j) (o.keys u)

theorem mixedPerm : (o.mixedRows u).Perm Finset.univ.toList := mixRows_perm (o.perm u)

theorem minorDom : Dom R (fun v => Fintype.card (AstraPivot.H v.prime v.exponent)) := by
  have h : Dom R (fun v => size (minorSize v.coreOf)) :=
    (minorSize_poly.on (q := coreOf) coreDom).length coreDom
  refine h.mono fun v => ?_
  unfold coreOf AstraPivot.H
  rw [Fintype.card_fin,minorSize_eq,size_tally,tally_length]
  omega

theorem mixedDom : Dom R (fun v => (o.mixedRows v).length) := by
  refine (partialCard.add (arityDom.mul minorDom)).mono fun v => ?_
  rw [(o.mixedPerm v).length_eq,Finset.length_toList,Finset.card_univ]
  unfold Middle MixDest
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

#print axioms mixedPerm
#print axioms mixedDom
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
