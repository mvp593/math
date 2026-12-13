/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankPlan
import AdaptiveNativeStrokePartialMarkers

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange
open NativeFourier NativeAstraChart.Layout NativeAstraChart.Slab.Wing
open StrokeMinor StrokeMinor.Control PrepareOrder35 AstraPivot RankLinkSlim37
noncomputable section
set_option synthInstance.maxSize 512
local instance partialPrime (u : BankJob) : Fact u.prime.Prime := ⟨(modulus_spec u.2.1 u.i).1⟩

abbrev Rects (u : BankJob) := AstraPivot.Key u.exponent (Fact.out : u.prime.Prime).pos
abbrev PartialDest (u : BankJob) := Lbl u.prime u.exponent ⊕ (Fin (m u.j) × u.Rects)

private theorem keySize (l : List Incidence.Key) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [size_cons,List.length_cons]; have := size_pos a; omega

theorem keyDom : Dom R (fun v => Fintype.card v.Rects) := by
  have h : Dom R (fun v => size (packetKeys v.coreOf)) :=
    (packetKeys_poly.on (q := coreOf) coreDom).length coreDom
  refine h.mono fun v => ?_
  obtain ⟨rs,hr,he⟩ := packetKeys_exact (Fact.out : v.prime.Prime).pos v.exp_pos
  apply le_trans _ (keySize _)
  unfold coreOf
  rw [he,List.length_map,hr.length_eq,Finset.length_toList,Finset.card_univ]

theorem partialCard : Dom R (fun v => Fintype.card v.PartialDest) := by
  refine (labelsDom.add (arityDom.mul keyDom)).mono fun v => ?_
  unfold PartialDest
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

#print axioms keyDom
#print axioms partialCard
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
