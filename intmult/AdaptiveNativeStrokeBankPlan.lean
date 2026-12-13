/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBankJob
import AdaptiveNativeStrokePlanPass
import AdaptiveNativeStrokePrepareFeed

namespace AdaptiveTape.NativeSite.AstraMint.BankJob
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Interchange AdaptiveTape
open NativeLiveFrame NativeLiveFrame.Radices NativeFourier InterchangeFrameExec
open NativeAstraChart.Layout NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group.Slice
open StrokeMinor.Control AstraPivot
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
variable (u : BankJob)

abbrev atPacket {c t : ℕ} (h : Ready c t) (i : WidePacket c) : BankJob := ⟨c,t,⟨h⟩,i⟩
abbrev params := fullJob u.H u.i
abbrev coreOf := core u.prime u.exponent

theorem odd : 2 < u.prime := (modulus_spec u.2.1 u.i).2
theorem exp_pos : 1 ≤ u.exponent := Nat.succ_pos _

theorem planEq : planHeader u.params = (tally (m u.j),tally (2^f u.j),u.coreOf) := by
  have hp : u.prime = chosen u.params := Physical.modulus_eq u.2.1 u.i
  have hk : u.exponent = StrokeMinor.Control.exponent u.params := by
    change Physical.k u.2.1 u.i = _
    rw [radix u.H u.i]
    exact congrArg (fun p => adaptiveLabelRadixExponent p (m u.j)) hp
  exact Prod.ext rfl (Prod.ext rfl (congrArg₂ core hp.symm hk.symm))

theorem coreDom : Dom R (fun v => size v.coreOf) := by
  have h := core_price.map params
  obtain ⟨e,C,hC⟩ := h
  refine ⟨e,C,fun v => ?_⟩
  have a : smallPart v.params = v.coreOf := congrArg (fun q => q.2.2) v.planEq
  exact (congrArg size a.symm).le.trans (hC v)

theorem labelsDom : Dom R (fun v => Fintype.card (Lbl v.prime v.exponent)) := by
  refine coreDom.mono fun v => ?_
  simp only [coreOf,core,size_prod,size_tally,tally_length]
  omega

abbrev Dest := Lbl u.prime u.exponent ⊕ Endpt u.exponent (Nat.lt_trans (by decide : 0 < 2) u.odd) false

private theorem length_bound {X : Type} [Codec X] (l : List X) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [size_cons,List.length_cons]; have := size_pos a; omega

theorem destDom : Dom R (fun v => Fintype.card v.Dest) := by
  have h : Dom R (fun v => size (prepareFeed v.coreOf)) :=
    (prepareFeed_poly.on (q := coreOf) coreDom).length coreDom
  refine h.mono fun v => ?_
  obtain ⟨rs,_,_,perm,eq⟩ := prepareFeed_exact (Nat.lt_trans (by decide : 0 < 2) v.odd) v.exp_pos
  apply le_trans _ (length_bound _)
  rw [show prepareFeed v.coreOf = _ from eq,List.length_map,perm.length_eq,Finset.length_toList,Finset.card_univ]

#print axioms planEq
#print axioms labelsDom
#print axioms destDom
end
end AdaptiveTape.NativeSite.AstraMint.BankJob
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
