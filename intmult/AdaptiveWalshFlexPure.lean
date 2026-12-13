/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRegroup

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private packPair from AdaptiveWalshChargedPlans
noncomputable section
variable {d h c m : ℕ}

theorem divide_zero (u : Cut d h c) (x y : Bits d)
    (e : (divide u ((splitBits d d).symm (x,y))).2 = 0) :
    (u x).2 = 0 ∧ (u y).2 = 0 := by
  unfold divide at e
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply] at e
  have t := congrArg (splitBits c c) e
  rw [LinearEquiv.apply_symm_apply,map_zero] at t
  have a := congrArg Prod.fst t
  have b := congrArg Prod.snd t
  exact ⟨a,b⟩

theorem pure (out : Bool) (u : Cut d h c) (x : Physical d m)
    (e : (regroupFree m out u x).2 = 0) :
    (u (x.1.1 0)).2 = 0 ∧ (u (x.1.2 0)).2 = 0 ∧ x.2 = 0 := by
  have a : (divide u (pair d out x.1)).2 = 0 := congrArg Prod.fst e
  have b : packPair m x.2 = 0 := congrArg Prod.snd e
  have z : x.2 = 0 := (packPair m).injective (b.trans (map_zero _).symm)
  cases out with
  | false =>
    have t := divide_zero u (x.1.1 0) (x.1.2 0) a
    exact ⟨t.1,t.2,z⟩
  | true =>
    have t := divide_zero u (x.1.2 0) (x.1.1 0) a
    exact ⟨t.2,t.1,z⟩

#print axioms pure
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
