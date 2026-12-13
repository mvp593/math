/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexMass

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot PhysicalWalshNode
open Controlled.PositionProgram.FlexStream (spanBits deckSize)
open WalshGeneratedPhysical VisitSplice MultiplierWorkDraft Filter
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 360000

/-- At positive level the table width is paid by the arity factor dropped
when stepping down one level. Thus no dilation of the sharp penalty is needed. -/
theorem narrow : ∀ᶠ k : ℕ in atTop, ∀ P : Parent, Route.Good P k →
    3 * spanBits (predecessor P.k) P.s ≤ k := by
  filter_upwards [eventually_ge_atTop 6,exponent_top.eventually (eventually_ge_atTop 2)] with k hk ht P h
  obtain ⟨rfl,w,l,u⟩ := h
  have ha : 6 ≤ A P.k := by
    have e := (predecessor_large P.k).2
    have : 4 ≤ 2 ^ walshQueryExponent P.k := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    unfold predecessor at e; omega
  have hg := (spans P ⟨rfl,w,l,u⟩).2
  unfold spanBits grow
  rw [show predecessor P.k + 1 = A P.k from Nat.sub_add_cancel (arity_pos _)]
  cases e : P.s.level with
  | zero => simpa using hk
  | succ j =>
    rw [e,grow,pow_succ] at hg
    have := Nat.mul_le_mul_left (A P.k ^ j) ha
    simp only [Nat.succ_sub_one]; omega

theorem room_bound : ∀ᶠ k : ℕ in atTop, ∀ P : Parent, Route.Good P k →
    stepRoom P + 1 ≤ P.volume * (wingRoom k + 2) := by
  filter_upwards [narrow] with k f P h
  have z := f P h
  have m : wingRoom (spanBits (predecessor P.k) P.s) ≤ wingRoom k := by
    unfold wingRoom
    exact Nat.add_le_add_right (Nat.ceil_mono (Real.rpow_le_rpow (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (by omega : spanBits (predecessor P.k) P.s ≤ k)) _) (by norm_num))) _
  have hm := Nat.mul_le_mul (mass_le P (by rw [h.eq]; exact h)) m
  unfold stepRoom deckSize
  rw [Nat.mul_add]
  have : 1 ≤ P.volume := Nat.succ_pos _
  omega

#print axioms narrow
#print axioms room_bound
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
