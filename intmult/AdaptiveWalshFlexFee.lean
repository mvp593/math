/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPhase
import AdaptiveWalshStrokeSignCost

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private wordBank_size from AdaptiveWalshSlotTranspose
open private wordBankSize signColumnBudget signTransposeClock signEvaluationInput signTransposeInput from AdaptiveWalshPhysicalSign
open private flatInputSize from AdaptiveWalshFlatAddressSign
open private arity_pow from AdaptiveWalshStrokeSignCost
noncomputable section
set_option maxHeartbeats 550000

def charge (C d a : ℕ) := 500*(a+1)^3 + signColumnBudget C d a

theorem charge_poly (C d : ℕ) : Dom id (charge C d) := by
  have a := Dom.base (id : ℕ → ℕ)
  have plus := a.add (Dom.const _ 1)
  have two := (Dom.const _ 2).mul a
  have bank := (a.mul (two.add (Dom.const _ 2))).add (Dom.const _ 1)
  have base := (((two.add (Dom.const _ 1)).add bank).add (Dom.const _ 4))
  exact ((Dom.const _ 500).mul (plus.pow 3)).add
    ((base.add ((Dom.const _ C).mul ((base.add (Dom.const _ 1)).pow d))).add (Dom.const _ 2))

theorem formSize {a : ℕ} (h : ℕ) (q : Form a) : size (formKey h q) =
    (2*(a*(2*h))+1) + ((2*a+1+(2*(2*h)+1)+1) + wordBankSize a a + 1) + 1 := by
  obtain ⟨n,hs⟩ := walshQuadraticRows_count q
  simp only [formKey,size_prod,size_tally,tally_length,wordBank_size _ _ hs,n,wordBankSize]

theorem charge_covers (C d : ℕ) (u : Eval) :
    u.fee C d + size u.input + 1 ≤ charge C d (u.a+1) * (2*u.h+1) := by
  rw [Eval.fee,Eval.input,formSize,charge,Nat.add_mul (500*_)]
  unfold walshFlatSignClock walshPhysicalSignClock
  generalize signColumnBudget C d (u.a+1) = z
  dsimp only [walshFlatAddressParseClock,flatInputSize,wordBankSize,signTransposeClock,signTransposeInput,signEvaluationInput]
  ring_nf; omega

/-- The gate cost is polynomial in the arity but only linear in the slot
width. Computing once per label, rather than once per shift, absorbs that
entire polynomial in a linear bank scan. -/
theorem charge_linear (C d : ℕ) : ∃ K : ℕ, ∀ P : Parent, extent P ≤ 2^(2*P.k) →
    labelWidth P.k * (2^(A P.k*(2*H P.k P.s)) * (charge C d (A P.k)*(2*H P.k P.s+1))) ≤ K*P.volume := by
  obtain ⟨e,M,h⟩ := charge_poly C d
  refine ⟨M*2^((10*e)^2),fun P hp => ?_⟩
  let bits := A P.k*(2*H P.k P.s)
  have ht : labelWidth P.k * 2^bits ≤ sites P := by
    rw [sites,sign_cells]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (show 1 ≤ groups (W P.k) P.s from le_max_left ..))
      (Nat.le_mul_of_pos_right _ P.s.suff_pos)
  have hc : sites P ≤ extent P := by
    rw [← dimensions,Nat.mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (physical_positive P).2.1
  have hf : 2*H P.k P.s+1 ≤ 384*P.k+24 := by
    have h₀ : 0 < labelWidth P.k := by unfold labelWidth; positivity
    have h₁ : bits ≤ 2*P.k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ h₀).trans (ht.trans (hc.trans hp)))
    have h₂ : 2*H P.k P.s ≤ bits := Nat.le_mul_of_pos_left _ (show 0 < A P.k by
      unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount; positivity)
    omega
  have ha := (h (A P.k)).trans (Nat.mul_le_mul_left M (arity_pow e P))
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul ht (Nat.mul_le_mul ha hf)).trans ?_
  rw [← site_volume]
  exact le_trans (b := M*2^((10*e)^2)*(walshShiftCount P.k*(sites P*(384*P.k+24))))
    (by apply le_of_eq; ring) (Nat.mul_le_mul_left _ (Nat.le_succ _))

#print axioms charge_covers
#print axioms charge_linear
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
