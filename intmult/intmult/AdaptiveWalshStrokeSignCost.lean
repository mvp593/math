/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedSign

namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode KernelPass
open VisitSplice WalshGeneratedPhysical
open private wordBankSize from AdaptiveWalshPhysicalSign
open private flatInputSize from AdaptiveWalshFlatAddressSign
noncomputable section
set_option maxHeartbeats 650000

private theorem arity_bits (p : Parent) :
    walshSpectralBankArity (signIndex p)+1 ≤ 2^(10*walshShiftDegree p.k) := by
  let d := walshShiftDegree p.k
  have he : d = walshQueryExponent p.k+1 := walshQueryCount_clog _
  have hd : 1 ≤ d := by omega
  have hh := (walshHalfLabels_bounds p.k).1
  have hb := (walshLabelAlphabet_bounds p.k).2
  have h₀ : 1 ≤ walshHalfLabels p.k := le_max_left ..
  have hl : walshAlphabetExponent p.k ≤ 4*d := by
    have := Nat.mul_le_mul_right (walshAlphabetExponent p.k) (Nat.mul_le_mul_left 2 h₀)
    omega
  have hq : walshQueryCount p.k ≤ 2^d := Nat.le_pow_clog (by decide) _
  have h1 : walshQueryCount p.k ≤ 2^(5*d) := hq.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : 2*walshHalfLabels p.k*2^walshAlphabetExponent p.k ≤ 2*2^(5*d) := by
    rw [Nat.mul_assoc]
    have h2 := Nat.mul_le_mul ((show walshHalfLabels p.k ≤ d by omega).trans (Nat.lt_two_pow_self.le))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    rw [← pow_add,show d+4*d=5*d by omega] at h2
    exact Nat.mul_le_mul_left 2 h2
  have h3 : 8*2^(5*d) ≤ 2^(10*d) := by
    rw [show 8 = 2^3 from rfl,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4 := Nat.two_pow_pos (5*d)
  change (walshQueryCount p.k+2*walshHalfLabels p.k*2^walshAlphabetExponent p.k)+
    (walshQueryCount p.k+2*walshHalfLabels p.k*2^walshAlphabetExponent p.k)+1 ≤ 2^(10*d)
  omega

private theorem arity_pow (e : ℕ) (p : Parent) :
    (walshSpectralBankArity (signIndex p)+1)^e ≤ 2^((10*e)^2)*walshShiftCount p.k := by
  refine (Nat.pow_le_pow_left (arity_bits p) e).trans ?_
  unfold walshShiftCount walshShiftMoment
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rcases le_total (10*e) (walshShiftDegree p.k) with he|he <;> nlinarith

private def fee (C d K a : ℕ) := 200*(a+1)^2 + walshSpectralFlatFee C d a + K*(24*(a+1))
private theorem fee_poly (C d K : ℕ) : Dom id (fee C d K) := by
  have a := (Dom.base (id : ℕ → ℕ)).add (Dom.const _ 1)
  have b := (Dom.const _ 10).mul a
  have c := (b.add ((Dom.const _ C).mul ((b.add (Dom.const _ 1)).pow d))).add (Dom.const _ 2)
  exact (((Dom.const _ 200).mul (a.pow 2)).add c).add ((Dom.const _ K).mul ((Dom.const _ 24).mul a))

private theorem fee_bound (C d K : ℕ) (i : WalshSpectralBankIndex) :
    walshSpectralFlatBudget C d (walshSpectralBankArity i) (2*i.2.2.1) +
      K*(size (walshSpectralBankHeader i)+1) ≤ fee C d K (walshSpectralBankArity i)*(2*i.2.2.1+1) := by
  have flat (a f : ℕ) : walshSpectralFlatBudget C d a f ≤ (200*(a+1)^2+walshSpectralFlatFee C d a)*(f+1) := by
    dsimp only [walshSpectralFlatBudget,walshFlatAddressParseClock,wordBankSize,flatInputSize]
    ring_nf; omega
  have hdr : size (walshSpectralBankHeader i)+1 ≤ 24*(walshSpectralBankArity i+1)*(2*i.2.2.1+1) := by
    simp only [walshSpectralBankHeader,size_prod,size_tally,tally_length,walshSpectralBankBits,
      walshSpectralBankArity,BinaryQuery.Arity]
    ring_nf; omega
  unfold fee
  rw [Nat.add_mul, Nat.mul_assoc K]
  exact Nat.add_le_add (flat ..) (Nat.mul_le_mul_left K hdr)

theorem active_price_linear (C d K : ℕ) : ∃ L, ∀ p : Parent, extent p ≤ 2^(2*p.k) →
    activePrice C d K p ≤ L*p.volume := by
  obtain ⟨e,M,h⟩ := fee_poly C d K
  refine ⟨M*2^((10*e)^2),fun p hp => ?_⟩
  let i := signIndex p
  have hs : 2^walshSpectralBankBits i ≤ sites p := by
    have h₁ := Nat.le_mul_of_pos_right (2^walshSpectralBankBits i) p.s.suff_pos
    rw [sites,sign_cells]
    exact h₁.trans (Nat.le_mul_of_pos_left _ (physical_positive p).1)
  have hc : sites p ≤ extent p := by
    rw [← dimensions,Nat.mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (physical_positive p).2.1
  have hf : 2*i.2.2.1+1 ≤ 384*p.k+24 := by
    have h₁ : walshSpectralBankBits i ≤ 2*p.k :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans (hc.trans hp))
    have ha : 0 < walshSpectralBankArity i := Nat.add_pos_left (Nat.add_pos_left i.1.property _) _
    have h₂ : 2*i.2.2.1 ≤ walshSpectralBankBits i := Nat.le_mul_of_pos_left _ ha
    omega
  have ha := (h (walshSpectralBankArity i)).trans (Nat.mul_le_mul_left M (arity_pow e p))
  have hb := (fee_bound C d K i).trans (Nat.mul_le_mul ha hf)
  refine (Nat.mul_le_mul hs hb).trans ?_
  rw [← site_volume]
  exact le_trans (b := M*2^((10*e)^2)*(walshShiftCount p.k*(sites p*(384*p.k+24))))
    (by apply le_of_eq; ring) (Nat.mul_le_mul_left _ (Nat.le_succ _))

#print axioms active_price_linear
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
