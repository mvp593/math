/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePolyFee
import AdaptiveNativeStrokeCorePrice
import AdaptiveNativeStrokeExponent

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code NativeSite.AstraMint StrokeRank StrokePolyFee44
noncomputable section
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 512

/-- The controls may depend polynomially on the radix, but not on either
spectator volume. The degree threshold is fixed before the packet family. -/
def planHeader (j : PlanJob) := (tally j.m,tally (2^j.f),smallPart j)

private theorem priceHeader : ∃ C a : ℕ, ∀ j : PlanJob,
    size (planHeader j) ≤ C * (R j.m + 1)^a * (2^j.f+1)^a := by
  have msmall : Dom (fun j : PlanJob => R j.m) (fun j => j.m) :=
    (Dom.base _).mono (fun j => StrokeExponent.m_le_rows j.hm)
  obtain ⟨a,C,h⟩ := ((domTally msmall).add core_price).add (Dom.const _ 5)
  refine ⟨C,a+1,fun j => ?_⟩
  have e : size (tally j.m) + size (smallPart j) + 5 ≤ C * (R j.m + 1)^a := h j
  let y := size (tally j.m) + size (smallPart j) + 5
  have bound : y ≤ C * (R j.m + 1)^(a+1) :=
    e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have low : 2^j.f+1 ≤ (2^j.f+1)^(a+1) := Nat.le_self_pow (by omega) _
  apply le_trans _ (Nat.mul_le_mul bound low)
  have h2 : 2 * 2^j.f ≤ y * 2^j.f := Nat.mul_le_mul_right _ (by unfold y; omega)
  rw [Nat.mul_add,Nat.mul_one]
  simp only [planHeader,size_prod,size_tally,tally_length,y] at *
  omega

theorem planFee {Y : Type} [Codec Y] {g : Tally × Tally × Core → Y} (hg : Poly g) :
    ∃ d : ℕ, ∀ {I : Type} (j : I → PlanJob) {N : I → ℕ},
      (∀ i, (2^(j i).f)^d ≤ N i) →
      Fast (fun i => R (j i).m) N (fun i => planHeader (j i)) (fun i => g (planHeader (j i))) := by
  obtain ⟨C,a,hs⟩ := priceHeader
  obtain ⟨d,h⟩ := poly_fast_of_size_le hg C a
  refine ⟨d,?_⟩
  intro I j N bound
  exact h (x := fun i => planHeader (j i)) (R := fun i => R (j i).m) (b := fun i => 2^(j i).f)
    (fun _ => Nat.two_pow_pos _) bound (fun i => hs (j i))

#print axioms planFee
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
