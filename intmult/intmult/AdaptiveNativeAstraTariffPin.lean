/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTariffFactor
import AdaptiveNativeAstraPivotVolume

/-! An entire low-rank stage may need more than one `Plates` batch. Even
for the longer literal mixed-axis schedule the same packet-sum currency
suffices, without a polynomial in the packet arity. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange InterchangeROMRepair.Sizes
open OAI.Computability.NearSquareRoot.AdaptiveTape
open NativeFourier AstraPivot
open private incidence_nat_bound from OAI.Computability.NearSquareRoot.InterchangeLabelBudget
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

private theorem factor_arith {s o d r x y : ℕ} (hs : s ≤ 8*o) (hr : 0 < r) (hi : x ≤ y) :
    s * (4 * (15*(d*r)+1) * (1+x)) ≤ 864 * o * (2+d) * r * (1+y) + 1 := by
  have hd : 15*(d*r)+1 ≤ 16*((2+d)*r) := by rw [Nat.add_mul 2]; omega
  calc s * (4 * (15*(d*r)+1) * (1+x))
      ≤ 8*o * (4 * (16*((2+d)*r)) * (1+y)) := by gcongr
    _ = 512 * o * (2+d) * r * (1+y) := by ring
    _ ≤ 864 * o * (2+d) * r * (1+y) := by gcongr; norm_num
    _ ≤ _ := Nat.le_succ _

private theorem factor_pin {p m k : ℕ} [Fact p.Prime]
    (hk : k = adaptiveLabelRadixExponent p m) (s : ℕ) (hs : s ≤ 8*pencilOrder m) :
    s * (4 * (15*hammingReserve p k+1) * (1+incidence p k)) ≤ adaptiveNativeCallFactor p m := by
  have hr : hammingReserve p k = (2*p-1) * (2^k)^(2*p-1) := by
    simp [hammingReserve,Word,Fintype.card_fin]
  rw [hr,adaptiveNativeCallFactor,← hk]
  exact factor_arith hs (Nat.pow_pos (Nat.pow_pos (by decide)))
    (incidence_nat_bound p k (Fact.out : p.Prime).pos)

/-- Up to two physical batches. The ledger's full call factor absorbs the
incidence multiplicity and `15*reserve+1` slots of each pivot conversion. -/
theorem twice_schedule (B : Batch) {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hk : k = adaptiveLabelRadixExponent p B.m) (f : ℕ)
    {E : Type} [AddCommGroup E] [Module (ZMod p) E] (a : E →+ E) (b : Fin B.m → E →+ E) :
    B.stages * (2 * (Pin.schedule hp f (plan p k a b)).length) ≤
      2 * adaptiveNativeCallFactor p B.m * Fintype.card (Lbl p k) := by
  subst k
  have h := Pin.adaptive hp f a b B.arity
  have z := factor_pin (p := p) rfl B.stages (stages_le_order B)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h)).trans ?_
  rw [Nat.mul_left_comm,← Nat.mul_assoc B.stages,← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 z)

#print axioms twice_schedule
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
