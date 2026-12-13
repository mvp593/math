/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotSchedule
import OAI.Computability.NearSquareRoot.InterchangeTemplateCost

/-! The exact emitted slot traces fit the original integer contraction
budget, including all rows and all stages. This is a call-volume bound,
not a bound on the tape time for operating triangular updates. -/
namespace AdaptiveTape.AstraPivot.Pin
open OAI.Computability.NearSquareRoot Interchange StageLedger StageRoute StageScript Compiles
open OAI.Computability.NearSquareRoot.AdaptiveTape InterchangeROMRepair.Sizes
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
variable {p k m : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ) {E : Type} [AddCommGroup E] [Module (ZMod p) E]

theorem cap_le : cap p k ≤ 54 * (hammingReserve p k + 2) := by
  have e := Fintype.card_congr (axisIndex p k)
  rw [Fintype.card_fin] at e; unfold cap; omega

theorem emitted (a : E →+ E) (b : Fin m → E →+ E) (R : ℕ) :
    R * (schedule hp f (plan p k a b)).length ≤
      108*R*(hammingReserve p k+2)*(1+incidence p k)*
        (Fintype.card (Lbl p k)+m*(hammingLabelMatrix p (2^k)).rank) := by
  apply (Nat.mul_le_mul_left R (schedule_le hp f _)).trans
  apply (Nat.mul_le_mul_left R (Nat.mul_le_mul cap_le (conversions a b p k))).trans
  exact le_of_eq (by ring)

theorem fits (a : Fin (4*pencilOrder m) → E →+ E) (b : Fin (4*pencilOrder m) → Fin m → E →+ E) :
    (∑ s, (rows m * basisCount m)*(schedule hp f (plan p k (a s) (b s))).length) +
      4*m*(checkRows m*basisCount m)*Fintype.card (Lbl p k) ≤
    TemplateCost.calls m (hammingReserve p k) (Fintype.card (Lbl p k))
      (hammingLabelMatrix p (2^k)).rank (incidence p k) := by
  unfold TemplateCost.calls
  apply Nat.add_le_add_right
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    emitted (k := k) hp f (a i) (b i) (rows m * basisCount m)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

theorem adaptive (a : E →+ E) (b : Fin m → E →+ E) (hm : 2 ≤ m) :
    let k := adaptiveLabelRadixExponent p m
    (schedule hp f (plan p k a b)).length ≤
      4 * (15*hammingReserve p k+1) * (1+incidence p k) * Fintype.card (Lbl p k) := by
  intro k
  have e := Fintype.card_congr (axisIndex p k)
  rw [Fintype.card_fin] at e
  exact ((schedule_le hp f _).trans (Nat.mul_le_mul_left _ (conversions_adaptive a b p hm))).trans
    (le_of_eq (by unfold cap; rw [e]; ring))
end
#print axioms emitted
#print axioms fits
#print axioms adaptive
end AdaptiveTape.AstraPivot.Pin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
