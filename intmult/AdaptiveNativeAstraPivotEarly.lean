/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCross

/-! Explicit early-bank rank-one factor. Its determinant is +1 on
the same side and -1 on the opposite side; the inverse is not an
unspecified finite permutation for charging purposes. -/
namespace AdaptiveTape.AstraPivot.Pin
open OAI.Computability.NearSquareRoot.Interchange Pt
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p k n : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r) (i : Pt r) (c : ZMod n)

def delta : Reserve p k n →ₗ[ZMod n] ZMod n :=
  (-2 * c) • (weight i.lab - weight b.ref.lab : Reserve p k n →ₗ[ZMod n] ZMod n)

theorem determinant (hc : c * p = 1) : b.delta i c (mark b.ref.lab) = 0 ∨
    b.delta i c (mark b.ref.lab) = -2 := by
  by_cases h : i.side = b.ref.side <;> simp [delta,Pt.inner,h,mul_assoc,hc]

theorem leading (x : Reserve p k n) : (relative c b.ref i (x,0)).1 =
    x + b.delta i c x • mark b.ref.lab := by
  change x + inject i.lab (turn i.side 0) - inject b.ref.lab
      ((turn i.side 0 + readOut c i.lab x) - readOut c b.ref.lab (x + inject i.lab (turn i.side 0))) = _
  rw [turn_zero,map_zero,add_zero,zero_add]
  simp only [delta,inject,readOut,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_sub,Prod.snd_sub,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  simp only [sub_eq_add_neg,← neg_smul]
  congr 2; ring

variable [NeZero n]

theorem early (hc : c * p = 1) : Bank ⇑(b.split i c hc).early (6*Fintype.card (Axis p k)) := by
  have he : ⇑(b.split i c hc).early = (fun x => x + b.delta i c x • mark b.ref.lab) :=
    funext (b.leading i c)
  rw [he]
  exact Bank.rankOne b.z _ (by simp [mark,z]) _ (b.determinant i c hc)

theorem prepare (hc : c * p = 1) : Both ⇑((b.make c hc).prep i) (15*Fintype.card (Axis p k)) :=
  ((Both.left (b.early i c hc)).thenDo (b.exchanged (R := ZMod n))).weaken (by omega)
end
#print axioms determinant
#print axioms early
#print axioms prepare
end AdaptiveTape.AstraPivot.Pin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
