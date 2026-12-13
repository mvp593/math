/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeTermStep

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLiveFieldStep NativeFieldScan NativeTileSizes
noncomputable section
set_option maxHeartbeats 1200000

def due (d : ℕ) (q : Batch) := (q.1.2.1.length+1)^2 * price d q.1.1

theorem price_due {d e : ℕ} (h : e ≤ d) (q : Batch) : price e q.1.1 ≤ due d q := by
  refine le_trans (b := price d q.1.1) ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  unfold price
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))

theorem sizes_due {d : ℕ} (hd : 2 ≤ d) (q : Batch) :
    size q.1.2 ≤ 1000 * due d q ∧ size q.1.2.2 ≤ 500 * due d q ∧
    size (sweep q.1.2.1 q.1.2.2.2.1) ≤ 200 * due d q := by
  let l := q.1.1
  have hp : 1 ≤ price d l := by show 0 < price d l; unfold price; positivity
  have hpd : price d l ≤ due d q := price_due le_rfl q
  have hbuf {x : Buffer} (hx : Full l x) : size x ≤ 200 * due d q :=
    (buffer_size_le hd l hx).trans (Nat.mul_le_mul_left _ hpd)
  have hx := hbuf q.2.2.2.1
  have hy := hbuf q.2.2.2.2.1
  have hz := hbuf (sweep_full l _ _ q.2.1 q.2.2.2.1)
  have hw : l.w ≤ price d l := by
    unfold price
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    exact le_trans (by omega : l.w ≤ l.b+l.k+l.w+2) (Nat.le_self_pow (by omega) _)
  have hmod : size q.1.2.2.1 ≤ 3 * due d q := by
    rw [q.2.2.1,size_word]
    have hm : q.1.1.p.length ≤ price d l := l.hp.trans hw
    omega
  have hstate : size q.1.2.2 ≤ 500 * due d q := by
    rw [size_prod, size_prod q.1.2.2.2]; omega
  refine ⟨?_,hstate,hz⟩
  have hc : ∀ c ∈ q.1.2.1, size c ≤ 200 * price d l := fun c h =>
    control_size_le hd ⟨(l,c,q.1.2.2.2.1),q.2.1 c h,q.2.2.2.1⟩
  have hl := size_list_le_length_add q.1.2.1 hc
  have he : (q.1.2.1.length+1)*price d l ≤ due d q :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hn := Nat.le_mul_of_pos_right (q.1.2.1.length+1) hp
  rw [Nat.mul_left_comm _ 200] at hl
  rw [Nat.add_mul,one_mul] at he hn
  rw [size_prod]; omega

#print axioms sizes_due
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
