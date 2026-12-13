/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriDose

/-! Parametric stroke cap for the actual Tri dose (extension of slim13 cost).

For every dose `d i` (all of `p,k,f,m,G,S,N,R` vary), with `2 ≤ m` and
`0 < G`, put `n = 2^f`.  The middle factor is `n^m * G * n^m ≥ (n^m)^2
= n^(2m) ≥ n^4`, and `before = radix * middle * front` with both outer
factors positive, so `n^4 ≤ before`.  From `dim : before * n * afterCount
= N` and positivity, `before ≤ N`, `before * n ≤ N`, `afterCount * n ≤ N`
and `before * afterCount ≤ N`.  Hence `n^2, n^3, n^4 ≤ N`, each is priced
by `Cost R N` at exponent `0`, and so is `before * n + afterCount * n`
(constant `2`).  Also `Dom R (clog 2 n)` when `f ≤ R`, and the exact
offset list is priced at exponent `1` as in slim13. -/
namespace AdaptiveTape.NativeSite.AstraMintStrokeCap
open OAI.Computability.IntegerMultiplication Code Bits Strip
open NativeSite.AstraMint
open AstraMint
open AdaptiveTape.NativeSite.AstraTri
noncomputable section

variable {A : Type} [Codec A] {ι : Type} (d : ι → Dose A)

theorem stroke_cap_cost (hm : ∀ i, 2 ≤ (d i).m) (hG : ∀ i, 0 < (d i).G)
    (hfR : ∀ i, (d i).f ≤ (d i).R) :
    (∀ i, (d i).before * (2 ^ (d i).f) ≤ (d i).N) ∧
    (∀ i, (2 ^ (d i).f) ^ 2 ≤ (d i).N) ∧
    (∀ i, (2 ^ (d i).f) ^ 3 ≤ (d i).N) ∧
    (∀ i, (2 ^ (d i).f) ^ 4 ≤ (d i).before) ∧
    (∀ i, (2 ^ (d i).f) ^ 4 ≤ (d i).N) ∧
    (∀ i, (d i).before * (d i).afterCount ≤ (d i).N) ∧
    (∀ i, (d i).afterCount * (2 ^ (d i).f) ≤ (d i).N) ∧
    (Dom (fun i => (d i).R) (fun i => Nat.clog 2 (2 ^ (d i).f))) ∧
    (Cost (fun i => (d i).R) (fun i => (d i).N)
      (fun i => size (offsets (d i).controls))) ∧
    (Cost (fun i => (d i).R) (fun i => (d i).N)
      (fun i => (2 ^ (d i).f) ^ 4)) ∧
    (Cost (fun i => (d i).R) (fun i => (d i).N)
      (fun i => (d i).before * (2 ^ (d i).f) + (d i).afterCount * (2 ^ (d i).f))) := by
  have key : ∀ i, (2 ^ (d i).f) ^ 4 ≤ (d i).before ∧
      (d i).before * (2 ^ (d i).f) ≤ (d i).N ∧
      (d i).before ≤ (d i).N ∧
      (d i).before * (d i).afterCount ≤ (d i).N ∧
      (d i).afterCount * (2 ^ (d i).f) ≤ (d i).N := by
    intro i
    have hdim := (d i).dim
    have hNpos : 0 < (d i).N := (d i).live
    have hn : 0 < 2 ^ (d i).f := pow_pos (by norm_num) _
    have hbne : (d i).before ≠ 0 := by
      rintro hz
      rw [hz] at hdim
      simp at hdim
      omega
    have hane : (d i).afterCount ≠ 0 := by
      rintro hz
      rw [hz] at hdim
      simp at hdim
      omega
    have hbefore_eq : (d i).before =
        radix (d i).p (d i).k (d i).f * middle (d i).f (d i).m (d i).G *
          front (d i).axis (d i).f := rfl
    have hrad : 0 < radix (d i).p (d i).k (d i).f :=
      pow_pos (pow_pos (by norm_num) _) _
    have hfront : 0 < front (d i).axis (d i).f :=
      pow_pos (pow_pos (by norm_num) _) _
    have hmid_ge : ((2 ^ (d i).f) ^ (d i).m) * ((2 ^ (d i).f) ^ (d i).m) ≤
        middle (d i).f (d i).m (d i).G := by
      show ((2 ^ (d i).f) ^ (d i).m) * ((2 ^ (d i).f) ^ (d i).m) ≤
        ((2 ^ (d i).f) ^ (d i).m * (d i).G) * ((2 ^ (d i).f) ^ (d i).m)
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (hG i)) (le_refl _)
    have hfour_le_mid : (2 ^ (d i).f) ^ 4 ≤
        middle (d i).f (d i).m (d i).G := by
      refine le_trans ?_ hmid_ge
      rw [← pow_add]
      have h2m : 4 ≤ (d i).m + (d i).m := by have := hm i; omega
      exact Nat.pow_le_pow_right hn h2m
    have hbefore_ge : (2 ^ (d i).f) ^ 4 ≤ (d i).before := by
      rw [hbefore_eq]
      refine le_trans hfour_le_mid ?_
      refine le_trans (Nat.le_mul_of_pos_right _ hfront) ?_
      have e : radix (d i).p (d i).k (d i).f * middle (d i).f (d i).m (d i).G *
          front (d i).axis (d i).f =
          radix (d i).p (d i).k (d i).f * (middle (d i).f (d i).m (d i).G *
            front (d i).axis (d i).f) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_left _ hrad
    have hbn : (d i).before * (2 ^ (d i).f) ≤ (d i).N := by
      rw [← hdim]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hane)
    have hb_le : (d i).before ≤ (d i).N :=
      le_trans (Nat.le_mul_of_pos_right _ hn) hbn
    have hba : (d i).before * (d i).afterCount ≤ (d i).N := by
      rw [← hdim]
      have e : (d i).before * (2 ^ (d i).f) * (d i).afterCount =
          (d i).before * (d i).afterCount * (2 ^ (d i).f) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ hn
    have han : (d i).afterCount * (2 ^ (d i).f) ≤ (d i).N := by
      rw [← hdim]
      have e : (d i).before * (2 ^ (d i).f) * (d i).afterCount =
          ((d i).afterCount * (2 ^ (d i).f)) * (d i).before := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hbne)
    exact ⟨hbefore_ge, hbn, hb_le, hba, han⟩
  refine ⟨fun i => (key i).2.1, fun i => ?_, fun i => ?_,
    fun i => (key i).1, fun i => le_trans (key i).1 (key i).2.2.1,
    fun i => (key i).2.2.2.1, fun i => (key i).2.2.2.2, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (pow_pos (by norm_num) _) (by norm_num : 2 ≤ 4))
      (le_trans (key i).1 (key i).2.2.1)
  · exact le_trans (Nat.pow_le_pow_right (pow_pos (by norm_num) _) (by norm_num : 3 ≤ 4))
      (le_trans (key i).1 (key i).2.2.1)
  · refine ⟨1, 1, fun i => ?_⟩
    show Nat.clog 2 (2 ^ (d i).f) ≤ 1 * ((d i).R + 1) ^ 1
    rw [Nat.clog_pow 2 (d i).f (by norm_num)]
    simp only [pow_one, Nat.one_mul]
    have h := hfR i
    omega
  · refine ⟨4, 1, fun i => ?_⟩
    have hInst : NeZero (2 ^ (d i).f) := ⟨pow_ne_zero _ (by norm_num)⟩
    have hsize : size (offsets (d i).controls) ≤
        1 + (d i).before * (2 * (2 ^ (d i).f) + 2) := by
      have htab := sizeTab (fun u => tally ((d i).controls u).val)
        (B := 2 * (2 ^ (d i).f) + 1) (fun u => by
          rw [size_tally, tally_length]
          have hv := ((d i).controls u).val_lt
          omega)
      have heq : offsets (d i).controls =
          List.ofFn (fun u => tally ((d i).controls u).val) := rfl
      rw [heq]
      refine le_trans htab (by ring_nf; omega)
    have hbn := (key i).2.1
    have hb_le := (key i).2.2.1
    have hbill : (d i).N + 1 ≤ ((d i).N + 1) * ((d i).R + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    show size (offsets (d i).controls) ≤ 4 * bill (fun i => (d i).R) (fun i => (d i).N) 1 i
    simp only [bill, pow_one]
    nlinarith [hsize, hbn, hb_le, hbill]
  · refine ⟨1, 0, fun i => ?_⟩
    have h4 := le_trans (key i).1 (key i).2.2.1
    show (2 ^ (d i).f) ^ 4 ≤ 1 * bill (fun i => (d i).R) (fun i => (d i).N) 0 i
    simp only [bill, pow_zero, mul_one, one_mul]
    omega
  · refine ⟨2, 0, fun i => ?_⟩
    have h1 := (key i).2.1
    have h2 := (key i).2.2.2.2
    show (d i).before * (2 ^ (d i).f) + (d i).afterCount * (2 ^ (d i).f) ≤
      2 * bill (fun i => (d i).R) (fun i => (d i).N) 0 i
    simp only [bill, pow_zero, mul_one]
    omega

#print axioms stroke_cap_cost
end
end AdaptiveTape.NativeSite.AstraMintStrokeCap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
