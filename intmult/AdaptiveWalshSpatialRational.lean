/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpatialQuantize

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Rational components of a stored inverse record, decoded using its actual
signed integer grid contents. -/
def walshGridRational {w : ℕ} (part : Bool) (p : ℕ) (x : Dusk.Grain w) : ℚ :=
  (if part then ((Grid.aspect x).re : ℚ) else ((Grid.aspect x).im : ℚ)) / 2^p

theorem walshGridRational_meaning {w : ℕ} (p : ℕ) (x : Dusk.Grain w) :
    complexRat (walshGridRational true p x) (walshGridRational false p x) = Grid.meaning p w x := by
  unfold walshGridRational complexRat Grid.meaning
  simp only [ite_true, Bool.false_eq_true, ite_false, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  have hpow : (2:ℂ)^p = (((2:ℝ)^p : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow]
  apply (eq_div_iff (by exact_mod_cast (pow_ne_zero p (by norm_num : (2:ℝ) ≠ 0)))).2
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> field_simp <;> simp [Grid.toC]

/-- Rational component of the compensated shift lift, computed directly from
 the stored inverse degrees. `coord` selects the real or imaginary component
of the (possibly complex-rounded) inverse output. -/
noncomputable def walshSpatialLiftRat {a W k : ℕ} {s : Shape} (part second coord : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : ℕ) (j : Fin (walshShiftCount k)) : ℚ :=
  ∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val * (2:ℚ)^(9*k) *
    walshGridRational coord (fractionBits k)
      (walshInverseSolvedDegree part second hw parent width x sign i n)

/-- The rational lift exactly represents the complex reconstruction lift. -/
theorem walshSpatialLiftRat_eq {a W k : ℕ} {s : Shape} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : ℕ) (j : Fin (walshShiftCount k)) :
    complexRat (walshSpatialLiftRat part second true hw parent width x sign n j)
      (walshSpatialLiftRat part second false hw parent width x sign n j) =
    ∑ i : Fin (walshRepairChecks k), (j.val : ℂ)^i.val * ((2:ℂ)^(9*k) *
      meaningRow (fractionBits k) (walshInverseSolvedDegree part second hw parent width x sign i) n) := by
  have hc (i : Fin (walshRepairChecks k)) := walshGridRational_meaning (fractionBits k)
    (walshInverseSolvedDegree part second hw parent width x sign i n)
  have hh (A B : ℚ) (C : ℚ) : complexRat (C*A) (C*B) = (C:ℂ) * complexRat A B := by
    apply Complex.ext <;> simp [complexRat, Complex.mul_re, Complex.mul_im, Rat.cast_mul]
  have hsum {ι : Type} [Fintype ι] (r m : ι → ℚ) : complexRat (∑ i, r i) (∑ i, m i) =
      ∑ i, complexRat (r i) (m i) := by
    apply Complex.ext <;> simp [complexRat, Rat.cast_sum, Complex.re_sum, Complex.im_sum]
  unfold walshSpatialLiftRat
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hh, hc i]
  push_cast
  rw [mul_assoc]
  rfl

/-- Both coordinates of the final reconstruction are rational sums of the
original stored component and the four compensated inverse lifts. -/
noncomputable def walshSpatialComponentRat {a W k : ℕ} {s : Shape} (part coord : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) : ℚ :=
  let p := generatedWalshRepairPredictorValue k sign j
  let X := if part then walshOrdinalBankRe width x g t j z else walshOrdinalBankIm width x g t j z
  let n := rowPos a s g z t
  (if coord then (p - (2:ℚ)⁻¹ * (p^3-p)) * X else 0) -
    p * walshSpatialLiftRat part false coord hw parent width x sign n j +
    walshSpatialLiftRat part true coord hw parent width x sign n j

/-- The rational component pair is the same actual spatial reconstruction
used in the complex accuracy theorem. -/
theorem walshSpatialComponentRat_eq {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) :
    complexRat (walshSpatialComponentRat part true hw parent width x sign g t z j)
      (walshSpatialComponentRat part false hw parent width x sign g t z j) =
      walshSpatialComponent part hw parent width x sign g t z j := by
  unfold walshSpatialComponentRat walshSpatialComponent
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have ha (r i r' i' : ℚ) : complexRat (r+r') (i+i') = complexRat r i + complexRat r' i' := by
    apply Complex.ext <;> simp [complexRat]
  have hs (c r i : ℚ) : complexRat (c*r) (c*i) = (c:ℂ) * complexRat r i := by
    apply Complex.ext <;> simp [complexRat, Complex.mul_re, Complex.mul_im]
  have hz (r : ℚ) : complexRat r 0 = (r:ℂ) := by apply Complex.ext <;> simp [complexRat]
  simp only [sub_eq_add_neg, ← neg_mul, ha, hs, hz, Rat.cast_neg]
  rw [walshSpatialLiftRat_eq, walshSpatialLiftRat_eq, Rat.cast_mul]

/-- The final rational pair combines both separately solved components,
including their complex rounding terms. -/
noncomputable def walshSpatialRat {a W k : ℕ} {s : Shape} (coord : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) : ℚ :=
  walshSpatialComponentRat true coord hw parent width x sign g t z j +
    (if coord then -walshSpatialComponentRat false false hw parent width x sign g t z j
     else walshSpatialComponentRat false true hw parent width x sign g t z j)

theorem walshSpatialRat_eq {a W k : ℕ} {s : Shape}
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) (j : Fin (walshShiftCount k)) :
    complexRat (walshSpatialRat true hw parent width x sign g t z j)
      (walshSpatialRat false hw parent width x sign g t z j) =
      walshSpatialComponent true hw parent width x sign g t z j +
        Complex.I * walshSpatialComponent false hw parent width x sign g t z j := by
  rw [← walshSpatialComponentRat_eq true hw parent width x sign g t z j,
      ← walshSpatialComponentRat_eq false hw parent width x sign g t z j]
  apply Complex.ext <;> simp [walshSpatialRat, complexRat, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

open private asRecord from AdaptiveWalshMomentPacket
open private querySign from AdaptiveWalshHermite

/-- The final grid value of the rational reconstruction has the required
pointwise accuracy relative to the signed live record. -/
theorem walshSpatialRat_quantized {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (j : Fin (walshShiftCount k)) :
    let n := rowPos a s g z t
    let r := walshSpatialRat true hw parent width x sign g t z j
    let i := walshSpatialRat false hw parent width x sign g t z j
    ‖Grid.meaning (fractionBits k) (componentBits k) (quantize (fractionBits k) (componentBits k) r i) -
      (querySign sign : ℂ) * value k (asRecord width (x j n))‖ ≤ 1 / (2:ℝ)^(50*k) := by
  intro n r i
  have hl : 0 < s.level := by omega
  have hk : 1 ≤ k := by have := criterion_of_log_two k hx; omega
  have hnorm : ‖value k (asRecord width (x j n))‖ ≤ (2:ℝ)^(16*k) := by
    rw [value_asRecord]
    exact (nodeValues_entry_le (x j) (rowPos_lt_count s hl g z t hg)).trans (hsrc j)
  have hsign : ‖(querySign sign : ℂ)‖ = 1 := by simp [querySign, norm_pow]
  apply walshSpatialQuantize_error hk r i
  · rw [norm_mul, hsign, one_mul]
    exact hnorm
  · rw [show complexRat r i = _ from walshSpatialRat_eq hw parent width x sign g t z j]
    exact walshComplexSpatial_accuracy hw parent hacc hpos hd hdepth hvol width x sign hx hsrc g hg t z j

#print axioms walshSpatialRat_quantized
#print axioms walshSpatialRat_eq
#print axioms walshGridRational_meaning
#print axioms walshSpatialLiftRat_eq
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
