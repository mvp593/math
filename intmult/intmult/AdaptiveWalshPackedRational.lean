/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRationalRecord
import OAI.Computability.NearSquareRoot.PrecisionGrid

/-! Rational arithmetic on the packed complex records of the Walsh film. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

open private roundArgs from AdaptiveWalshRationalRecord
open private coefficientDivisionFinish from AdaptiveInterpolationDivisionScan

/-- Rational multiplier, source record, and destination accumulator. -/
abbrev WalshPackedMulAddInput := HermiteFraction × (Dusk.Pair × Dusk.Pair)

private def realArgs (p : WalshPackedMulAddInput) : WalshRationalMulAddInput :=
  (ruler p.2.1.1, p.1, (Grid.disp p.2.1).1, (Grid.disp p.2.2).1)

private def imagArgs (p : WalshPackedMulAddInput) : WalshRationalMulAddInput :=
  (ruler p.2.1.1, p.1, (Grid.disp p.2.1).2, (Grid.disp p.2.2).2)

private def packedComponents (p : WalshPackedMulAddInput) : Grid.Coef :=
  (walshRationalMulAdd (realArgs p), walshRationalMulAdd (imagArgs p))

def walshPackedMulAdd (p : WalshPackedMulAddInput) : Dusk.Pair :=
  Grid.spell (packedComponents p)

private theorem resize_length (s : Tally) (w : Word) :
    (resize (s,w)).length = s.length := by
  rw [show resize (s,w) = sized s.length w by simp [resize, sized, cutLists, fill], sized_length]

private theorem component_length (p : WalshRationalMulAddInput) :
    (walshRationalMulAdd p).2.length = p.1.length := by
  change (streamingCoefficientQuotient (roundArgs p)).length = _
  unfold streamingCoefficientQuotient coefficientDivisionFinish
  exact resize_length _ _

/-- The record represented by the two rounded words, including wrap on
inputs outside the accuracy guard. -/
def walshGrainMulAdd {w : ℕ} (q : HermiteFraction) (x a : Dusk.Grain w) : Dusk.Grain w :=
  Grid.wrapMap w (Grid.content (packedComponents (q, Dusk.mark x, Dusk.mark a)))

theorem walshGrainMulAdd_mark {w : ℕ} (q : HermiteFraction) (x a : Dusk.Grain w) :
    walshPackedMulAdd (q, Dusk.mark x, Dusk.mark a) = Dusk.mark (walshGrainMulAdd q x a) := by
  let p : WalshPackedMulAddInput := (q, Dusk.mark x, Dusk.mark a)
  have width : (ruler p.2.1.1).length = w + 1 := by simp [p, Dusk.mark]
  exact Grid.spellG (packedComponents p)
    ⟨(component_length _).trans width, (component_length _).trans width⟩

private theorem pull_length (w : Word) : (Grid.pull w).2.length = w.length := by
  unfold Grid.pull Dusk.shade Dusk.plan
  cases w.reverse.headD false <;> simp [resize_length]

private abbrev shortWidth (p : WalshPackedMulAddInput) :=
  p.1.1.2.length + p.1.2.length + 1

/-- The two component passes reuse their scratch, and each short operand
is read from the supplied rational coefficient. -/
theorem walshPackedMulAdd_bounded :
    BoundedTask
      (fun p : WalshPackedMulAddInput => 16384 * ((size p + 1) * shortWidth p))
      (fun p => 16384 * (size p + 1)) send (fun p => send (walshPackedMulAdd p)) := by
  let realOut (p : WalshPackedMulAddInput) := walshRationalMulAdd (realArgs p)
  let imagOut (p : WalshPackedMulAddInput) := walshRationalMulAdd (imagArgs p)
  let mid p := (realOut p, imagArgs p)
  let done p := (imagOut p, realOut p)
  have prepare : Easy (fun p : WalshPackedMulAddInput => (realArgs p, imagArgs p)) := by
    unfold realArgs imagArgs
    fun_prop
  have swap : Easy (Prod.swap : Grid.S × WalshRationalMulAddInput → _) := Easy.exchange
  have finish : Easy (fun s : Grid.Coef => Grid.spell s.swap) :=
    Easy.exchange.compose Grid.spell_easy
  have realRun := (walshRationalMulAdd_bounded.on realArgs).left (fun p => send (imagArgs p))
  have imagRun := (walshRationalMulAdd_bounded.on imagArgs).left (fun p => send (realOut p))
  have run := ((((BoundedTask.of_time prepare).compose realRun).compose
    ((BoundedTask.of_time swap).on mid)).compose imagRun).compose
    ((BoundedTask.of_time finish).on done)
  have sizeInput (p : WalshPackedMulAddInput) :
      size p = size p.1 + size p.2.1.1 + size p.2.1.2 + size p.2.2.1 + size p.2.2.2 + 4 := by
    rw [size_prod p, size_prod p.2, size_prod p.2.1, size_prod p.2.2]
    omega
  have args (p : WalshPackedMulAddInput) :
      size (realArgs p) + 1 ≤ 4 * (size p + 1) ∧
      size (imagArgs p) + 1 ≤ 4 * (size p + 1) := by
    rw [sizeInput]
    constructor <;>
      simp [realArgs, imagArgs, Grid.disp, size_prod,
        pull_length, size_tally, size_word] <;> omega
  have out (p : WalshPackedMulAddInput) :
      size (realOut p) ≤ 2 * (size p + 1) ∧ size (imagOut p) ≤ 2 * (size p + 1) := by
    rw [sizeInput]
    constructor <;>
      simp [realOut, imagOut, realArgs, imagArgs,
        component_length, size_word] <;> omega
  refine run.mono ?_ ?_
  · intro p
    let clock := (size p + 1) * shortWidth p
    have base : size p + 1 ≤ clock :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    obtain ⟨s₁, s₂⟩ := args p
    obtain ⟨r₁, r₂⟩ := out p
    have t₁ : (size (realArgs p) + 1) * shortWidth p ≤ 4 * clock := by
      simpa only [clock, Nat.mul_assoc] using Nat.mul_le_mul_right (shortWidth p) s₁
    have t₂ : (size (imagArgs p) + 1) * shortWidth p ≤ 4 * clock := by
      simpa only [clock, Nat.mul_assoc] using Nat.mul_le_mul_right (shortWidth p) s₂
    change size p + 1024 * ((size (realArgs p) + 1) * shortWidth p) + size (mid p) +
      1024 * ((size (imagArgs p) + 1) * shortWidth p) + size (done p) ≤ 16384 * clock
    rw [size_prod (mid p), size_prod (done p)]
    change _ + (size (realOut p) + size (imagArgs p) + 1) + _ +
      (size (imagOut p) + size (realOut p) + 1) ≤ _
    omega
  · intro p
    obtain ⟨s₁, s₂⟩ := args p
    obtain ⟨r₁, r₂⟩ := out p
    change max (max (max (max (size p + size p)
      (1024 * (size (realArgs p) + 1) + size (imagArgs p))) (size (mid p) + size (mid p)))
      (1024 * (size (imagArgs p) + 1) + size (realOut p)))
      (size (done p) + size (done p)) ≤ _
    simp only [max_le_iff, size_prod (mid p), size_prod (done p)]
    dsimp only [mid, done] at *
    omega

private noncomputable def intended (p : WalshRationalMulAddInput) : ℚ :=
  hermiteFractionValue p.2.1 * (Grid.whole p.2.2.1 : ℚ) + (Grid.whole p.2.2.2 : ℚ)

private theorem component_guarded (p : WalshRationalMulAddInput) {w : ℕ}
    (hw : p.1.length = w + 1) (hd : hermiteFractionValid p.2.1)
    (guard : |intended p| + 1 < (2 : ℚ)^w) :
    |Grid.whole (walshRationalMulAdd p)| < (2 : ℤ)^w ∧
    |(Grid.whole (walshRationalMulAdd p) : ℚ) - intended p| < 1 := by
  let a := Grid.whole p.2.2.1 * Grid.whole p.2.1.1 + Grid.whole p.2.2.2 * value p.2.1.2
  let d := value p.2.1.2
  have hden : (0 : ℚ) < d := by exact_mod_cast (show 0 < d from hd)
  have hex : (a : ℚ) / d = intended p := by
    unfold a intended hermiteFractionValue d
    push_cast
    have hnz : (value p.2.1.2 : ℚ) ≠ 0 := hden.ne'
    field_simp [hnz]
  have magnitude : (a.natAbs : ℚ) / d = |intended p| := by
    rw [← hex, abs_div, abs_of_pos hden, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have quot : (↑(a.natAbs / d) : ℚ) ≤ (a.natAbs : ℚ) / d := by
    apply (le_div_iff₀ hden).2
    exact_mod_cast Nat.div_mul_le_self a.natAbs d
  have fit : a.natAbs / d < 2 ^ p.1.length := by
    rw [hw]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ w) :
      2^w ≤ 2^(w+1))
    rw [magnitude] at quot
    exact_mod_cast (show (↑(a.natAbs / d) : ℚ) < (2:ℚ)^w by linarith only [quot, guard])
  have err : |(Grid.whole (walshRationalMulAdd p) : ℚ) - intended p| < 1 :=
    walshRationalMulAdd_error p hd fit
  refine ⟨?_, err⟩
  have h : |(Grid.whole (walshRationalMulAdd p) : ℚ)| < (2:ℚ)^w := by
    have triangle := abs_add_le ((Grid.whole (walshRationalMulAdd p) : ℚ) - intended p) (intended p)
    rw [sub_add_cancel] at triangle
    linarith only [err, guard, triangle]
  exact_mod_cast h

/-- The emitted word decodes at the original grid width. A unit of
headroom for the exact update rules out wrap in both components. -/
theorem walshPackedMulAdd_accuracy {w : ℕ} (f : ℕ) (q : HermiteFraction)
    (x a : Dusk.Grain w) (hd : hermiteFractionValid q)
    (headroom : ‖((hermiteFractionValue q : ℝ) : ℂ) * Grid.toC (Grid.aspect x) +
      Grid.toC (Grid.aspect a)‖ + 1 < (2 : ℝ)^w) :
    ‖Grid.meaning f w (walshGrainMulAdd q x a) -
      (((hermiteFractionValue q : ℝ) : ℂ) * Grid.meaning f w x + Grid.meaning f w a)‖ ≤
      2 / (2:ℝ)^f := by
  let p : WalshPackedMulAddInput := (q, Dusk.mark x, Dusk.mark a)
  let c : ℂ := ((hermiteFractionValue q : ℝ) : ℂ)
  let z := c * Grid.toC (Grid.aspect x) + Grid.toC (Grid.aspect a)
  have head : ‖z‖ + 1 < (2 : ℝ)^w := headroom
  have width : (ruler p.2.1.1).length = w+1 := by simp [p, Dusk.mark]
  have re : (intended (realArgs p) : ℝ) = z.re := by
    dsimp only [z, c]
    rw [← Grid.pullG x, ← Grid.pullG a]
    simp [p, intended, realArgs, Grid.toC, Grid.content, Complex.mul_re, Complex.mul_im]
  have im : (intended (imagArgs p) : ℝ) = z.im := by
    dsimp only [z, c]
    rw [← Grid.pullG x, ← Grid.pullG a]
    simp [p, intended, imagArgs, Grid.toC, Grid.content, Complex.mul_re, Complex.mul_im, mul_comm]
  have guardRe : |intended (realArgs p)| + 1 < (2:ℚ)^w := by
    exact_mod_cast (show |(intended (realArgs p) : ℝ)| + 1 < (2:ℝ)^w by
      rw [re]
      linarith only [Complex.abs_re_le_norm z, head])
  have guardIm : |intended (imagArgs p)| + 1 < (2:ℚ)^w := by
    exact_mod_cast (show |(intended (imagArgs p) : ℝ)| + 1 < (2:ℝ)^w by
      rw [im]
      linarith only [Complex.abs_im_le_norm z, head])
  obtain ⟨fitRe, errRe⟩ := component_guarded (realArgs p) width hd guardRe
  obtain ⟨fitIm, errIm⟩ := component_guarded (imagArgs p) width hd guardIm
  let cell := Grid.content (packedComponents p)
  let y : Dusk.Grain w := Grid.wrapMap w cell
  have hy : Grid.aspect y = cell := Grid.recovers cell ⟨fitRe, fitIm⟩
  have error : ‖Grid.toC cell - z‖ ≤ 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.sub_im, ← re, ← im]
    have er : |(Grid.whole (walshRationalMulAdd (realArgs p)) : ℝ) -
        (intended (realArgs p) : ℝ)| < 1 := by exact_mod_cast errRe
    have ei : |(Grid.whole (walshRationalMulAdd (imagArgs p)) : ℝ) -
        (intended (imagArgs p) : ℝ)| < 1 := by exact_mod_cast errIm
    simp [cell, Grid.toC, Grid.content, packedComponents]
    linarith only [er, ei]
  change ‖Grid.meaning f w y - (c * Grid.meaning f w x + Grid.meaning f w a)‖ ≤ _
  unfold Grid.meaning
  rw [hy, ← mul_div_assoc, ← add_div, ← sub_div, norm_div, norm_pow,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right error (by positivity)

theorem walshFixedPoint_headroom {k : ℕ} (v : ℂ) (hv : ‖v‖ ≤ (2:ℝ)^(24*k)) :
    ‖v‖ * (2 : ℝ)^FixedPoint.fractionBits k + 1 < (2 : ℝ)^FixedPoint.componentBits k := by
  unfold FixedPoint.fractionBits FixedPoint.componentBits
  calc
    _ ≤ (2:ℝ)^(24*k) * (2:ℝ)^(70*k+1) + 1 := by gcongr
    _ = (2:ℝ)^(94*k+1) + 1 := by rw [← pow_add, show 24*k+(70*k+1)=94*k+1 by omega]
    _ ≤ (2:ℝ)^(94*k+2) := by
      have one : (1:ℝ) ≤ 2^(94*k+1) := one_le_pow₀ (by norm_num)
      conv_rhs => rw [show 94*k+2=(94*k+1)+1 by omega, pow_succ]
      linarith
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Local error contract in the array format consumed by the dispatcher. -/
theorem walshFixedPointMulAdd_accuracy {k : ℕ} (q : HermiteFraction)
    (x a : FixedPoint.Record k) (hd : hermiteFractionValid q)
    (headroom : ‖((hermiteFractionValue q : ℝ) : ℂ) * FixedPoint.value k x +
      FixedPoint.value k a‖ * (2 : ℝ)^FixedPoint.fractionBits k + 1 <
      (2 : ℝ)^FixedPoint.componentBits k) :
    ‖FixedPoint.value k (walshGrainMulAdd q x a) -
      (((hermiteFractionValue q : ℝ) : ℂ) * FixedPoint.value k x + FixedPoint.value k a)‖ ≤
      1 / (2 : ℝ)^(70*k) := by
  let c : ℂ := ((hermiteFractionValue q : ℝ) : ℂ)
  let z := c * Grid.toC (Grid.aspect x) + Grid.toC (Grid.aspect a)
  have value : c * FixedPoint.value k x + FixedPoint.value k a =
      z / (2:ℂ)^FixedPoint.fractionBits k := by
    unfold FixedPoint.value Grid.meaning z
    rw [← mul_div_assoc, ← add_div]
  have head : ‖z‖ + 1 < (2 : ℝ)^FixedPoint.componentBits k := by
    change ‖c * FixedPoint.value k x + FixedPoint.value k a‖ * _ + 1 < _ at headroom
    rw [value, norm_div, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num,
      div_mul_cancel₀ _ (by positivity)] at headroom
    exact headroom
  refine (walshPackedMulAdd_accuracy (FixedPoint.fractionBits k) q x a hd head).trans ?_
  unfold FixedPoint.fractionBits
  rw [pow_succ]
  exact le_of_eq (by field_simp)

#print axioms walshPackedMulAdd_bounded
#print axioms walshGrainMulAdd_mark
#print axioms walshPackedMulAdd_accuracy
#print axioms walshFixedPoint_headroom
#print axioms walshFixedPointMulAdd_accuracy

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
