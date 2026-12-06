/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceComparisonRows

/-! The scaled comparison rows yield the reciprocal conics and regular
translation equations, without division by either comparison numerator. -/
namespace Quartic.SourceComparison
noncomputable section

/-- The two reciprocal charts linked by the fixed shift `(c,a*b)`. -/
structure ReciprocalEquations (a b c r g j k : SourceField) : Prop where
  first : j ^ 2 + sourceD * r ^ 4 = 1
  second : k ^ 2 + sourceD * g ^ 4 = 1
  num : (c + sourceD * r ^ 2) * g = a * j - b * r
  den : (c + sourceD * r ^ 2) * k = b * j - 2 * a * (c * r + b * g)

/-- Polynomial certificates from the scaled-biquadratic comparison section.
The exceptional cases `r=0` and `g=0` need no separate algebraic division. -/
private theorem reciprocal_of_unscaled {a b c r g j k : SourceField}
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD)
    (ht : c * (r ^ 2 + g ^ 2) + sourceD * r ^ 2 * g ^ 2 + 2 * b * r * g = 1)
    (hg : (c + sourceD * r ^ 2) * g + b * r = a * j)
    (he : a * k + b * g + (c + sourceD * g ^ 2) * r = 0) :
    ReciprocalEquations a b c r g j k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination (c + sourceD * r ^ 2) * ht -
      ((c + sourceD * r ^ 2) * g + b * r + a * j) * hg +
      r ^ 2 * hb + (sourceD * r ^ 4 - 1) * hc
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination (c + sourceD * g ^ 2) * ht +
      (a * k - b * g - (c + sourceD * g ^ 2) * r) * he +
      g ^ 2 * hb + (sourceD * g ^ 4 - 1) * hc
  · linear_combination hg
  · apply mul_left_cancel₀ ha
    linear_combination (c + sourceD * r ^ 2) * he - sourceD * r * ht + b * hg -
      r * hb + 2 * (c * r + b * g) * hc

/-- Decode the four scaled variables by dividing only by the already
nonzero square root `a` of the base abscissa. -/
theorem Equations.reciprocal {a b c v q w i k : SourceField}
    (e : Equations a b c v q w i k)
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD) :
    w = (v/a) * (q/a) ∧ ReciprocalEquations a b c (v/a) (q/a) (i/a) (k/a) := by
  set r := v / a
  set g := q / a
  set j := i / a
  set l := k / a
  have hr : a * r = v := mul_comm _ _ |>.trans ((div_mul_cancel₀ v ha))
  have hg : a * g = q := mul_comm _ _ |>.trans ((div_mul_cancel₀ q ha))
  have hj : a * j = i := mul_comm _ _ |>.trans ((div_mul_cancel₀ i ha))
  have hl : a * l = k := mul_comm _ _ |>.trans ((div_mul_cancel₀ k ha))
  have hcn : c ≠ 0 := hc ▸ pow_ne_zero 2 ha
  have hx := e.cross
  rw [← hr, ← hg] at hx
  have hw : w = r * g := by
    apply mul_left_cancel₀ hcn
    linear_combination -hx + (r * g) * hc
  have ht := e.conic
  rw [← hr, ← hg, hw] at ht
  have h₁ := e.left
  have h₂ := e.right
  rw [← hr, ← hg, ← hj, hw] at h₁
  rw [← hr, ← hg, ← hl, hw] at h₂
  refine ⟨hw, reciprocal_of_unscaled ha hc hb ?_ ?_ ?_⟩
  · linear_combination -ht - (r ^ 2 + g ^ 2) * hc
  · apply mul_left_cancel₀ ha
    linear_combination -h₁
  · apply mul_left_cancel₀ ha
    linear_combination h₂

/-- The stored alternate reciprocal square is the fourth power of the
normalized alternate coordinate, including when the alternate point is `O`. -/
theorem Equations.reciprocal_square {a b c v q w i k y : SourceField}
    (e : Equations a b c v q w i k) (ha : a ≠ 0) (hc : a ^ 2 = c)
    (hb : b ^ 2 = c ^ 2 - sourceD) (hy : c = sourceD * c * y + k ^ 2) :
    y = (q/a) ^ 4 := by
  have hn := (e.reciprocal ha hc hb).2.second
  have hk : a * (k / a) = k := mul_comm _ _ |>.trans ((div_mul_cancel₀ k ha))
  rw [← hk] at hy
  apply mul_left_cancel₀ (mul_ne_zero sourceD_ne_zero (hc ▸ pow_ne_zero 2 ha))
  linear_combination -hy - c * hn - (k/a) ^ 2 * hc

/-- This denominator remains nonzero also at the identity `r=0`. -/
theorem shift_denominator_ne_zero {a c r : SourceField} (ha : a ≠ 0) (hc : a ^ 2 = c) :
    c + sourceD * r ^ 2 ≠ 0 := by
  let F : SourceField →+* ℝ :=
    AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2) (by
      simp [sourceQuadraticPolynomial, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  have hD : (3 - sourceRho) ^ 2 = sourceD := by
    unfold sourceD
    linear_combination sourceRho_sq
  intro he
  have hz := congrArg F he
  rw [← hc, ← hD, map_add, map_mul, map_pow, map_pow, map_pow, map_zero] at hz
  nlinarith [sq_pos_of_ne_zero (show F a ≠ 0 from
    fun h => ha (F.injective (h.trans (map_zero F).symm))),
    mul_nonneg (sq_nonneg (F (3 - sourceRho))) (sq_nonneg (F r))]

private theorem unscaled_of_first {a b c r g j k : SourceField}
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD)
    (hfirst : j ^ 2 + sourceD * r ^ 4 = 1)
    (hnum : (c + sourceD * r ^ 2) * g = a * j - b * r)
    (hden : (c + sourceD * r ^ 2) * k = b * j - 2 * a * (c * r + b * g)) :
    (c * (r ^ 2 + g ^ 2) + sourceD * r ^ 2 * g ^ 2 + 2 * b * r * g = 1) ∧
    (a * k + b * g + (c + sourceD * g ^ 2) * r = 0) := by
  have hd : c + sourceD * r ^ 2 ≠ 0 := shift_denominator_ne_zero ha hc
  have ht : c * (r ^ 2 + g ^ 2) + sourceD * r ^ 2 * g ^ 2 + 2 * b * r * g = 1 := by
    apply mul_left_cancel₀ hd
    linear_combination a ^ 2 * hfirst +
      ((c + sourceD * r ^ 2) * g + b * r + a * j) * hnum -
      r ^ 2 * hb - (sourceD * r ^ 4 - 1) * hc
  have he : a * k + b * g + (c + sourceD * g ^ 2) * r = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination a * hden + sourceD * r * ht - b * hnum +
      r * hb - 2 * (c * r + b * g) * hc
  exact ⟨ht, he⟩

/-- The two relations used for the affine subtraction formulas. -/
theorem ReciprocalEquations.unscaled {a b c r g j k : SourceField}
    (e : ReciprocalEquations a b c r g j k)
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD) :
    (c * (r ^ 2 + g ^ 2) + sourceD * r ^ 2 * g ^ 2 + 2 * b * r * g = 1) ∧
    (a * k + b * g + (c + sourceD * g ^ 2) * r = 0) :=
  unscaled_of_first ha hc hb e.first e.num e.den

/-- Every first conic point extends to a comparison chart. In particular, the
second conic identity follows from the two regular translation fractions. -/
theorem exists_reciprocalEquations {a b c r j : SourceField}
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD)
    (hfirst : j ^ 2 + sourceD * r ^ 4 = 1) : ∃ g k, ReciprocalEquations a b c r g j k := by
  let d := c + sourceD * r ^ 2
  let g := (a * j - b * r) / d
  let k := (b * j - 2 * a * (c * r + b * g)) / d
  have hd : d ≠ 0 := shift_denominator_ne_zero ha hc
  have hn : d * g = a * j - b * r := (mul_comm d g).trans (div_mul_cancel₀ _ hd)
  have hk : d * k = b * j - 2 * a * (c * r + b * g) :=
    (mul_comm d k).trans (div_mul_cancel₀ _ hd)
  obtain ⟨ht, he⟩ := unscaled_of_first ha hc hb hfirst hn hk
  refine ⟨g, k, reciprocal_of_unscaled ha hc hb ht ?_ he⟩
  change (c + sourceD * r ^ 2) * g = a * j - b * r at hn
  linear_combination hn

/-- The alternate reciprocal square for the exact rows can be taken as `g⁴`. -/
theorem ReciprocalEquations.scaled_square {a b c r g j k : SourceField}
    (e : ReciprocalEquations a b c r g j k) (hc : a ^ 2 = c) :
    c = sourceD * c * g ^ 4 + (a * k) ^ 2 := by
  linear_combination -c * e.second - k ^ 2 * hc

/-- Scale reciprocal coordinates back to the exact biquadratic form. -/
theorem ReciprocalEquations.scaled {a b c r g j k : SourceField}
    (e : ReciprocalEquations a b c r g j k)
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD) :
    Equations a b c (a*r) (a*g) (r*g) (a*j) (a*k) := by
  obtain ⟨ht, he⟩ := e.unscaled ha hc hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -a * e.num
  · linear_combination a * he
  · linear_combination (r * g) * hc
  · linear_combination -ht - (r ^ 2 + g ^ 2) * hc

private theorem norm_D : Algebra.norm ℚ sourceD = 49 := by
  let s := 3 - sourceRho
  have hs : s ^ 2 = sourceD := by
    dsimp [s, sourceD]
    linear_combination sourceRho_sq
  have ht : Algebra.trace ℚ SourceField s = 6 := by
    dsimp [s]
    change Algebra.trace ℚ SourceField (algebraMap ℚ SourceField 3 - sourceRho) = 6
    rw [map_sub, Algebra.trace_algebraMap, sourceTrace_rho,
      sourceFieldPowerBasis.finrank, sourceFieldPowerBasis_dim]
    norm_num
  have hchar := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ s
  rw [ht, Algebra.smul_def] at hchar
  have he : algebraMap ℚ SourceField (Algebra.norm ℚ s) = algebraMap ℚ SourceField 7 := by
    simp only [map_ofNat] at hchar ⊢
    dsimp [s] at hchar
    linear_combination hchar - sourceRho_sq
  rw [← hs, map_pow, (algebraMap ℚ SourceField).injective he]
  norm_num

/-- The reciprocal-conic ordinate cannot vanish, by the rational norm.
In particular there is no division-by-zero branch for a direct ratio. -/
theorem conic_denominator_ne_zero {r j : SourceField} (h : j ^ 2 + sourceD * r ^ 4 = 1) :
    j ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide), zero_add] at h
  have hn := congrArg (Algebra.norm ℚ) h
  rw [map_mul, norm_D, map_pow, map_one] at hn
  let n := Algebra.norm ℚ r
  change 49 * n ^ 4 = 1 at hn
  have hp : 7 * n ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg n]
  have hh : (7 * n ^ 2 - 1) * (7 * n ^ 2 + 1) = 0 := by linear_combination hn
  have hf := (mul_eq_zero.mp hh).resolve_right hp
  have hsq : IsSquare (7 : ℚ) := ⟨7 * n, by linear_combination -7 * hf⟩
  exact (show Nat.Prime 7 by decide).not_isSquare (Rat.isSquare_natCast_iff.mp hsq)

/-- Both denominators are nonzero using the checked base-chart guards. -/
theorem Equations.denominators_ne_zero {a b c v q w i k : SourceField}
    (e : Equations a b c v q w i k)
    (ha : a ≠ 0) (hc : a ^ 2 = c) (hb : b ^ 2 = c ^ 2 - sourceD) : i ≠ 0 ∧ k ≠ 0 := by
  have h := (e.reciprocal ha hc hb).2
  exact ⟨fun hz => conic_denominator_ne_zero h.first (by rw [hz, zero_div]),
    fun hz => conic_denominator_ne_zero h.second (by rw [hz, zero_div])⟩

/-- All four contact comparisons decode uniformly from solutions of the
old source rows. This includes zero numerators but excludes zero denominators. -/
theorem reciprocal_of_oldRows (c : ℚ) (x : Fin 258 → ℚ) (hs : OldRows c x) (k : Fin 4) :
    let p := sourceBasicChart x k
    ReciprocalEquations p.H p.J p.X (V x k / p.H) (Q x k / p.H) (I x k / p.H) (K x k / p.H) ∧
    I x k ≠ 0 ∧ K x k ≠ 0 ∧
    fSquare x k = (Q x k / p.H) ^ 4 ∧
    L x k = V x k / I x k * sourceRefS x ∧ LP x k = Q x k / K x k * sourceRefT x := by
  dsimp only
  have hr := (oldRows_iff_indexed c x).mp hs
  have hp := sourceBasicChart_valid c x hs k
  have he := (chart_rows_iff c x k).mp (fun j => hr (chartRow k j))
  have hf := (fSquare_rows_iff c x k).mp (fun j => hr (fSquareRow k j))
  have hn := he.denominators_ne_zero hp.h_ne_zero hp.h_sq hp.j_sq
  have hl := (ratio_rows_iff c x k hn.1 hn.2).mp
    ⟨fun j => hr (primaryRow k j), fun j => hr (alternateRow k j)⟩
  exact ⟨(he.reciprocal hp.h_ne_zero hp.h_sq hp.j_sq).2, hn.1, hn.2,
    he.reciprocal_square hp.h_ne_zero hp.h_sq hp.j_sq hf, hl.1, hl.2⟩

end
end Quartic.SourceComparison
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
