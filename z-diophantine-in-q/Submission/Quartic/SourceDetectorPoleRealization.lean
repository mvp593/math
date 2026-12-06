/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Realization of the detector preparation rows

`Quartic.Detector.physicalPole_preparation_of_oldRows` reads the two
zero-preparation equations of the source, at the physical detector pole
`𝔟 = physicalPole x i`, out of the five detector preparation rows

* rows `83–87` (gauge `0`, coordinates `34 35 149 36 148 37 150`),
* rows `96–100` (gauge `1`, coordinates `38 39 162 40 161 41 163`),
* rows `199–203` (gauge `2`, coordinates `217 218 232 219 231 220 233`).

This file proves the converse *realization* direction, and combines the two
into a row-level replacement theorem.  Nothing here assumes `OldRows`: the only
inputs are the five row equations themselves and the two trace-normalization
identities `u ^ 2 = traceScale x i` (`x 142 ^ 2 = x 143`, `x 155 ^ 2 = x 156`
respectively the trivial gauge `2` normalization `u = 1`) together with the
nonvanishing of the trace data.

## The generic block

Write `u` for the inverse trace weight, `C` for the stored pole numerator and
`b = C / u ^ 2 = physicalPole x i` for the physical pole.  The five rows are,
in these variables (`17 ≤` placeholders suppressed),

* (row 1) `P * P = u ^ 2 * P₂`,
* (row 2) `289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0`,
* (row 3) `17 * E * u ^ 2 - E * C - 17 * s * v = 0`,
* (row 4) `Q * Q = Q₂`,
* (row 5) `s * s + 34 * s * v - 17 * C * Q₂ - 867 * v * v = 0`.

Their solutions are exactly the realized preparation data: with `w = b / u`
the extraction of `physicalPole_preparation_of_oldRows` is

`e = E / 17`, `p₀ = b * P`, `q = b * w * s * Q`, `s' = w * s`.

The realization proved below is the explicit inverse assignment

`E = 17 * e`, `P = p₀ / b`, `P₂ = 17 * (1 - e) * (1 + 3 * e) / C`,
`s = s' * u / b`, `v = e * (17 - b) * u * b / s'`, `Q = q / (b * s')`,
`Q₂ = Q * Q`.

It is homogeneous in the trace scale `u` (the rows and the pole are unchanged
by `u ↦ u`, `C ↦ b u ^ 2`, so the only `u`-dependence sits in `s` and `v`), and
each gauge reads it with its own `u`: `x 142` at gauge `0`, `x 155` at gauge
`1`, and `u = 1` at the third gauge whose rows carry no trace factor.

## What is proved

* `preparationRows_prepared`: the five rows force prepared coordinates at the
  pole (the `OldRows`-free form of
  `physicalPole_preparation_of_oldRows`);
* `exists_preparationRows_of_prepared`: the explicit realization, including
  the four round-trip identities `E = 17 e`, `b * P = p₀`, `w * s = s'`,
  `b * w * s * Q = q`, so the realization inverts the extraction exactly;
* `exists_preparationRows_of_prepared_pos`: the same for every prepared datum
  with `0 < b`; there a vanishing `s'` forces `q = 0` and `h₀ = 0`, which gives
  `e = 0` unless `b = 17`, and both cases are closed by an explicit
  `s = v = Q = Q₂ = 0` assignment;
* the generic realization interface: `PreparationBlock` collects the five rows
  in block variables, `prepFill` overwrites exactly the seven slots of one gauge,
  `prepared_of_preparationBlock` extracts the prepared data back;
* the three gauge forms, for each `X ∈ {Zero, One, Two}`:
  `preparationBlock_gaugeX_of_block` (rows from a block solution plus the four
  round-trip identities), `preparationBlock_gaugeX` (rows from any prepared
  datum with `0 < b`), `preparationBlock_gaugeX_of_ne` (the same
  without a range restriction when `s' ≠ 0`),
  `prepared_of_detectorPreparation_gaugeX` (prepared data from the five rows
  alone, needing only `b ≠ 0`) and the row-level replacement
  `detectorPreparation_iff_gaugeX` (in the source range).

## Residual

The single hypothesis of the replacement statements is `0 < b`.  Positivity is
needed: the branch `s' = 0` with `q ≠ 0` is *not* in the image of the extraction
map (`s' = w * s = 0` forces `q = b * w * s * Q = 0`), but for `b < 0` the second
preparation equation at `s' = 0`, namely `17 b q ^ 2 = -3 * (17 b * h₀) ^ 2` with
`h₀ = e (17 b - b ^ 2)`, does have solutions with `q ≠ 0`.  For `b > 0` the same
equation forces `q = 0` and `h₀ = 0`; if `b ≠ 17` this gives `e = 0` and the
degenerate block applies, while at `b = 17` the assignment
`s = v = Q = Q₂ = 0`, `P₂ = (p₀ / b) ^ 2 / u ^ 2` closes the rows for every `e`.
Hence `detectorPreparation_iff_gaugeX` needs only `0 < physicalPole x i`, and
the forward direction alone (`prepared_of_detectorPreparation_gaugeX`) needs
only `physicalPole x i ≠ 0`.  Nothing in either direction is conditional on
`OldRows`.
-/

namespace Quartic.Detector

noncomputable section

/-! ### The generic block -/

/-- The five detector preparation rows in block variables force prepared
coordinates at the pole `b = C / u ^ 2`.  This is the `OldRows`-free form of
`Quartic.Detector.physicalPole_preparation_of_oldRows`: only the rows and the
trace normalization `C = b * u ^ 2` are used. -/
theorem preparationRows_prepared (b u C E s v P P₂ Q Q₂ : ℚ)
    (hu : u ≠ 0) (hC : C = b * u ^ 2)
    (h₁ : P * P = u ^ 2 * P₂) (h₂ : 289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0)
    (h₃ : 17 * E * u ^ 2 - E * C - 17 * s * v = 0) (h₄ : Q * Q = Q₂)
    (h₅ : s * s + 34 * s * v - 17 * C * Q₂ - 867 * v * v = 0) :
    ∃ e p₀ q s', sourceZeroPreparationEquations b e p₀ q s' := by
  let w := b / u
  have hw : w * u = b := div_mul_cancel₀ b hu
  refine ⟨E/17, b*P, b*w*s*Q, w*s, ?_⟩
  dsimp only [sourceZeroPreparationEquations]
  have hf' : C*P₂ = 17*(1-E/17)*(1+3*(E/17)) := by linear_combination -h₂/17
  have hBh : (17*b)*(E/17*(17*b-b^2)) = w^2*(17*s*v) := by
    calc
      _ = E*b^2*(17-b) := by ring
      _ = E*(w*u)^2*(17-b) := by rw [hw]
      _ = w^2*(17*E*u^2-E*C) := by rw [hC]; ring
      _ = _ := by linear_combination w^2*h₃
  constructor
  · calc
      (b*P)^2 = b*(C*P₂) := by rw [hC, mul_pow, pow_two P, h₁]; ring
      _ = _ := by rw [hf']; ring
  · rw [show 3 * (17*b) * (E/17*(17*b-b^2)) = 3 * ((17*b)*(E/17*(17*b-b^2))) by ring, hBh]
    calc
      _ = w^4*s^2*(17*C*Q^2) := by rw [hC, ← hw]; ring
      _ = (w*s)^2 * w^2 * ((s-17*v)*(s+51*v)) := by
        rw [pow_two Q, h₄]
        linear_combination -(w^4*s^2)*h₅
      _ = _ := by ring

/-- The two zero-preparation equations in their raw expanded form. -/
theorem sourceZeroPreparationEquations_raw (b e p₀ q s : ℚ) :
    sourceZeroPreparationEquations b e p₀ q s ↔
      p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
        17 * b * q ^ 2 =
          (s ^ 2 - 17 * b * (e * (17 * b - b ^ 2))) *
            (s ^ 2 + 3 * (17 * b) * (e * (17 * b - b ^ 2))) := by
  dsimp only [sourceZeroPreparationEquations]
  exact Iff.rfl

/-- The explicit realization of the five detector preparation rows from prepared
coordinates at the pole `b = C / u ^ 2`, together with the four round-trip
identities that invert the extraction of
`Quartic.Detector.preparationRows_prepared`. -/
theorem exists_preparationRows_of_prepared (b u C e p₀ q s : ℚ)
    (hu : u ≠ 0) (hC : C = b * u ^ 2) (hb : b ≠ 0) (hs : s ≠ 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ∃ E σ v P P₂ Q Q₂ : ℚ,
      P * P = u ^ 2 * P₂ ∧ 289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0 ∧
      17 * E * u ^ 2 - E * C - 17 * σ * v = 0 ∧ Q * Q = Q₂ ∧
      σ * σ + 34 * σ * v - 17 * C * Q₂ - 867 * v * v = 0 ∧
      E = 17 * e ∧ b * P = p₀ ∧ (b / u) * σ = s ∧ b * ((b / u) * σ) * Q = q := by
  have hCne : C ≠ 0 := by
    rw [hC]
    exact mul_ne_zero hb (pow_ne_zero 2 hu)
  obtain ⟨hconic, hsecond⟩ := (sourceZeroPreparationEquations_raw b e p₀ q s).mp hprep
  refine ⟨17 * e, s * u / b, e * (17 - b) * u * b / s, p₀ / b,
    17 * (1 - e) * (1 + 3 * e) / C, q / (b * s), q / (b * s) * (q / (b * s)),
    ?_, ?_, ?_, ?_, ?_, by ring, ?_, ?_, ?_⟩
  · field_simp
    linear_combination C * hconic + (17 * b * (1 - e) * (1 + 3 * e)) * hC
  · have hsplit : 17 * C * (17 * (1 - e) * (1 + 3 * e) / C) = 17 * (17 * (1 - e) * (1 + 3 * e)) := by
      field_simp
    rw [hsplit]
    ring
  · field_simp
    linear_combination (-(17 * e)) * hC
  · ring
  · have hscaled : s ^ 4 + 34 * e * (17 - b) * b ^ 2 * s ^ 2 -
        867 * e ^ 2 * (17 - b) ^ 2 * b ^ 4 - 17 * b * q ^ 2 = 0 := by
      linear_combination -hsecond
    have hT : (s * b) ^ 2 * (s * u / b * (s * u / b) + 34 * (s * u / b) * (e * (17 - b) * u * b / s) -
        17 * C * (q / (b * s) * (q / (b * s))) -
        867 * (e * (17 - b) * u * b / s) * (e * (17 - b) * u * b / s)) =
        u ^ 2 * (s ^ 4 + 34 * e * (17 - b) * b ^ 2 * s ^ 2 -
        867 * e ^ 2 * (17 - b) ^ 2 * b ^ 4 - 17 * b * q ^ 2) := by
      rw [hC]
      field_simp
      ring
    have hfin : (s * b) ^ 2 * (s * u / b * (s * u / b) + 34 * (s * u / b) * (e * (17 - b) * u * b / s) -
        17 * C * (q / (b * s) * (q / (b * s))) -
        867 * (e * (17 - b) * u * b / s) * (e * (17 - b) * u * b / s)) = 0 := by
      rw [hT, hscaled, mul_zero]
    rcases mul_eq_zero.mp hfin with h | h
    · exact absurd h (pow_ne_zero 2 (mul_ne_zero hs hb))
    · exact h
  · exact mul_div_cancel₀ _ hb
  · field_simp
  · rw [show (b / u) * (s * u / b) = s by field_simp]
    exact mul_div_cancel₀ _ (mul_ne_zero hb hs)

/-- The degenerate branch `s' = 0` of the realization.  Here the preparation
data force `q = 0`, and the raw block with `σ = v = Q = Q₂ = 0` closes all five
rows. -/
theorem exists_preparationRows_of_prepared_zero (b u C e p₀ q : ℚ)
    (hu : u ≠ 0) (hC : C = b * u ^ 2) (hb : b ≠ 0) (he : e = 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q 0) :
    ∃ E σ v P P₂ Q Q₂ : ℚ,
      P * P = u ^ 2 * P₂ ∧ 289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0 ∧
      17 * E * u ^ 2 - E * C - 17 * σ * v = 0 ∧ Q * Q = Q₂ ∧
      σ * σ + 34 * σ * v - 17 * C * Q₂ - 867 * v * v = 0 ∧
      E = 17 * e ∧ b * P = p₀ ∧ (b / u) * σ = 0 ∧ b * ((b / u) * σ) * Q = q := by
  have hCne : C ≠ 0 := by
    rw [hC]
    exact mul_ne_zero hb (pow_ne_zero 2 hu)
  obtain ⟨hconic, hsecond⟩ := (sourceZeroPreparationEquations_raw b e p₀ q 0).mp hprep
  subst he
  have hq : q = 0 := by
    have h : 17 * b * q ^ 2 = 0 := by simpa using hsecond
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (mul_ne_zero (by norm_num) hb)
    · exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h'
  subst hq
  refine ⟨0, 0, 0, p₀ / b, 17 / C, 0, 0, ?_, ?_, by ring, by ring, by ring, by ring, ?_,
    by ring, by ring⟩
  · have hpu : p₀ ^ 2 = 17 * b := by linear_combination hconic
    field_simp
    rw [hpu, hC]
    field_simp
  · field_simp
    ring
  · exact mul_div_cancel₀ _ hb

/-- Realization of the five detector preparation rows from any prepared datum
with `0 < b`.  Positivity of `b` forces the branch `s' = 0` to have `q = 0` and
`h₀ = e (17 b - b ^ 2) = 0`; when `b ≠ 17` this makes `e = 0` and the
degenerate block applies, and when `b = 17` the assignment
`s = v = Q = Q₂ = 0`, `P₂ = (p₀ / b) ^ 2 / u ^ 2` closes the rows for every
`e`. -/
theorem exists_preparationRows_of_prepared_pos (b u C e p₀ q s : ℚ)
    (hu : u ≠ 0) (hC : C = b * u ^ 2) (hb : b ≠ 0) (hb0 : 0 < b)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ∃ E σ v P P₂ Q Q₂ : ℚ,
      P * P = u ^ 2 * P₂ ∧ 289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0 ∧
      17 * E * u ^ 2 - E * C - 17 * σ * v = 0 ∧ Q * Q = Q₂ ∧
      σ * σ + 34 * σ * v - 17 * C * Q₂ - 867 * v * v = 0 ∧
      E = 17 * e ∧ b * P = p₀ ∧ (b / u) * σ = s ∧ b * ((b / u) * σ) * Q = q := by
  rcases eq_or_ne s 0 with hs | hs
  · subst hs
    obtain ⟨hconic, hsecond⟩ := (sourceZeroPreparationEquations_raw b e p₀ q 0).mp hprep
    have h1 : 17 * b * q ^ 2 = -3 * (17 * b * (e * (17 * b - b ^ 2))) ^ 2 := by
      linear_combination hsecond
    have hsq : (17 * b * (e * (17 * b - b ^ 2))) ^ 2 = 0 := by
      nlinarith [h1, sq_nonneg q, sq_nonneg (17 * b * (e * (17 * b - b ^ 2)))]
    have hA : 17 * b * (e * (17 * b - b ^ 2)) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    have hq : q = 0 := by
      have hz : 17 * b * q ^ 2 = 0 := by rw [h1, hsq]; ring
      rcases mul_eq_zero.mp hz with h' | h'
      · exact absurd h' (mul_ne_zero (by norm_num) hb)
      · exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h'
    rcases eq_or_ne b 17 with hb17 | hb17
    · -- `b = 17`: the rows close with `s = v = Q = Q₂ = 0` for every `e`.
      subst hb17
      have hC17 : C = 17 * u ^ 2 := hC
      have hpu : p₀ ^ 2 = 289 * ((1 : ℚ) - e) * (1 + 3 * e) := by
        linear_combination hconic
      refine ⟨17 * e, 0, 0, p₀ / 17, (p₀ / 17) ^ 2 / u ^ 2, 0, 0, ?_, ?_, ?_, ?_, ?_,
        by ring, ?_, by ring, ?_⟩
      · field_simp
      · have hp2 : 17 * (17 * u ^ 2) * ((p₀ / 17) ^ 2 / u ^ 2) = p₀ ^ 2 := by
          field_simp
        rw [hC17, hp2, hpu]
        ring
      · rw [hC17]
        ring
      · ring
      · rw [hC17]
        ring
      · field_simp
      · rw [hq]
        ring
    · -- `b ≠ 17`: the vanishing `h₀ = e (17 b - b ^ 2)` forces `e = 0`.
      have he : e = 0 := by
        have hb17' : 17 * b - b ^ 2 ≠ 0 := by
          have hfac : 17 * b - b ^ 2 = b * (17 - b) := by ring
          rw [hfac]
          exact mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm hb17))
        rcases mul_eq_zero.mp hA with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hb)
        exact (mul_eq_zero.mp h).resolve_right hb17'
      subst he
      exact exists_preparationRows_of_prepared_zero b u C 0 p₀ q hu hC hb rfl hprep
  · exact exists_preparationRows_of_prepared b u C e p₀ q s hu hC hb hs hprep

/-! ### The three gauges -/

/-- The seven coordinates carrying the preparation block of gauge `i`, in
`E, s, v, P, P₂, Q, Q₂` order. -/
def prepCoord (s : Fin 3 × Fin 7) : Fin 258 :=
  (![![34, 35, 149, 36, 148, 37, 150], ![38, 39, 162, 40, 161, 41, 163],
    ![217, 218, 232, 219, 231, 220, 233]] : Fin 3 → Fin 7 → Fin 258) s.1 s.2

/-- Distinct block slots occupy distinct coordinates. -/
theorem prepCoord_injective {s t : Fin 3 × Fin 7} (h : prepCoord s = prepCoord t) : s = t := by
  revert s t
  decide +kernel

/-- Overwrite the preparation block of gauge `i`; every other coordinate is
inherited from `x`. -/
def prepFill (x : Fin 258 → ℚ) (i : Fin 3) (vals : Fin 7 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 7, prepCoord (i, k) = j then vals (Classical.choose h) else x j

theorem prepFill_coord (x : Fin 258 → ℚ) (i : Fin 3) (vals : Fin 7 → ℚ) (k : Fin 7) :
    prepFill x i vals (prepCoord (i, k)) = vals k := by
  unfold prepFill
  have h : ∃ k' : Fin 7, prepCoord (i, k') = prepCoord (i, k) := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := by
    have := prepCoord_injective (Classical.choose_spec h)
    simpa using congrArg Prod.snd this
  rw [hk]

theorem prepFill_off (x : Fin 258 → ℚ) (i : Fin 3) (vals : Fin 7 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 7, prepCoord (i, k) ≠ j) : prepFill x i vals j = x j := by
  unfold prepFill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-- The five detector preparation rows in the block variables `u, C` of a
gauge: `u` is the inverse trace weight and `C` the stored pole numerator. -/
def PreparationBlock (u C E s v P P₂ Q Q₂ : ℚ) : Prop :=
  P * P = u ^ 2 * P₂ ∧ 289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0 ∧
    17 * E * u ^ 2 - E * C - 17 * s * v = 0 ∧ Q * Q = Q₂ ∧
      s * s + 34 * s * v - 17 * C * Q₂ - 867 * v * v = 0

/-- Extraction at any gauge: the block rows pin down prepared coordinates at
the physical pole. -/
theorem prepared_of_preparationBlock (x : Fin 258 → ℚ) (i : Fin 3) (u C E s v P P₂ Q Q₂ : ℚ)
    (hn : physicalPole x i = C / u ^ 2) (hu : u ≠ 0)
    (hblock : PreparationBlock u C E s v P P₂ Q Q₂) :
    ∃ e p₀ q s', sourceZeroPreparationEquations (physicalPole x i) e p₀ q s' := by
  have hC : C = physicalPole x i * u ^ 2 := by rw [hn]; field_simp
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hblock
  exact preparationRows_prepared (physicalPole x i) u C E s v P P₂ Q Q₂ hu hC h₁ h₂ h₃ h₄ h₅

/-- **Gauge `0`**, block to rows: any solution of the block equations at
gauge `0` extends to the five raw preparation rows, changing only the seven
coordinates of that gauge. -/
theorem preparationBlock_gaugeZero_of_block (x : Fin 258 → ℚ) (h143 : x 143 = x 142 ^ 2)
    {e p₀ q s E σ v P P₂ Q Q₂ : ℚ}
    (hblock : PreparationBlock (x 142) (x 147) E σ v P P₂ Q Q₂)
    (hE : E = 17 * e) (hP : physicalPole x 0 * P = p₀)
    (hσ : (physicalPole x 0 / x 142) * σ = s)
    (hQ : physicalPole x 0 * ((physicalPole x 0 / x 142) * σ) * Q = q) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (0, k) ≠ j) → y j = x j) ∧
      y 36 * y 36 - y 143 * y 148 = 0 ∧
      289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0 ∧
      17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0 ∧
      y 37 * y 37 - y 150 = 0 ∧
      y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0 ∧
      y 34 = 17 * e ∧ physicalPole x 0 * y 36 = p₀ ∧
      (physicalPole x 0 / x 142) * y 35 = s ∧
      physicalPole x 0 * ((physicalPole x 0 / x 142) * y 35) * y 37 = q := by
  have hyE : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 34 = E := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 0
  have hyS : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 35 = σ := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 1
  have hyV : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 149 = v := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 2
  have hyP : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 36 = P := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 3
  have hyP₂ : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 148 = P₂ := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 4
  have hyQ : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 37 = Q := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 5
  have hyQ₂ : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 150 = Q₂ := by
    simpa [prepCoord] using prepFill_coord x 0 ![E, σ, v, P, P₂, Q, Q₂] 6
  have hy143 : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 143 = x 143 :=
    prepFill_off x 0 _ (by decide +kernel)
  have hy147 : prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂] 147 = x 147 :=
    prepFill_off x 0 _ (by decide +kernel)
  refine ⟨prepFill x 0 ![E, σ, v, P, P₂, Q, Q₂], fun j hj => prepFill_off x 0 _ hj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyP, hyP₂, hy143, h143]
    linear_combination hblock.1
  · rw [hyE, hyP₂, hy147]
    exact hblock.2.1
  · rw [hyE, hyS, hyV, hy143, h143, hy147]
    exact hblock.2.2.1
  · rw [hyQ, hyQ₂]
    linear_combination hblock.2.2.2.1
  · rw [hyS, hyV, hyQ₂, hy147]
    exact hblock.2.2.2.2
  · rw [hyE]
    exact hE
  · rw [hyP]
    exact hP
  · rw [hyS]
    exact hσ
  · rw [hyS, hyQ]
    exact hQ
/-- **Gauge `0`.**  Every prepared datum at the positive physical pole is realized by the five raw preparation rows at gauge `0`,
filling only the seven coordinates of that gauge. -/
theorem preparationBlock_gaugeZero (x : Fin 258 → ℚ) (h143 : x 143 = x 142 ^ 2) (hb0 : 0 < physicalPole x 0)
    {e p₀ q s : ℚ}
    (hprep : sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (0, k) ≠ j) → y j = x j) ∧
      y 36 * y 36 - y 143 * y 148 = 0 ∧
      289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0 ∧
      17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0 ∧
      y 37 * y 37 - y 150 = 0 ∧
      y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0 ∧
      y 34 = 17 * e ∧ physicalPole x 0 * y 36 = p₀ ∧
      (physicalPole x 0 / x 142) * y 35 = s ∧
      physicalPole x 0 * ((physicalPole x 0 / x 142) * y 35) * y 37 = q := by
  have hNn : x 143 ≠ 0 := by
    intro hz
    have hz0 : physicalPole x 0 = 0 := by
      change x 143 * x 147 / x 143 ^ 2 = 0
      rw [hz]
      simp
    linarith
  have hu : x 142 ≠ 0 := fun hz => hNn (by rw [h143, hz]; ring)
  have hn : physicalPole x 0 = x 147 / x 142 ^ 2 := by
    have h : x 142 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 143 * x 147 / x 143 ^ 2 = _
    rw [h143]
    field_simp
  have hC : x 147 = physicalPole x 0 * x 142 ^ 2 := by
    rw [hn]
    field_simp
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared_pos (physicalPole x 0) (x 142) (x 147) e p₀ q s hu hC
      (ne_of_gt hb0) hb0 hprep
  exact preparationBlock_gaugeZero_of_block x h143 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `0`**, non-degenerate form: when the prepared data has nonvanishing
`s'`, no range restriction on the pole is needed. -/
theorem preparationBlock_gaugeZero_of_ne (x : Fin 258 → ℚ) (h143 : x 143 = x 142 ^ 2) (hb : physicalPole x 0 ≠ 0)
    {e p₀ q s : ℚ} (hs : s ≠ 0)
    (hprep : sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (0, k) ≠ j) → y j = x j) ∧
      y 36 * y 36 - y 143 * y 148 = 0 ∧
      289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0 ∧
      17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0 ∧
      y 37 * y 37 - y 150 = 0 ∧
      y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0 ∧
      y 34 = 17 * e ∧ physicalPole x 0 * y 36 = p₀ ∧
      (physicalPole x 0 / x 142) * y 35 = s ∧
      physicalPole x 0 * ((physicalPole x 0 / x 142) * y 35) * y 37 = q := by
  have hNn : x 143 ≠ 0 := by
    intro hz
    exact hb (by
      change x 143 * x 147 / x 143 ^ 2 = 0
      rw [hz]
      simp)
  have hu : x 142 ≠ 0 := fun hz => hNn (by rw [h143, hz]; ring)
  have hn : physicalPole x 0 = x 147 / x 142 ^ 2 := by
    have h : x 142 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 143 * x 147 / x 143 ^ 2 = _
    rw [h143]
    field_simp
  have hC : x 147 = physicalPole x 0 * x 142 ^ 2 := by
    rw [hn]
    field_simp
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared (physicalPole x 0) (x 142) (x 147) e p₀ q s hu hC hb hs hprep
  exact preparationBlock_gaugeZero_of_block x h143 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `0`**, rows to prepared coordinates: without assuming `OldRows`,
the five raw preparation rows of gauge `0` produce source zero-preparation
data at the physical pole; only a nonvanishing pole is needed. -/
theorem prepared_of_detectorPreparation_gaugeZero (x : Fin 258 → ℚ) (h143 : x 143 = x 142 ^ 2)
    (hb : physicalPole x 0 ≠ 0) {y : Fin 258 → ℚ}
    (hagree : ∀ j, (∀ k : Fin 7, prepCoord (0, k) ≠ j) → y j = x j)
    (r₁ : y 36 * y 36 - y 143 * y 148 = 0) (r₂ : 289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0) (r₃ : 17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0) (r₄ : y 37 * y 37 - y 150 = 0) (r₅ : y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0) :
    ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s := by
  have hNn : x 143 ≠ 0 := by
    intro hz
    exact hb (by
      change x 143 * x 147 / x 143 ^ 2 = 0
      rw [hz]
      simp)
  have hu : x 142 ≠ 0 := fun hz => hNn (by rw [h143, hz]; ring)
  have hn : physicalPole x 0 = x 147 / x 142 ^ 2 := by
    have h : x 142 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 143 * x 147 / x 143 ^ 2 = _
    rw [h143]
    field_simp
  have hC : x 147 = physicalPole x 0 * x 142 ^ 2 := by
    rw [hn]
    field_simp
  have hy143 : y 143 = x 143 := hagree 143 (by decide +kernel)
  have hy147 : y 147 = x 147 := hagree 147 (by decide +kernel)
  have e1 : y 143 = x 142 ^ 2 := by rw [hy143, h143]
  refine prepared_of_preparationBlock x 0 (x 142) (x 147) (y 34) (y 35) (y 149) (y 36) (y 148) (y 37) (y 150) hn hu ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1] at r₁
    linear_combination r₁
  · rw [hy147] at r₂
    exact r₂
  · rw [e1, hy147] at r₃
    exact r₃
  · linear_combination r₄
  · rw [hy147] at r₅
    exact r₅

/-- **Gauge `0`**, row-level replacement: the five raw preparation rows of
gauge `0` are equivalent to the source zero-preparation equations at the
physical pole. -/
theorem detectorPreparation_iff_gaugeZero (x : Fin 258 → ℚ) (h143 : x 143 = x 142 ^ 2)
    (hb0 : 0 < physicalPole x 0) :
    (∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (0, k) ≠ j) → y j = x j) ∧
      y 36 * y 36 - y 143 * y 148 = 0 ∧
      289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0 ∧
      17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0 ∧
      y 37 * y 37 - y 150 = 0 ∧
      y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0) ↔
      ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s := by
  constructor
  · rintro ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩
    exact prepared_of_detectorPreparation_gaugeZero x h143 (ne_of_gt hb0) hagree
      r₁ r₂ r₃ r₄ r₅
  · rintro ⟨e, p₀, q, s, hprep⟩
    obtain ⟨y, hagree, r₁, r₂, r₃, r₄, r₅, -, -, -, -⟩ :=
      preparationBlock_gaugeZero x h143 hb0 hprep
    exact ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩

/-- **Gauge `1`**, block to rows: any solution of the block equations at
gauge `1` extends to the five raw preparation rows, changing only the seven
coordinates of that gauge. -/
theorem preparationBlock_gaugeOne_of_block (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2)
    {e p₀ q s E σ v P P₂ Q Q₂ : ℚ}
    (hblock : PreparationBlock (x 155) (x 160) E σ v P P₂ Q Q₂)
    (hE : E = 17 * e) (hP : physicalPole x 1 * P = p₀)
    (hσ : (physicalPole x 1 / x 155) * σ = s)
    (hQ : physicalPole x 1 * ((physicalPole x 1 / x 155) * σ) * Q = q) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (1, k) ≠ j) → y j = x j) ∧
      y 40 * y 40 - y 156 * y 161 = 0 ∧
      289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0 ∧
      17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0 ∧
      y 41 * y 41 - y 163 = 0 ∧
      y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0 ∧
      y 38 = 17 * e ∧ physicalPole x 1 * y 40 = p₀ ∧
      (physicalPole x 1 / x 155) * y 39 = s ∧
      physicalPole x 1 * ((physicalPole x 1 / x 155) * y 39) * y 41 = q := by
  have hyE : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 38 = E := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 0
  have hyS : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 39 = σ := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 1
  have hyV : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 162 = v := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 2
  have hyP : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 40 = P := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 3
  have hyP₂ : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 161 = P₂ := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 4
  have hyQ : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 41 = Q := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 5
  have hyQ₂ : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 163 = Q₂ := by
    simpa [prepCoord] using prepFill_coord x 1 ![E, σ, v, P, P₂, Q, Q₂] 6
  have hy156 : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 156 = x 156 :=
    prepFill_off x 1 _ (by decide +kernel)
  have hy160 : prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂] 160 = x 160 :=
    prepFill_off x 1 _ (by decide +kernel)
  refine ⟨prepFill x 1 ![E, σ, v, P, P₂, Q, Q₂], fun j hj => prepFill_off x 1 _ hj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyP, hyP₂, hy156, h156]
    linear_combination hblock.1
  · rw [hyE, hyP₂, hy160]
    exact hblock.2.1
  · rw [hyE, hyS, hyV, hy156, h156, hy160]
    exact hblock.2.2.1
  · rw [hyQ, hyQ₂]
    linear_combination hblock.2.2.2.1
  · rw [hyS, hyV, hyQ₂, hy160]
    exact hblock.2.2.2.2
  · rw [hyE]
    exact hE
  · rw [hyP]
    exact hP
  · rw [hyS]
    exact hσ
  · rw [hyS, hyQ]
    exact hQ
/-- **Gauge `1`.**  Every prepared datum at the positive physical pole is realized by the five raw preparation rows at gauge `1`,
filling only the seven coordinates of that gauge. -/
theorem preparationBlock_gaugeOne (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2) (hb0 : 0 < physicalPole x 1)
    {e p₀ q s : ℚ}
    (hprep : sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (1, k) ≠ j) → y j = x j) ∧
      y 40 * y 40 - y 156 * y 161 = 0 ∧
      289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0 ∧
      17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0 ∧
      y 41 * y 41 - y 163 = 0 ∧
      y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0 ∧
      y 38 = 17 * e ∧ physicalPole x 1 * y 40 = p₀ ∧
      (physicalPole x 1 / x 155) * y 39 = s ∧
      physicalPole x 1 * ((physicalPole x 1 / x 155) * y 39) * y 41 = q := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    have hz0 : physicalPole x 1 = 0 := by
      change x 156 * x 160 / x 156 ^ 2 = 0
      rw [hz]
      simp
    linarith
  have hu : x 155 ≠ 0 := fun hz => hNn (by rw [h156, hz]; ring)
  have hn : physicalPole x 1 = x 160 / x 155 ^ 2 := by
    have h : x 155 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 156 * x 160 / x 156 ^ 2 = _
    rw [h156]
    field_simp
  have hC : x 160 = physicalPole x 1 * x 155 ^ 2 := by
    rw [hn]
    field_simp
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared_pos (physicalPole x 1) (x 155) (x 160) e p₀ q s hu hC
      (ne_of_gt hb0) hb0 hprep
  exact preparationBlock_gaugeOne_of_block x h156 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `1`**, non-degenerate form: when the prepared data has nonvanishing
`s'`, no range restriction on the pole is needed. -/
theorem preparationBlock_gaugeOne_of_ne (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2) (hb : physicalPole x 1 ≠ 0)
    {e p₀ q s : ℚ} (hs : s ≠ 0)
    (hprep : sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (1, k) ≠ j) → y j = x j) ∧
      y 40 * y 40 - y 156 * y 161 = 0 ∧
      289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0 ∧
      17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0 ∧
      y 41 * y 41 - y 163 = 0 ∧
      y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0 ∧
      y 38 = 17 * e ∧ physicalPole x 1 * y 40 = p₀ ∧
      (physicalPole x 1 / x 155) * y 39 = s ∧
      physicalPole x 1 * ((physicalPole x 1 / x 155) * y 39) * y 41 = q := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    exact hb (by
      change x 156 * x 160 / x 156 ^ 2 = 0
      rw [hz]
      simp)
  have hu : x 155 ≠ 0 := fun hz => hNn (by rw [h156, hz]; ring)
  have hn : physicalPole x 1 = x 160 / x 155 ^ 2 := by
    have h : x 155 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 156 * x 160 / x 156 ^ 2 = _
    rw [h156]
    field_simp
  have hC : x 160 = physicalPole x 1 * x 155 ^ 2 := by
    rw [hn]
    field_simp
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared (physicalPole x 1) (x 155) (x 160) e p₀ q s hu hC hb hs hprep
  exact preparationBlock_gaugeOne_of_block x h156 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `1`**, rows to prepared coordinates: without assuming `OldRows`,
the five raw preparation rows of gauge `1` produce source zero-preparation
data at the physical pole; only a nonvanishing pole is needed. -/
theorem prepared_of_detectorPreparation_gaugeOne (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2)
    (hb : physicalPole x 1 ≠ 0) {y : Fin 258 → ℚ}
    (hagree : ∀ j, (∀ k : Fin 7, prepCoord (1, k) ≠ j) → y j = x j)
    (r₁ : y 40 * y 40 - y 156 * y 161 = 0) (r₂ : 289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0) (r₃ : 17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0) (r₄ : y 41 * y 41 - y 163 = 0) (r₅ : y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0) :
    ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    exact hb (by
      change x 156 * x 160 / x 156 ^ 2 = 0
      rw [hz]
      simp)
  have hu : x 155 ≠ 0 := fun hz => hNn (by rw [h156, hz]; ring)
  have hn : physicalPole x 1 = x 160 / x 155 ^ 2 := by
    have h : x 155 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    change x 156 * x 160 / x 156 ^ 2 = _
    rw [h156]
    field_simp
  have hC : x 160 = physicalPole x 1 * x 155 ^ 2 := by
    rw [hn]
    field_simp
  have hy156 : y 156 = x 156 := hagree 156 (by decide +kernel)
  have hy160 : y 160 = x 160 := hagree 160 (by decide +kernel)
  have e1 : y 156 = x 155 ^ 2 := by rw [hy156, h156]
  refine prepared_of_preparationBlock x 1 (x 155) (x 160) (y 38) (y 39) (y 162) (y 40) (y 161) (y 41) (y 163) hn hu ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1] at r₁
    linear_combination r₁
  · rw [hy160] at r₂
    exact r₂
  · rw [e1, hy160] at r₃
    exact r₃
  · linear_combination r₄
  · rw [hy160] at r₅
    exact r₅

/-- **Gauge `1`**, row-level replacement: the five raw preparation rows of
gauge `1` are equivalent to the source zero-preparation equations at the
physical pole. -/
theorem detectorPreparation_iff_gaugeOne (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2)
    (hb0 : 0 < physicalPole x 1) :
    (∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (1, k) ≠ j) → y j = x j) ∧
      y 40 * y 40 - y 156 * y 161 = 0 ∧
      289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0 ∧
      17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0 ∧
      y 41 * y 41 - y 163 = 0 ∧
      y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0) ↔
      ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s := by
  constructor
  · rintro ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩
    exact prepared_of_detectorPreparation_gaugeOne x h156 (ne_of_gt hb0) hagree
      r₁ r₂ r₃ r₄ r₅
  · rintro ⟨e, p₀, q, s, hprep⟩
    obtain ⟨y, hagree, r₁, r₂, r₃, r₄, r₅, -, -, -, -⟩ :=
      preparationBlock_gaugeOne x h156 hb0 hprep
    exact ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩

/-- **Gauge `2`**, block to rows: any solution of the block equations at
gauge `2` extends to the five raw preparation rows, changing only the seven
coordinates of that gauge. -/
theorem preparationBlock_gaugeTwo_of_block (x : Fin 258 → ℚ) (_h156 : x 156 = x 155 ^ 2)
    {e p₀ q s E σ v P P₂ Q Q₂ : ℚ}
    (hblock : PreparationBlock (1) (x 230) E σ v P P₂ Q Q₂)
    (hE : E = 17 * e) (hP : physicalPole x 2 * P = p₀)
    (hσ : (physicalPole x 2 / 1) * σ = s)
    (hQ : physicalPole x 2 * ((physicalPole x 2 / 1) * σ) * Q = q) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (2, k) ≠ j) → y j = x j) ∧
      y 219 * y 219 - y 231 = 0 ∧
      289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0 ∧
      17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0 ∧
      y 220 * y 220 - y 233 = 0 ∧
      y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0 ∧
      y 217 = 17 * e ∧ physicalPole x 2 * y 219 = p₀ ∧
      (physicalPole x 2 / 1) * y 218 = s ∧
      physicalPole x 2 * ((physicalPole x 2 / 1) * y 218) * y 220 = q := by
  have hyE : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 217 = E := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 0
  have hyS : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 218 = σ := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 1
  have hyV : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 232 = v := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 2
  have hyP : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 219 = P := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 3
  have hyP₂ : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 231 = P₂ := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 4
  have hyQ : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 220 = Q := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 5
  have hyQ₂ : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 233 = Q₂ := by
    simpa [prepCoord] using prepFill_coord x 2 ![E, σ, v, P, P₂, Q, Q₂] 6
  have hy230 : prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂] 230 = x 230 :=
    prepFill_off x 2 _ (by decide +kernel)
  refine ⟨prepFill x 2 ![E, σ, v, P, P₂, Q, Q₂], fun j hj => prepFill_off x 2 _ hj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyP, hyP₂]
    linear_combination hblock.1
  · rw [hyE, hyP₂, hy230]
    exact hblock.2.1
  · rw [hyE, hyS, hyV, hy230]
    linear_combination hblock.2.2.1
  · rw [hyQ, hyQ₂]
    linear_combination hblock.2.2.2.1
  · rw [hyS, hyV, hyQ₂, hy230]
    exact hblock.2.2.2.2
  · rw [hyE]
    exact hE
  · rw [hyP]
    exact hP
  · rw [hyS]
    exact hσ
  · rw [hyS, hyQ]
    exact hQ
/-- **Gauge `2`.**  Every prepared datum at the positive physical pole is realized by the five raw preparation rows at gauge `2`,
filling only the seven coordinates of that gauge. -/
theorem preparationBlock_gaugeTwo (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2) (hb0 : 0 < physicalPole x 2)
    {e p₀ q s : ℚ}
    (hprep : sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (2, k) ≠ j) → y j = x j) ∧
      y 219 * y 219 - y 231 = 0 ∧
      289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0 ∧
      17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0 ∧
      y 220 * y 220 - y 233 = 0 ∧
      y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0 ∧
      y 217 = 17 * e ∧ physicalPole x 2 * y 219 = p₀ ∧
      (physicalPole x 2 / 1) * y 218 = s ∧
      physicalPole x 2 * ((physicalPole x 2 / 1) * y 218) * y 220 = q := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    have hz0 : physicalPole x 2 = 0 := by
      change x 156 * x 230 / x 155 ^ 2 = 0
      rw [hz]
      simp
    linarith
  have hu : (1 : ℚ) ≠ 0 := one_ne_zero
  have hB : physicalPole x 2 = x 230 := by
    change x 156 * x 230 / x 155 ^ 2 = _
    rw [← h156]
    exact mul_div_cancel_left₀ _ hNn
  have hn : physicalPole x 2 = x 230 / 1 ^ 2 := by
    rw [hB]
    norm_num
  have hC : x 230 = physicalPole x 2 * 1 ^ 2 := by
    rw [hn]
    norm_num
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared_pos (physicalPole x 2) (1) (x 230) e p₀ q s hu hC
      (ne_of_gt hb0) hb0 hprep
  exact preparationBlock_gaugeTwo_of_block x h156 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `2`**, non-degenerate form: when the prepared data has nonvanishing
`s'`, no range restriction on the pole is needed. -/
theorem preparationBlock_gaugeTwo_of_ne (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2) (hb : physicalPole x 2 ≠ 0)
    {e p₀ q s : ℚ} (hs : s ≠ 0)
    (hprep : sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (2, k) ≠ j) → y j = x j) ∧
      y 219 * y 219 - y 231 = 0 ∧
      289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0 ∧
      17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0 ∧
      y 220 * y 220 - y 233 = 0 ∧
      y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0 ∧
      y 217 = 17 * e ∧ physicalPole x 2 * y 219 = p₀ ∧
      (physicalPole x 2 / 1) * y 218 = s ∧
      physicalPole x 2 * ((physicalPole x 2 / 1) * y 218) * y 220 = q := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    exact hb (by
      change x 156 * x 230 / x 155 ^ 2 = 0
      rw [hz]
      simp)
  have hu : (1 : ℚ) ≠ 0 := one_ne_zero
  have hB : physicalPole x 2 = x 230 := by
    change x 156 * x 230 / x 155 ^ 2 = _
    rw [← h156]
    exact mul_div_cancel_left₀ _ hNn
  have hn : physicalPole x 2 = x 230 / 1 ^ 2 := by
    rw [hB]
    norm_num
  have hC : x 230 = physicalPole x 2 * 1 ^ 2 := by
    rw [hn]
    norm_num
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared (physicalPole x 2) (1) (x 230) e p₀ q s hu hC hb hs hprep
  exact preparationBlock_gaugeTwo_of_block x h156 ⟨h₁, h₂, h₃, h₄, h₅⟩ hE hP hσ hQ

/-- **Gauge `2`**, rows to prepared coordinates: without assuming `OldRows`,
the five raw preparation rows of gauge `2` produce source zero-preparation
data at the physical pole; only a nonvanishing pole is needed. -/
theorem prepared_of_detectorPreparation_gaugeTwo (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2)
    (hb : physicalPole x 2 ≠ 0) {y : Fin 258 → ℚ}
    (hagree : ∀ j, (∀ k : Fin 7, prepCoord (2, k) ≠ j) → y j = x j)
    (r₁ : y 219 * y 219 - y 231 = 0) (r₂ : 289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0) (r₃ : 17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0) (r₄ : y 220 * y 220 - y 233 = 0) (r₅ : y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0) :
    ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s := by
  have hNn : x 156 ≠ 0 := by
    intro hz
    exact hb (by
      change x 156 * x 230 / x 155 ^ 2 = 0
      rw [hz]
      simp)
  have hu : (1 : ℚ) ≠ 0 := one_ne_zero
  have hB : physicalPole x 2 = x 230 := by
    change x 156 * x 230 / x 155 ^ 2 = _
    rw [← h156]
    exact mul_div_cancel_left₀ _ hNn
  have hn : physicalPole x 2 = x 230 / 1 ^ 2 := by
    rw [hB]
    norm_num
  have hC : x 230 = physicalPole x 2 * 1 ^ 2 := by
    rw [hn]
    norm_num
  have hy230 : y 230 = x 230 := hagree 230 (by decide +kernel)
  rw [hy230] at r₂ r₃ r₅
  refine prepared_of_preparationBlock x 2 1 (x 230) (y 217) (y 218) (y 232) (y 219) (y 231) (y 220) (y 233) hn hu ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination r₁
  · exact r₂
  · linear_combination r₃
  · linear_combination r₄
  · exact r₅

/-- **Gauge `2`**, row-level replacement: the five raw preparation rows of
gauge `2` are equivalent to the source zero-preparation equations at the
physical pole. -/
theorem detectorPreparation_iff_gaugeTwo (x : Fin 258 → ℚ) (h156 : x 156 = x 155 ^ 2)
    (hb0 : 0 < physicalPole x 2) :
    (∃ y : Fin 258 → ℚ,
      (∀ j, (∀ k : Fin 7, prepCoord (2, k) ≠ j) → y j = x j) ∧
      y 219 * y 219 - y 231 = 0 ∧
      289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0 ∧
      17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0 ∧
      y 220 * y 220 - y 233 = 0 ∧
      y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0) ↔
      ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s := by
  constructor
  · rintro ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩
    exact prepared_of_detectorPreparation_gaugeTwo x h156 (ne_of_gt hb0) hagree
      r₁ r₂ r₃ r₄ r₅
  · rintro ⟨e, p₀, q, s, hprep⟩
    obtain ⟨y, hagree, r₁, r₂, r₃, r₄, r₅, -, -, -, -⟩ :=
      preparationBlock_gaugeTwo x h156 hb0 hprep
    exact ⟨y, hagree, r₁, r₂, r₃, r₄, r₅⟩


end
end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
