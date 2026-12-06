/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePadic

/-!
# Finite scalar preparation for integer input

The *Simultaneous completeness* section of the source fixes an integer input
and then records that the preparation needs no new arithmetic theorem: the
scalar normalizer `r_s` is a positive integer, the scalar

`R_s = A_N r_s / (1 + 149^2 r_s)`

has exact `2`-, `3`- and `17`-adic valuations `{2,3}`, `1` and `0`, the
product `R_s (R_s + 9792)` has the displayed numerator over the squared
denominator `(1 + 149^2 r_s)^2`, is coprime to that denominator, and is a
local square at the three preparation primes.  Consequently its reduced
denominator is a square.  Choosing the chart scale `W_s` with the stated
valuation bounds then makes the pole input

`b_s = R_s (R_s + 9792) W_s^2`

positive, below `17`, square-denominated and pole-prepared at `2, 3, 17`.

This file packages those statements into one checked bridge,
`sourceScalarWitnessPreparation_of_int`, and keeps the individual
computations as named lemmas.  Everything here is arithmetic for an integer
input: no row-level (`OldRows`) hypothesis is used, and no realization
premise is introduced.
-/

namespace Quartic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### The integer normalizer `r_s` -/

/-- For an integer input the five-factor normalizer is the cast of a positive
integer.  This is the source's `r_s`. -/
theorem sourceRNormalizer_exists_nat (z : ℤ) :
    ∃ r : ℕ, 0 < r ∧ sourceRNormalizer (z : ℚ) = (r : ℚ) := by
  let rZ : ℤ := (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
    (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) * (102 * z ^ 2 + 5007)
  have hcast : sourceRNormalizer (z : ℚ) = (rZ : ℚ) := sourceRNormalizer_intCast z
  have hpos : 0 < sourceRNormalizer (z : ℚ) := sourceRNormalizer_pos (z : ℚ)
  have hrZ : 0 < rZ := by
    rcases lt_or_ge 0 rZ with h | h
    · exact h
    · exfalso
      have hle : (rZ : ℚ) ≤ 0 := by exact_mod_cast h
      rw [hcast] at hpos
      linarith
  refine ⟨rZ.toNat, Int.pos_iff_toNat_pos.mp hrZ, ?_⟩
  rw [hcast]
  exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hrZ)).symm

/-- The positive integer normalizer is `15` modulo `17`. -/
theorem sourceRNormalizer_nat_mod_seventeen (z : ℤ) {r : ℕ}
    (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) : (r : ZMod 17) = 15 := by
  let rZ : ℤ := (51 * z ^ 2 + 2504) * (51 * z ^ 2 + 2503) *
    (51 * z ^ 2 + 103) * (1632 * z ^ 2 + 80471) * (102 * z ^ 2 + 5007)
  have hcast : sourceRNormalizer (z : ℚ) = (rZ : ℚ) := sourceRNormalizer_intCast z
  have hZ : (r : ℤ) = rZ := by
    have h : (r : ℚ) = (rZ : ℚ) := by rw [← hr, hcast]
    exact_mod_cast h
  have hmod : (rZ : ZMod 17) = 15 := by
    dsimp [rZ]
    exact sourceRNormalizer_int_mod_seventeen z
  have hcastZ : (r : ZMod 17) = ((r : ℤ) : ZMod 17) := by push_cast; ring
  rw [hcastZ, hZ]
  exact hmod

/-! ### The displayed reduced scalar -/

/-- The scalar at an integer input is the source's displayed quotient in the
positive integer `r_s`. -/
theorem sourceScalarR_displayed_of_nat (N : ℕ) (z : ℤ) {r : ℕ}
    (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) :
    sourceScalarR N (z : ℚ) =
      (149 : ℚ) ^ (2 * N + 1) * (r : ℚ) / (1 + 149 ^ 2 * (r : ℚ)) := by
  rw [sourceScalarR, sourceAN, hr]

/-- The same displayed quotient with both numerator and denominator written
as natural-number literals, as they appear in the source identity. -/
theorem sourceScalarR_eq_natCast_div (N : ℕ) (z : ℤ) {r : ℕ}
    (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) :
    sourceScalarR N (z : ℚ) =
      ((149 ^ (2 * N + 1) * r : ℕ) : ℚ) / ((1 + 149 ^ 2 * r : ℕ) : ℚ) := by
  rw [sourceScalarR_displayed_of_nat N z hr]
  push_cast
  ring

/-- The displayed numerator and denominator of the scalar are coprime: the
`149`-power and `r_s` are both units at `1 + 149^2 r_s`. -/
theorem sourceScalarR_displayed_coprime (N : ℕ) {r : ℕ} (_hr : 0 < r) :
    Nat.Coprime (149 ^ (2 * N + 1) * r) (1 + 149 ^ 2 * r) := by
  have h149 : Nat.Coprime 149 (1 + 149 ^ 2 * r) := by
    refine (sourcePrime149.coprime_iff_not_dvd).mpr ?_
    intro hd
    have hsq : 149 ∣ 149 ^ 2 * r := ⟨149 * r, by ring⟩
    have hone : 149 ∣ 1 := by
      have hsub := Nat.dvd_sub hd hsq
      rwa [Nat.add_sub_cancel] at hsub
    exact sourcePrime149.not_dvd_one hone
  have hr1 : Nat.Coprime r (1 + 149 ^ 2 * r) := by simp
  exact (h149.pow_left (2 * N + 1)).mul_left hr1

/-- Hence the displayed denominator `1 + 149^2 r_s` is exactly the reduced
denominator of the scalar. -/
theorem sourceScalarR_den_of_int (N : ℕ) (z : ℤ) {r : ℕ} (hrpos : 0 < r)
    (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) :
    (sourceScalarR N (z : ℚ)).den = 1 + 149 ^ 2 * r := by
  have hform := sourceScalarR_eq_natCast_div N z hr
  have hcop := sourceScalarR_displayed_coprime (N := N) hrpos
  have hbNat : 0 < 1 + 149 ^ 2 * r := by positivity
  have hb : 0 < ((1 + 149 ^ 2 * r : ℕ) : ℤ) := by exact_mod_cast hbNat
  have hcopZ : Nat.Coprime
      (((149 ^ (2 * N + 1) * r : ℕ)) : ℤ).natAbs
      ((((1 + 149 ^ 2 * r : ℕ)) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  have h := Rat.den_div_eq_of_coprime
    (a := ((149 ^ (2 * N + 1) * r : ℕ) : ℤ))
    (b := ((1 + 149 ^ 2 * r : ℕ) : ℤ)) hb hcopZ
  simp only [Int.cast_natCast] at h
  rw [hform]
  exact_mod_cast h

/-- The displayed denominator is a `17`-adic unit, as recorded in the source:
`1 + 149^2 r_s ≡ 3 (mod 17)` because `r_s ≡ 15 (mod 17)`. -/
theorem sourceScalarR_displayed_den_mod_seventeen {r : ℕ}
    (hr : (r : ZMod 17) = 15) :
    ((1 + 149 ^ 2 * r : ℕ) : ZMod 17) = 3 := by
  push_cast
  rw [hr]
  decide

/-- Consequently the displayed denominator has zero `17`-adic valuation. -/
theorem sourceScalarR_displayed_den_seventeen_unit {r : ℕ}
    (hr : (r : ZMod 17) = 15) :
    padicValRat 17 ((((1 + 149 ^ 2 * r : ℕ)) : ℚ)) = 0 := by
  have h := sourcePadicValInt_seventeen_of_mod_ne_zero
    ((((1 + 149 ^ 2 * r : ℕ)) : ℤ)) (by
      push_cast
      rw [hr]
      decide)
  simpa using h

/-! ### The displayed pole factor and its square denominator -/

/-- The source identity for the pole factor:
`R_s (R_s + 9792) = A_N r_s (A_N r_s + 9792 (1 + 149^2 r_s)) / (1 + 149^2 r_s)^2`. -/
theorem sourceScalarR_poleFactor_displayed (N : ℕ) (z : ℤ) {r : ℕ}
    (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) :
    sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) =
      (((149 ^ (2 * N + 1) * r : ℕ)) : ℚ) *
          ((((149 ^ (2 * N + 1) * r : ℕ)) : ℚ) +
            9792 * (((1 + 149 ^ 2 * r : ℕ)) : ℚ)) /
        ((((1 + 149 ^ 2 * r : ℕ)) : ℚ)) ^ 2 := by
  have hform := sourceScalarR_eq_natCast_div N z hr
  have hd : ((((1 + 149 ^ 2 * r : ℕ)) : ℚ)) ≠ 0 := by positivity
  rw [hform]
  field_simp

/-- The displayed pole-factor numerator is coprime to the squared displayed
denominator, which is what makes the reduced denominator a square. -/
theorem sourceScalarR_poleFactor_displayed_coprime (N : ℕ) {r : ℕ} (hr : 0 < r) :
    Nat.Coprime
      (149 ^ (2 * N + 1) * r * (149 ^ (2 * N + 1) * r + 9792 * (1 + 149 ^ 2 * r)))
      ((1 + 149 ^ 2 * r) ^ 2) := by
  have hcop := sourceScalarR_displayed_coprime (N := N) hr
  refine ((hcop.mul_left ?_).pow_right 2)
  have h := (Nat.coprime_add_mul_left_right (1 + 149 ^ 2 * r)
    (149 ^ (2 * N + 1) * r) 9792).mpr hcop.symm
  simpa [mul_comm 9792 (1 + 149 ^ 2 * r)] using h.symm

/-- The reduced denominator of the pole factor `R_s (R_s + 9792)` is exactly
the square of the reduced denominator of `R_s`. -/
theorem sourceScalarR_poleFactor_den_square (N : ℕ) (z : ℤ) {r : ℕ}
    (hrpos : 0 < r) (hr : sourceRNormalizer (z : ℚ) = (r : ℚ)) :
    (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792)).den =
      (sourceScalarR N (z : ℚ)).den ^ 2 := by
  have hden := sourceScalarR_den_of_int N z hrpos hr
  have hdisp := sourceScalarR_poleFactor_displayed N z hr
  have hcop := sourceScalarR_poleFactor_displayed_coprime (N := N) hrpos
  have hbNat : 0 < (1 + 149 ^ 2 * r) ^ 2 := by positivity
  have hb : 0 < (((1 + 149 ^ 2 * r) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hbNat
  have hcopZ : Nat.Coprime
      (((149 ^ (2 * N + 1) * r *
        (149 ^ (2 * N + 1) * r + 9792 * (1 + 149 ^ 2 * r)) : ℕ)) : ℤ).natAbs
      (((((1 + 149 ^ 2 * r) ^ 2 : ℕ)) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  have h := Rat.den_div_eq_of_coprime
    (a := ((149 ^ (2 * N + 1) * r *
      (149 ^ (2 * N + 1) * r + 9792 * (1 + 149 ^ 2 * r)) : ℕ) : ℤ))
    (b := (((1 + 149 ^ 2 * r) ^ 2 : ℕ) : ℤ)) hb hcopZ
  simp only [Int.cast_natCast] at h
  have hformProd : sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) =
      (((149 ^ (2 * N + 1) * r *
        (149 ^ (2 * N + 1) * r + 9792 * (1 + 149 ^ 2 * r)) : ℕ)) : ℚ) /
        ((((1 + 149 ^ 2 * r) ^ 2 : ℕ)) : ℚ) := by
    rw [hdisp]
    push_cast
    ring
  rw [hformProd, hden]
  exact_mod_cast h

/-! ### Local square classes at the preparation primes -/

/-- The pole factor is a local square at each of `2`, `3` and `17`. -/
theorem sourceScalarR_poleFactor_local_squares (N : ℕ) (hN : 1 ≤ N) (z : ℤ) :
    IsSquare (algebraMap ℚ (Padic 2)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792))) ∧
      IsSquare (algebraMap ℚ (Padic 3)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792))) ∧
      IsSquare (algebraMap ℚ (Padic 17)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792))) :=
  sourceScalarR_integer_local_squareclasses N hN z

/-- Consequently the pole factor's valuation is even at each preparation
prime. -/
theorem sourceScalarR_poleFactor_valuation_even (N : ℕ) (hN : 1 ≤ N) (z : ℤ) :
    Even (padicValRat 2 (sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792))) ∧
      Even (padicValRat 3 (sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792))) ∧
      Even (padicValRat 17 (sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792))) := by
  obtain ⟨h2, h3, h17⟩ := sourceScalarR_poleFactor_local_squares N hN z
  exact ⟨sourcePadicValRat_even_of_isSquare _ h2,
    sourcePadicValRat_even_of_isSquare _ h3,
    sourcePadicValRat_even_of_isSquare _ h17⟩

/-! ### Pole input from an explicit chart scale -/

/-- Valuation bounds for the chart scale `W_s` give every pole-input
condition the source records: positivity, the real bound below `17`, the
local square classes and the pole bounds at `2`, `3`, `17`. -/
theorem sourceScalarR_integer_poleInput_conditions (N : ℕ) (hN : 1 ≤ N) (z : ℤ)
    (W : ℚ) (hWpos : 0 < W) (hW2 : 0 ≤ padicValRat 2 W)
    (hW3 : 0 ≤ padicValRat 3 W) (hW17 : 1 ≤ padicValRat 17 W)
    (hWup : W ≤ 5 / (sourceScalarR N (z : ℚ)) ^ 3) :
    0 < sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2 ∧
      sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2 < 17 ∧
      IsSquare (algebraMap ℚ (Padic 2)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) ∧
      IsSquare (algebraMap ℚ (Padic 3)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) ∧
      IsSquare (algebraMap ℚ (Padic 17)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) ∧
      3 ≤ padicValRat 2
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) ∧
      1 ≤ padicValRat 3
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) ∧
      2 ≤ padicValRat 17
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) := by
  have hR : 10 ≤ sourceScalarR N (z : ℚ) := by
    have h := sourceScalarR_gt_ten N (z : ℚ) hN
    linarith
  have hreal := sourcePoleInput_lt_17_of_scalar_bounds
    (sourceScalarR N (z : ℚ)) W hR hWpos hWup
  obtain ⟨hs2, hs3, hs17⟩ :=
    sourceScalarR_integer_poleInput_local_squares N hN z W
  have hvals := sourceScalarR_integer_poleInput_local_valuation_bounds
    N hN z W (ne_of_gt hWpos) hW2 hW3 hW17
  exact ⟨hreal.1, hreal.2, hs2, hs3, hs17, hvals.1, hvals.2.1, hvals.2.2⟩


/-! ### The finite scalar-preparation packet -/

/-- The source pole input `b_s = R_s (R_s + 9792) W_s^2` attached to an
integer input and a chart scale. -/
def sourceScalarPoleInput (N : ℕ) (z : ℤ) (W : ℚ) : ℚ :=
  sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2

/-- The finite scalar preparation of the source's *Simultaneous completeness*
section, for a fixed integer input: the positive integer normalizer `r_s`,
the displayed reduced scalar `R_s`, its exact valuations at `2, 3, 17`, the
square reduced denominator of the pole factor, and a chart scale `W_s` whose
pole input `b_s` is positive, below `17`, square-denominated and pole-prepared
at the three primes. -/
structure SourceScalarPreparedData (N : ℕ) (z : ℤ) where
  /-- the positive integer normalizer `r_s` -/
  r : ℕ
  r_pos : 0 < r
  r_eq : sourceRNormalizer (z : ℚ) = (r : ℚ)
  /-- the normalizer is `15` modulo `17` -/
  r_mod_seventeen : (r : ZMod 17) = 15
  /-- the chart scale `W_s` -/
  W : ℚ
  W_pos : 0 < W
  /-- the chart scale is the source's explicit scale built from a shared index -/
  W_form : ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
    W = (102 : ℚ) / (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  /-- the source's real size bound `W_s ≤ 5 R_s^{-3}` -/
  W_bound : W ≤ 5 / (sourceScalarR N (z : ℚ)) ^ 3
  /-- `W_s` is `2`-adically integral -/
  W_val_two : 0 ≤ padicValRat 2 W
  /-- `W_s` is `3`-adically integral -/
  W_val_three : 0 ≤ padicValRat 3 W
  /-- `W_s` is deep at `17` -/
  W_val_seventeen : 1 ≤ padicValRat 17 W
  /-- `R_s` is the displayed quotient in `r_s` -/
  scalar_displayed : sourceScalarR N (z : ℚ) =
    (149 : ℚ) ^ (2 * N + 1) * (r : ℚ) / (1 + 149 ^ 2 * (r : ℚ))
  /-- the displayed denominator is the reduced denominator of `R_s` -/
  scalar_den : (sourceScalarR N (z : ℚ)).den = 1 + 149 ^ 2 * r
  /-- the exact `2`-adic valuation of `R_s` -/
  scalar_val_two : padicValRat 2 (sourceScalarR N (z : ℚ)) = 2 ∨
    padicValRat 2 (sourceScalarR N (z : ℚ)) = 3
  /-- the exact `3`-adic valuation of `R_s` -/
  scalar_val_three : padicValRat 3 (sourceScalarR N (z : ℚ)) = 1
  /-- the exact `17`-adic valuation of `R_s` -/
  scalar_val_seventeen : padicValRat 17 (sourceScalarR N (z : ℚ)) = 0
  /-- the displayed pole-factor identity -/
  poleFactor_displayed : sourceScalarR N (z : ℚ) *
      (sourceScalarR N (z : ℚ) + 9792) =
    (((149 ^ (2 * N + 1) * r : ℕ)) : ℚ) *
        ((((149 ^ (2 * N + 1) * r : ℕ)) : ℚ) +
          9792 * (((1 + 149 ^ 2 * r : ℕ)) : ℚ)) /
      ((((1 + 149 ^ 2 * r : ℕ)) : ℚ)) ^ 2
  /-- the reduced denominator of the pole factor is a square -/
  poleFactor_den_square : (sourceScalarR N (z : ℚ) *
      (sourceScalarR N (z : ℚ) + 9792)).den = (sourceScalarR N (z : ℚ)).den ^ 2
  poleFactor_square_two : IsSquare (algebraMap ℚ (Padic 2)
    (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792)))
  poleFactor_square_three : IsSquare (algebraMap ℚ (Padic 3)
    (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792)))
  poleFactor_square_seventeen : IsSquare (algebraMap ℚ (Padic 17)
    (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792)))
  /-- the pole input is positive -/
  poleInput_pos : 0 < sourceScalarPoleInput N z W
  /-- the pole input is below `17`, the source real-size estimate -/
  poleInput_lt : sourceScalarPoleInput N z W < 17
  /-- the pole input has square reduced denominator -/
  poleInput_den_square : ∃ k : ℕ, (sourceScalarPoleInput N z W).den = k ^ 2
  poleInput_square_two : IsSquare (algebraMap ℚ (Padic 2)
    (sourceScalarPoleInput N z W))
  poleInput_square_three : IsSquare (algebraMap ℚ (Padic 3)
    (sourceScalarPoleInput N z W))
  poleInput_square_seventeen : IsSquare (algebraMap ℚ (Padic 17)
    (sourceScalarPoleInput N z W))
  /-- the pole bounds at the three preparation primes -/
  poleInput_val_two : 3 ≤ padicValRat 2 (sourceScalarPoleInput N z W)
  poleInput_val_three : 1 ≤ padicValRat 3 (sourceScalarPoleInput N z W)
  poleInput_val_seventeen : 2 ≤ padicValRat 17 (sourceScalarPoleInput N z W)

/-- **Finite scalar preparation for integer input.**  For every integer input
and every positive scalar index there is a positive integer normalizer `r_s`,
a chart scale `W_s`, and the full packet of scalar-preparation facts recorded
in the source's *Simultaneous completeness* section.  No row-level hypothesis
and no realization premise is used. -/
noncomputable def sourceScalarWitnessPreparation_of_int (N : ℕ) (hN : 1 ≤ N)
    (z : ℤ) : SourceScalarPreparedData N z := by
  classical
  have hmain := sourceRNormalizer_exists_nat z
  let r : ℕ := hmain.choose
  have hrpos : 0 < r := hmain.choose_spec.1
  have hreq : sourceRNormalizer (z : ℚ) = (r : ℚ) := hmain.choose_spec.2
  have hctl := sourceScalarR_integer_scaled_reciprocal_controls N z hN
  let s : ℕ := hctl.choose
  have hs3 : ∃ j : ℕ,
      (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) *
        ((102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2).den = j ^ 2 :=
    hctl.choose_spec.2.2.1
  have hs4 : (102 : ℚ) / (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) <
      5 / (sourceScalarR N (z : ℚ)) ^ 3 := hctl.choose_spec.2.2.2.1
  have hW2 : padicValRat 2 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 :=
    hctl.choose_spec.2.2.2.2.1
  have hW3 : padicValRat 3 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 :=
    hctl.choose_spec.2.2.2.2.2.1
  have hW17 : padicValRat 17 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 :=
    hctl.choose_spec.2.2.2.2.2.2
  let W : ℚ := (102 : ℚ) / (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  have hs1 : 0 < s := hctl.choose_spec.1
  have hWpos : 0 < W := by
    dsimp [W]
    have hden : (0 : ℚ) < ((sourceScalarR N (z : ℚ)).den : ℚ) := by
      exact_mod_cast (sourceScalarR N (z : ℚ)).den_pos
    have hs : (0 : ℚ) < (s : ℚ) ^ 2 := by
      have : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs1
      positivity
    exact div_pos (by norm_num) (mul_pos hden hs)
  have hsquares := sourceScalarR_integer_poleInput_conditions N hN z W hWpos
    (by rw [hW2]; norm_num) (by rw [hW3]; norm_num) (by rw [hW17])
    (le_of_lt hs4)
  have hfac := sourceScalarR_poleFactor_local_squares N hN z
  exact
    { r := r
      r_pos := hrpos
      r_eq := hreq
      r_mod_seventeen := sourceRNormalizer_nat_mod_seventeen z hreq
      W := W
      W_pos := hWpos
      W_form := ⟨s, hs1, hctl.choose_spec.2.1, rfl⟩
      W_bound := le_of_lt hs4
      W_val_two := by dsimp [W]; rw [hW2]; norm_num
      W_val_three := by dsimp [W]; rw [hW3]; norm_num
      W_val_seventeen := by dsimp [W]; rw [hW17]
      scalar_displayed := sourceScalarR_displayed_of_nat N z hreq
      scalar_den := sourceScalarR_den_of_int N z hrpos hreq
      scalar_val_two := sourceScalarR_valuation_two_or_three_of_int N z
      scalar_val_three := sourceScalarR_valuation_three_of_int N z
      scalar_val_seventeen := sourceScalarR_valuation_seventeen_of_int N z
      poleFactor_displayed := sourceScalarR_poleFactor_displayed N z hreq
      poleFactor_den_square := sourceScalarR_poleFactor_den_square N z hrpos hreq
      poleFactor_square_two := hfac.1
      poleFactor_square_three := hfac.2.1
      poleFactor_square_seventeen := hfac.2.2
      poleInput_pos := hsquares.1
      poleInput_lt := hsquares.2.1
      poleInput_den_square := by
        obtain ⟨k, hk⟩ := hs3
        exact ⟨k, hk⟩
      poleInput_square_two := hsquares.2.2.1
      poleInput_square_three := hsquares.2.2.2.1
      poleInput_square_seventeen := hsquares.2.2.2.2.1
      poleInput_val_two := hsquares.2.2.2.2.2.1
      poleInput_val_three := hsquares.2.2.2.2.2.2.1
      poleInput_val_seventeen := hsquares.2.2.2.2.2.2.2 }

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
