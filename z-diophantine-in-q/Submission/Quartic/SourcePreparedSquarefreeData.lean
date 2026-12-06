/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePreparedLocalClasses
import Quartic.SourcePreparedRealization
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Data.Rat.Squarefree

/-!
# Squarefree representatives for the zero-preparation pole input

This file formalizes the squarefree-representative paragraph of
`arithmetic_dependencies_20261108_v8`, §“Pole realization with zero
preparation”.  For `B = 17 b` and the zero-preparation auxiliary quantity
`B (B - b²) = B² (1 - b/17)` the manuscript asserts: if `μ` and `θ` are the
positive squarefree representatives of `B` and of `B (B - b²)`, then

* their supports (the primes at which the representative has odd valuation) are
  disjoint,
* `μ ≡ 17 (mod 24)` and `θ ≡ 1 (mod 24)`,
* each of `μ`, `θ` is a local square at every prime dividing the other.

The mathematical content is a *square-unit congruence*: a rational unit that is
a square in `ℚ_p` is congruent to `1` modulo high powers of `p` whenever the
group of units of `ℤ/p^k` has exponent two (`p^k ∈ {3, 8}` here).  Section 1
proves this in general (`sourceInt_pow_dvd_sub_one_of_square_unit`) from the
`ℤ_p`↔`ℤMod p^k` reduction; Sections 2–3 specialize to `8` and `3` and combine
to `24`.  Section 4 introduces the squarefree-representative data
(`SourceSquarefreePoleData`), whose existence is proved in Section 5 from
`IsFractionRing.exists_sq_mul_squarefree`.  Section 6 proves the four
manuscript assertions from that data and the admissibility hypotheses
(`SourcePoleAdmissible`).

Nothing here discharges `sourcePolePreparedRealizationPremise`: the global
simultaneous-realization theorem and the restricted-converse/rank inputs are
retained as in the manuscript.
-/

namespace Quartic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### Square units are congruent to one

A unit `n ∈ ℤ` that is a square in `ℚ_p` has residue `1` modulo `p^k` as soon as
every unit of `ℤ/p^k` squares to `1`. -/

/-- Integer casts and the `toZModPow` reduction to `ℤMod p^k` agree. -/
theorem sourcePadicInt_toZModPow_intCast {p : ℕ} [Fact p.Prime] (k : ℕ) (z : ℤ) :
    (PadicInt.toZModPow k (z : ℤ_[p]) : ZMod (p ^ k)) = (z : ZMod (p ^ k)) := by
  have h := PadicInt.zmod_congr_of_sub_mem_span_aux (p := p) k (z : ℤ_[p])
    ((z : ℤ_[p]).appr k) z (PadicInt.appr_spec k _) (by simp)
  simp [PadicInt.toZModPow, PadicInt.toZModHom]

/-- **Square-unit congruence.**  Let `p` be prime, `k ≥ 0` and suppose every unit
of `ℤ/p^k` squares to `1`.  If `n ≠ 0` is a `p`-adic unit (`padicValInt p n = 0`)
and `n` is a square in `ℚ_p`, then `p^k ∣ n - 1`. -/
theorem sourceInt_pow_dvd_sub_one_of_square_unit {p k : ℕ} [Fact p.Prime]
    (hunit : ∀ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k)) * (u : ZMod (p ^ k)) = 1))
    {n : ℤ} (hn0 : n ≠ 0) (hn : padicValInt p n = 0)
    (hsq : IsSquare (algebraMap ℚ (Padic p) (n : ℚ))) : (p : ℤ) ^ k ∣ n - 1 := by
  obtain ⟨x, hx⟩ := hsq
  have hcast : algebraMap ℚ (Padic p) (n : ℚ) = (n : Padic p) := by
    rw [← Rat.cast_intCast]; norm_num
  rw [hcast] at hx
  have hxn : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hx
    exact hn0 (by exact_mod_cast hx)
  have hvaln : Padic.valuation (n : Padic p) = 0 := by
    rw [Padic.valuation_intCast]
    simp [hn]
  have hvalx : Padic.valuation x = 0 := by
    have hv := congrArg Padic.valuation hx
    rw [Padic.valuation_mul hxn hxn, hvaln] at hv
    omega
  have hnormx : ‖x‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hxn, hvalx]
    simp
  have hle : ‖x‖ ≤ 1 := le_of_eq hnormx
  have hynorm : ‖Padic.lift x hle‖ = 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_lift hle]
    exact hnormx
  have hyunit : IsUnit (Padic.lift x hle) := by
    rw [PadicInt.isUnit_iff]; exact hynorm
  have hy2 : Padic.lift x hle * Padic.lift x hle = (n : ℤ_[p]) := by
    rw [← PadicInt.coe_inj]
    rw [PadicInt.coe_mul, PadicInt.coe_lift hle, PadicInt.coe_intCast]
    exact hx.symm
  have ha2 : PadicInt.toZModPow k (Padic.lift x hle) * PadicInt.toZModPow k (Padic.lift x hle) =
      (n : ZMod (p ^ k)) := by
    rw [← map_mul, hy2, sourcePadicInt_toZModPow_intCast]
  have hunit_a : IsUnit (PadicInt.toZModPow k (Padic.lift x hle)) := hyunit.map _
  have hres : (n : ZMod (p ^ k)) = 1 := by
    rw [← ha2, ← IsUnit.unit_spec hunit_a]
    exact hunit _
  have hker : ((n : ℤ_[p]) - 1) ∈ Ideal.span {((p : ℤ_[p])) ^ k} := by
    rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, map_one,
      sourcePadicInt_toZModPow_intCast, hres, sub_self]
  have hdvd : ((p : ℤ_[p])) ^ k ∣ ((n - 1 : ℤ) : ℤ_[p]) := by
    have hcoeeq : ((n : ℤ_[p]) - 1) = ((n - 1 : ℤ) : ℤ_[p]) := by push_cast; ring
    rw [hcoeeq, Ideal.mem_span_singleton] at hker
    exact hker
  rw [← PadicInt.pow_p_dvd_int_iff]
  exact hdvd

/-! ### The two exponent-two unit groups `(ℤ/8)ˣ` and `(ℤ/3)ˣ` -/

theorem sourceUnits_zmod_eight (u : (ZMod 8)ˣ) : ((u : ZMod 8) * (u : ZMod 8) = 1) := by
  decide +revert

theorem sourceUnits_zmod_three (u : (ZMod 3)ˣ) : ((u : ZMod 3) * (u : ZMod 3) = 1) := by
  decide +revert

/-! ### Congruences `mod 8`, `mod 3` and `mod 24` -/

/-- An odd square unit in `ℚ₂` is `≡ 1` modulo `8`. -/
theorem sourceInt_eight_dvd_sub_one_of_square_unit_two {n : ℤ} (hn0 : n ≠ 0)
    (hn : padicValInt 2 n = 0) (hsq : IsSquare (algebraMap ℚ (Padic 2) (n : ℚ))) :
    (8 : ℤ) ∣ n - 1 := by
  have h := sourceInt_pow_dvd_sub_one_of_square_unit (p := 2) (k := 3)
    sourceUnits_zmod_eight hn0 hn hsq
  simpa using h

/-- A square unit in `ℚ₃` is `≡ 1` modulo `3`. -/
theorem sourceInt_three_dvd_sub_one_of_square_unit_three {n : ℤ} (hn0 : n ≠ 0)
    (hn : padicValInt 3 n = 0) (hsq : IsSquare (algebraMap ℚ (Padic 3) (n : ℚ))) :
    (3 : ℤ) ∣ n - 1 := by
  have h := sourceInt_pow_dvd_sub_one_of_square_unit (p := 3) (k := 1)
    sourceUnits_zmod_three hn0 hn hsq
  simpa using h

/-- A rational integer that is a square unit both at `2` and at `3` is `≡ 1`
modulo `24`. -/
theorem sourceInt_twentyfour_dvd_sub_one_of_square_two_three {n : ℤ} (hn0 : n ≠ 0)
    (h2 : padicValInt 2 n = 0) (h3 : padicValInt 3 n = 0)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) (n : ℚ)))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) (n : ℚ))) :
    (24 : ℤ) ∣ n - 1 := by
  have h8 := sourceInt_eight_dvd_sub_one_of_square_unit_two hn0 h2 hsq2
  have h3' := sourceInt_three_dvd_sub_one_of_square_unit_three hn0 h3 hsq3
  have hcop : IsCoprime (8 : ℤ) 3 := by decide +revert
  have := hcop.mul_dvd h8 h3'
  simpa using this

/-! ### Valuations versus divisibility for natural numbers -/

/-- The `p`-adic valuation of a natural number as an integer. -/
theorem sourcePadicValRat_natCast_eq_factorization {p n : ℕ} [Fact p.Prime] :
    padicValRat p ((n : ℚ)) = ((n.factorization p : ℕ) : ℤ) := by
  rw [padicValRat.of_nat, Nat.multiplicity_eq_factorization (Fact.out : p.Prime)]

/-- Natural numbers have nonnegative `p`-adic valuation. -/
theorem sourcePadicValRat_natCast_nonneg {p n : ℕ} [Fact p.Prime] :
    0 ≤ padicValRat p ((n : ℚ)) := by
  rw [sourcePadicValRat_natCast_eq_factorization]; positivity

/-- A squarefree natural number has `p`-valuation at most one. -/
theorem sourcePadicValRat_le_one_of_squarefree {p n : ℕ} [Fact p.Prime]
    (hn : Squarefree n) : padicValRat p ((n : ℚ)) ≤ 1 := by
  rw [sourcePadicValRat_natCast_eq_factorization]
  have h1 : n.factorization p ≤ 1 := hn.natFactorization_le_one p
  exact_mod_cast h1

/-- Divisible natural numbers have positive `p`-adic valuation. -/
theorem sourcePadicValRat_pos_of_dvd {p n : ℕ} [Fact p.Prime] (hp : Nat.Prime p)
    (hn : n ≠ 0) (hpn : p ∣ n) : 0 < padicValRat p ((n : ℚ)) := by
  have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp hpn
  rw [sourcePadicValRat_natCast_eq_factorization]
  exact_mod_cast h1

/-- A natural number with vanishing `p`-adic valuation is not divisible by `p`. -/
theorem sourceNot_dvd_of_padicValRat_eq_zero {p n : ℕ} [Fact p.Prime]
    (hn : n ≠ 0) (h : padicValRat p ((n : ℚ)) = 0) : ¬ p ∣ n := by
  intro hpn
  have hpos := sourcePadicValRat_pos_of_dvd (Fact.out : p.Prime) hn hpn
  omega

/-- A natural number with positive `p`-adic valuation is divisible by `p`. -/
theorem sourceDvd_of_padicValRat_natCast_pos {p n : ℕ} [Fact p.Prime]
    (hn : n ≠ 0) (h : 0 < padicValRat p ((n : ℚ))) : p ∣ n := by
  have h1 : 1 ≤ n.factorization p := by
    rw [sourcePadicValRat_natCast_eq_factorization] at h
    exact_mod_cast h
  exact (Fact.out : p.Prime).dvd_iff_one_le_factorization hn |>.mpr h1

/-- A squarefree natural number not divisible by `p` has vanishing
`p`-valuation. -/
theorem sourcePadicValRat_natCast_eq_zero_of_squarefree_of_not_dvd {p n : ℕ}
    [Fact p.Prime] (hn : Squarefree n) (hn0 : n ≠ 0) (h : ¬ p ∣ n) :
    padicValRat p ((n : ℚ)) = 0 := by
  have hle : padicValRat p ((n : ℚ)) ≤ 1 := sourcePadicValRat_le_one_of_squarefree hn
  have hnn : 0 ≤ padicValRat p ((n : ℚ)) := sourcePadicValRat_natCast_nonneg
  have hne : padicValRat p ((n : ℚ)) ≠ 1 := by
    intro h1
    exact h (sourceDvd_of_padicValRat_natCast_pos hn0 (by omega))
  omega

/-- The unit factor `1 - b/17` has the same valuation as `b` when that valuation
is negative: then `b` dominates `17` `p`-adically and `17 - b` has the valuation
of `b`. -/
theorem sourceZeroPrepUnit_valuation_of_valuation_neg {p : ℕ} [Fact p.Prime]
    (hp17 : p ≠ 17) {b : ℚ} (hb0 : b ≠ 0) (h : padicValRat p b < 0) :
    padicValRat p (sourceZeroPrepUnit b) = padicValRat p b := by
  have h17 : padicValRat p (17 : ℚ) = 0 :=
    sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm
  have hz : padicValRat p (-(b / 17)) = padicValRat p b := by
    rw [padicValRat.neg, padicValRat.div hb0 (by norm_num : (17 : ℚ) ≠ 0), h17, sub_zero]
  have hq : -(b / 17) ≠ 0 := by
    intro h0
    have : b = 0 := by
      field_simp at h0
      simpa using h0
    exact hb0 this
  have hqr : -(b / 17) + 1 ≠ 0 := by
    have hu : sourceZeroPrepUnit b ≠ 0 := sourceZeroPrepUnit_ne_zero_of_ne (by
      intro hb
      rw [hb] at h
      rw [h17] at h
      exact absurd h (lt_irrefl 0))
    intro h0
    apply hu
    rw [sourceZeroPrepUnit_def]
    linarith [h0]
  have hlt : padicValRat p (-(b / 17)) < padicValRat p (1 : ℚ) := by
    rw [hz, padicValRat.one]
    exact h
  have hkey := padicValRat.add_eq_of_lt (p := p) hqr hq (one_ne_zero) hlt
  have hunit : sourceZeroPrepUnit b = -(b / 17) + 1 := by
    rw [sourceZeroPrepUnit_def]
    ring
  rw [hunit, hkey, hz]

/-- Vanishing of the rational valuation is vanishing of the integer valuation. -/
theorem sourcePadicValInt_eq_zero_of_padicValRat_eq_zero {p : ℕ} [Fact p.Prime] {n : ℕ}
    (h : padicValRat p ((n : ℚ)) = 0) : padicValInt p (n : ℤ) = 0 := by
  have h1 : padicValRat p (((n : ℤ) : ℚ)) = ((padicValInt p (n : ℤ) : ℕ) : ℤ) := by
    rw [padicValRat.of_int, padicValInt.of_nat]
  rw [Int.cast_natCast] at h1
  rw [h1] at h
  exact_mod_cast h

/-! ### Positive squarefree representatives

For an admissible pole input `b` the manuscript singles out the positive
squarefree representative `μ` of `B = 17 b` and the positive squarefree
representative `θ` of `B (B - b²)`.  Since `B = 17 b` and `v₁₇(B)` is odd, `μ`
is `17 σ`, where `σ` is the positive squarefree representative of `b`.  The
following structure records the two representative data. -/

/-- Positive squarefree representatives of the pole input `b` and of the
zero-preparation auxiliary quantity `B (B - b²)`: `σ` represents `b` and `θ`
represents the auxiliary quantity, each up to a rational square. -/
structure SourceSquarefreePoleData where
  /-- The pole input. -/
  b : ℚ
  /-- The positive squarefree representative of `b`. -/
  sigma : ℕ
  /-- The positive squarefree representative of `B (B - b²)`. -/
  theta : ℕ
  sigma_pos : 0 < sigma
  theta_pos : 0 < theta
  sigma_squarefree : Squarefree sigma
  theta_squarefree : Squarefree theta
  /-- `σ` represents `b` up to a rational square. -/
  b_eq : ∃ c : ℚ, b = (sigma : ℚ) * c ^ 2
  /-- `θ` represents `B (B - b²)` up to a rational square. -/
  aux_eq : ∃ d : ℚ, sourceZeroPrepAux b = (theta : ℚ) * d ^ 2

namespace SourceSquarefreePoleData

variable (D : SourceSquarefreePoleData)

theorem sigma_ne_zero : D.sigma ≠ 0 := ne_of_gt D.sigma_pos

theorem theta_ne_zero : D.theta ≠ 0 := ne_of_gt D.theta_pos

/-- The square class of `b`: `b = σ c²` with `c ≠ 0`. -/
theorem exists_sigma_class (hb0 : D.b ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ D.b = (D.sigma : ℚ) * c ^ 2 := by
  obtain ⟨c, hc⟩ := D.b_eq
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [hc] at hb0
  simp at hb0

/-- The square class of the auxiliary quantity: `B (B - b²) = θ d²` with
`d ≠ 0`. -/
theorem exists_theta_class (haux : sourceZeroPrepAux D.b ≠ 0) :
    ∃ d : ℚ, d ≠ 0 ∧ sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2 := by
  obtain ⟨d, hd⟩ := D.aux_eq
  refine ⟨d, ?_, hd⟩
  rintro rfl
  rw [hd] at haux
  simp at haux

/-- Splitting the valuation of `b` over `b = σ c²`. -/
theorem valuation_b_eq {p : ℕ} [Fact p.Prime] {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2) :
    padicValRat p D.b = padicValRat p ((D.sigma : ℕ) : ℚ) + 2 * padicValRat p c := by
  rw [hc, padicValRat.mul (by exact_mod_cast D.sigma_ne_zero) (pow_ne_zero 2 hc0),
    padicValRat.pow]
  push_cast
  ring

/-- Splitting the valuation of the auxiliary quantity over `B (B - b²) = θ d²`. -/
theorem valuation_aux_eq {p : ℕ} [Fact p.Prime] {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2) :
    padicValRat p (sourceZeroPrepAux D.b) =
      padicValRat p ((D.theta : ℕ) : ℚ) + 2 * padicValRat p d := by
  rw [hd, padicValRat.mul (by exact_mod_cast D.theta_ne_zero) (pow_ne_zero 2 hd0),
    padicValRat.pow]
  push_cast
  ring

/-- The representative of `b` has even valuation wherever `b` is a local square:
the two valuations differ by the even number `2 vₚ(c)`. -/
theorem even_valuation_sigma {p : ℕ} [Fact p.Prime] {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2)
    (hbsq : IsSquare (algebraMap ℚ (Padic p) D.b)) :
    Even (padicValRat p ((D.sigma : ℕ) : ℚ)) := by
  have hb : Even (padicValRat p D.b) := sourcePadicValRat_even_of_isSquare D.b hbsq
  rw [D.valuation_b_eq hc0 hc] at hb
  obtain ⟨k, hk⟩ := hb
  exact ⟨k - padicValRat p c, by omega⟩

/-- Hence the squarefree representative of `b` is a local unit wherever `b` is a
local square. -/
theorem valuation_sigma_eq_zero {p : ℕ} [Fact p.Prime] {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2)
    (hbsq : IsSquare (algebraMap ℚ (Padic p) D.b)) :
    padicValRat p ((D.sigma : ℕ) : ℚ) = 0 := by
  have heven := D.even_valuation_sigma hc0 hc hbsq
  have hle := sourcePadicValRat_le_one_of_squarefree D.sigma_squarefree (p := p)
  have hnn := sourcePadicValRat_natCast_nonneg (p := p) (n := D.sigma)
  obtain ⟨k, hk⟩ := heven
  omega

/-- Consequently `p` does not divide the squarefree representative of `b`. -/
theorem not_dvd_sigma {p : ℕ} [Fact p.Prime] {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2)
    (hbsq : IsSquare (algebraMap ℚ (Padic p) D.b)) : ¬ p ∣ D.sigma :=
  sourceNot_dvd_of_padicValRat_eq_zero D.sigma_ne_zero
    (D.valuation_sigma_eq_zero hc0 hc hbsq)

/-- The squarefree representative of `b` is itself a local square wherever `b`
is. -/
theorem isSquare_sigma {p : ℕ} [Fact p.Prime] {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2)
    (hbsq : IsSquare (algebraMap ℚ (Padic p) D.b)) :
    IsSquare (algebraMap ℚ (Padic p) ((D.sigma : ℕ) : ℚ)) := by
  rw [hc, map_mul, map_pow] at hbsq
  refine IsSquare.of_mul_right (y := (algebraMap ℚ (Padic p) c) ^ 2) ?_ hbsq ⟨_, by ring⟩
  exact pow_ne_zero 2 (by simpa using hc0)

/-- The representative of the auxiliary quantity has even valuation wherever the
auxiliary quantity is one. -/
theorem even_valuation_theta {p : ℕ} [Fact p.Prime] {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2)
    (haux : Even (padicValRat p (sourceZeroPrepAux D.b))) :
    Even (padicValRat p ((D.theta : ℕ) : ℚ)) := by
  rw [D.valuation_aux_eq hd0 hd] at haux
  obtain ⟨k, hk⟩ := haux
  exact ⟨k - padicValRat p d, by omega⟩

/-- Hence the squarefree representative of `B (B - b²)` is a local unit wherever
the auxiliary quantity has even valuation. -/
theorem valuation_theta_eq_zero {p : ℕ} [Fact p.Prime] {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2)
    (haux : Even (padicValRat p (sourceZeroPrepAux D.b))) :
    padicValRat p ((D.theta : ℕ) : ℚ) = 0 := by
  have heven := D.even_valuation_theta hd0 hd haux
  have hle := sourcePadicValRat_le_one_of_squarefree D.theta_squarefree (p := p)
  have hnn := sourcePadicValRat_natCast_nonneg (p := p) (n := D.theta)
  obtain ⟨k, hk⟩ := heven
  omega

/-- Consequently `p` does not divide the squarefree representative of
`B (B - b²)`. -/
theorem not_dvd_theta {p : ℕ} [Fact p.Prime] {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2)
    (haux : Even (padicValRat p (sourceZeroPrepAux D.b))) : ¬ p ∣ D.theta :=
  sourceNot_dvd_of_padicValRat_eq_zero D.theta_ne_zero
    (D.valuation_theta_eq_zero hd0 hd haux)

/-- The squarefree representative of `B (B - b²)` is a local square wherever the
auxiliary quantity is. -/
theorem isSquare_theta {p : ℕ} [Fact p.Prime] {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2)
    (haux : IsSquare (algebraMap ℚ (Padic p) (sourceZeroPrepAux D.b))) :
    IsSquare (algebraMap ℚ (Padic p) ((D.theta : ℕ) : ℚ)) := by
  rw [hd, map_mul, map_pow] at haux
  refine IsSquare.of_mul_right (y := (algebraMap ℚ (Padic p) d) ^ 2) ?_ haux ⟨_, by ring⟩
  exact pow_ne_zero 2 (by simpa using hd0)

end SourceSquarefreePoleData

/-! ### Existence of the squarefree representative data

Every positive rational has a positive squarefree representative, so the data of
`SourceSquarefreePoleData` is available at every admissible pole input. -/

/-- A positive rational admits a positive squarefree representative together
with a rational square root of the quotient. -/
theorem sourceExists_pos_squarefree_rep {q : ℚ} (hq : 0 < q) :
    ∃ (σ : ℕ) (c : ℚ), 0 < σ ∧ Squarefree σ ∧ c ≠ 0 ∧ q = (σ : ℚ) * c ^ 2 := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree (A := ℤ) (K := ℚ) q
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), zero_mul] at hrd
    linarith
  have hr2 : (0 : ℚ) < r ^ 2 := by positivity
  have hdpos : (0 : ℤ) < d := by
    have hd' : (d : ℚ) = q / r ^ 2 := by
      rw [eq_div_iff (ne_of_gt hr2), mul_comm]
      exact hrd
    have : (0 : ℚ) < (d : ℚ) := by rw [hd']; positivity
    exact_mod_cast this
  refine ⟨d.natAbs, r, ?_, ?_, hr0, ?_⟩
  · omega
  · rw [Int.squarefree_natAbs]
    exact hd
  · rw [show ((d.natAbs : ℕ) : ℚ) = (d : ℚ) by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hdpos)]]
    exact hrd.symm.trans (mul_comm _ _)

/-- **Existence of the squarefree representative data** at any pole input with
`0 < b < 17`. -/
theorem sourceSquarefreePoleData_exists {b : ℚ} (hb0 : 0 < b) (hb17 : b < 17) :
    ∃ D : SourceSquarefreePoleData, D.b = b := by
  have haux : 0 < sourceZeroPrepAux b := sourceZeroPrepAux_pos hb0 hb17
  obtain ⟨sigma, c, hsig0, hsig, hc0, hbc⟩ := sourceExists_pos_squarefree_rep hb0
  obtain ⟨theta, d, hth0, hth, hd0, hbd⟩ := sourceExists_pos_squarefree_rep haux
  exact ⟨⟨b, sigma, theta, hsig0, hth0, hsig, hth, ⟨c, hbc⟩, ⟨d, hbd⟩⟩, rfl⟩

/-! ### Admissible pole inputs

The hypotheses verified for each of the four normalized pole inputs in the
finite-algebra construction: `0 < b < 17`, `b` a square in the completions at
`2, 3, 17`, and the valuation bounds `v₂(b) ≥ 3`, `v₃(b) ≥ 1`, `v₁₇(b) ≥ 2`,
together with the manuscript's exclusion of negative *odd* valuations of `b`
outside `{2, 3, 17}` (the one direction of the source lemma
`v5:preparation-zero-bridge` that is not a hypothesis of the prepared
realization premise).

Note that the exclusion is deliberately weaker than nonnegativity: the
denominator of an admissible pole input may carry a prime `p ∉ {2, 3, 17}` to an
even power, e.g. `b = (204/53)²` has `v₅₃(b) = -2`.  Requiring
`0 ≤ vₚ(b)` there would make the structure empty, since `b` would then be a
positive integer divisible by `17²`. -/

structure SourcePoleAdmissible (b : ℚ) : Prop where
  b_pos : 0 < b
  b_lt : b < 17
  b_sq_two : IsSquare (algebraMap ℚ (Padic 2) b)
  b_sq_three : IsSquare (algebraMap ℚ (Padic 3) b)
  b_sq_seventeen : IsSquare (algebraMap ℚ (Padic 17) b)
  val_two : 3 ≤ padicValRat 2 b
  val_three : 1 ≤ padicValRat 3 b
  val_seventeen : 2 ≤ padicValRat 17 b
  /-- The manuscript's “a solution excludes negative odd valuations of `b`
  outside `{2, 3, 17}`”. -/
  val_excl : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 17 →
    ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b))

namespace SourcePoleAdmissible

variable {b : ℚ}

theorem b_ne_zero (h : SourcePoleAdmissible b) : b ≠ 0 := ne_of_gt h.b_pos

theorem b_ne_seventeen (h : SourcePoleAdmissible b) : b ≠ 17 := ne_of_lt h.b_lt

theorem aux_pos (h : SourcePoleAdmissible b) : 0 < sourceZeroPrepAux b :=
  sourceZeroPrepAux_pos h.b_pos h.b_lt

theorem aux_ne_zero (h : SourcePoleAdmissible b) : sourceZeroPrepAux b ≠ 0 :=
  ne_of_gt h.aux_pos

end SourcePoleAdmissible

namespace SourceSquarefreePoleData

variable (D : SourceSquarefreePoleData)

/-- If a prime `p ∉ {2, 3, 17}` divides the squarefree representative of `b`, the
`b`-valuation is `1 + 2 vₚ(c)`: odd, and not negative by admissibility, hence
positive (the manuscript's “an odd prime in the support of `μ` has positive odd
valuation on `b`”). -/
theorem odd_valuation_b_of_dvd_sigma (h : SourcePoleAdmissible D.b) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp17 : p ≠ 17) {c : ℚ} (hc0 : c ≠ 0)
    (hc : D.b = (D.sigma : ℚ) * c ^ 2) (hpsigma : p ∣ D.sigma) :
    Odd (padicValRat p D.b) ∧ 0 < padicValRat p D.b := by
  have hpos := sourcePadicValRat_pos_of_dvd (Fact.out : p.Prime) D.sigma_ne_zero hpsigma
  have hle := sourcePadicValRat_le_one_of_squarefree D.sigma_squarefree (p := p)
  have hnn := sourcePadicValRat_natCast_nonneg (p := p) (n := D.sigma)
  have hvalσ : padicValRat p ((D.sigma : ℕ) : ℚ) = 1 := by omega
  have hb := D.valuation_b_eq (p := p) hc0 hc
  rw [hvalσ] at hb
  have hodd : Odd (padicValRat p D.b) := by
    rw [hb]
    exact ⟨padicValRat p c, by ring⟩
  refine ⟨hodd, ?_⟩
  -- an odd valuation that is not negative is positive
  have hnnb : 0 ≤ padicValRat p D.b := by
    by_contra hneg
    exact h.val_excl p hp2 hp3 hp17 ⟨lt_of_not_ge hneg, hodd⟩
  obtain ⟨k, hk⟩ := hodd
  omega

/-- An odd prime outside `{2, 3, 17}` that does not divide `b` has its `b`-value
`0`; if it divides the representative of the auxiliary quantity it must have
nonzero `b`-valuation, so `b ≡ 17` modulo that prime. -/
theorem unit_valuation_ne_zero_of_dvd_theta (h : SourcePoleAdmissible D.b) {p : ℕ}
    [Fact p.Prime] (_hp2 : p ≠ 2) (hp17 : p ≠ 17) {d : ℚ} (hd0 : d ≠ 0)
    (hd : sourceZeroPrepAux D.b = (D.theta : ℚ) * d ^ 2) (hptheta : p ∣ D.theta) :
    padicValRat p (sourceZeroPrepUnit D.b) ≠ 0 := by
  have hpos := sourcePadicValRat_pos_of_dvd (Fact.out : p.Prime) D.theta_ne_zero hptheta
  have hle := sourcePadicValRat_le_one_of_squarefree D.theta_squarefree (p := p)
  have hnn := sourcePadicValRat_natCast_nonneg (p := p) (n := D.theta)
  have hvalθ : padicValRat p ((D.theta : ℕ) : ℚ) = 1 := by omega
  have haux_eq := D.valuation_aux_eq (p := p) hd0 hd
  have hval_eq := sourceZeroPrepAux_valuation_eq (p := p) h.b_ne_zero h.b_ne_seventeen
  intro hunit
  rw [hvalθ] at haux_eq
  rw [hunit, add_zero] at hval_eq
  have hB : padicValRat p (17 * D.b) = padicValRat p D.b := by
    rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) h.b_ne_zero,
      show (17 : ℚ) = ((17 : ℕ) : ℚ) from by norm_num,
      sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) hp17.symm, zero_add]
  rw [hB] at hval_eq
  omega

/-- `σ ≡ 1 (mod 24)`: the squarefree representative of `b` is a square unit at
`2` and at `3`, so it is congruent to one modulo `8` and modulo `3`. -/
theorem sigma_mod24 (h : SourcePoleAdmissible D.b) : (24 : ℤ) ∣ (D.sigma : ℤ) - 1 := by
  obtain ⟨c, hc0, hc⟩ := D.exists_sigma_class h.b_ne_zero
  have hv2 : padicValRat 2 ((D.sigma : ℕ) : ℚ) = 0 :=
    D.valuation_sigma_eq_zero hc0 hc h.b_sq_two
  have hv3 : padicValRat 3 ((D.sigma : ℕ) : ℚ) = 0 :=
    D.valuation_sigma_eq_zero hc0 hc h.b_sq_three
  have hs2 : IsSquare (algebraMap ℚ (Padic 2) ((D.sigma : ℕ) : ℚ)) :=
    D.isSquare_sigma hc0 hc h.b_sq_two
  have hs3 : IsSquare (algebraMap ℚ (Padic 3) ((D.sigma : ℕ) : ℚ)) :=
    D.isSquare_sigma hc0 hc h.b_sq_three
  have hv2' : padicValInt 2 (D.sigma : ℤ) = 0 :=
    sourcePadicValInt_eq_zero_of_padicValRat_eq_zero hv2
  have hv3' : padicValInt 3 (D.sigma : ℤ) = 0 :=
    sourcePadicValInt_eq_zero_of_padicValRat_eq_zero hv3
  have hs2' : IsSquare (algebraMap ℚ (Padic 2) ((D.sigma : ℤ) : ℚ)) := by simpa using hs2
  have hs3' : IsSquare (algebraMap ℚ (Padic 3) ((D.sigma : ℤ) : ℚ)) := by simpa using hs3
  exact sourceInt_twentyfour_dvd_sub_one_of_square_two_three
    (n := (D.sigma : ℤ)) (by exact_mod_cast D.sigma_ne_zero) hv2' hv3' hs2' hs3'

/-- **`μ = 17 σ ≡ 17 (mod 24)`**, the manuscript's congruence for the squarefree
representative of `B = 17 b`. -/
theorem mu_mod24 (h : SourcePoleAdmissible D.b) :
    (24 : ℤ) ∣ 17 * (D.sigma : ℤ) - 17 := by
  have hσ := D.sigma_mod24 h
  have hfac : 17 * (D.sigma : ℤ) - 17 = 17 * ((D.sigma : ℤ) - 1) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_right hσ 17

/-- **`θ ≡ 1 (mod 24)`**: the representative of `B (B - b²)` is a square unit at
`2` and at `3`. -/
theorem theta_mod24 (h : SourcePoleAdmissible D.b) : (24 : ℤ) ∣ (D.theta : ℤ) - 1 := by
  obtain ⟨d, hd0, hd⟩ := D.exists_theta_class h.aux_ne_zero
  have haux2 : Even (padicValRat 2 (sourceZeroPrepAux D.b)) := by
    rw [sourceZeroPrepAux_valuation_two h.b_ne_zero h.val_two]
    exact ⟨_, by ring⟩
  have haux3 : Even (padicValRat 3 (sourceZeroPrepAux D.b)) := by
    rw [sourceZeroPrepAux_valuation_three h.b_ne_zero h.val_three]
    exact ⟨_, by ring⟩
  have hv2 : padicValRat 2 ((D.theta : ℕ) : ℚ) = 0 := D.valuation_theta_eq_zero hd0 hd haux2
  have hv3 : padicValRat 3 ((D.theta : ℕ) : ℚ) = 0 := D.valuation_theta_eq_zero hd0 hd haux3
  have hs2 : IsSquare (algebraMap ℚ (Padic 2) ((D.theta : ℕ) : ℚ)) :=
    D.isSquare_theta hd0 hd (sourceZeroPrepAux_local_square_two h.val_two)
  have hs3 : IsSquare (algebraMap ℚ (Padic 3) ((D.theta : ℕ) : ℚ)) :=
    D.isSquare_theta hd0 hd (sourceZeroPrepAux_local_square_three h.val_three)
  have hv2' : padicValInt 2 (D.theta : ℤ) = 0 :=
    sourcePadicValInt_eq_zero_of_padicValRat_eq_zero hv2
  have hv3' : padicValInt 3 (D.theta : ℤ) = 0 :=
    sourcePadicValInt_eq_zero_of_padicValRat_eq_zero hv3
  have hs2' : IsSquare (algebraMap ℚ (Padic 2) ((D.theta : ℤ) : ℚ)) := by simpa using hs2
  have hs3' : IsSquare (algebraMap ℚ (Padic 3) ((D.theta : ℤ) : ℚ)) := by simpa using hs3
  exact sourceInt_twentyfour_dvd_sub_one_of_square_two_three
    (n := (D.theta : ℤ)) (by exact_mod_cast D.theta_ne_zero) hv2' hv3' hs2' hs3'

end SourceSquarefreePoleData

/-! ### The four assertions of the manuscript -/

namespace SourceSquarefreePoleData

variable (D : SourceSquarefreePoleData)

theorem even_aux_two (h : SourcePoleAdmissible D.b) :
    Even (padicValRat 2 (sourceZeroPrepAux D.b)) := by
  rw [sourceZeroPrepAux_valuation_two h.b_ne_zero h.val_two]
  exact ⟨_, by ring⟩

theorem even_aux_three (h : SourcePoleAdmissible D.b) :
    Even (padicValRat 3 (sourceZeroPrepAux D.b)) := by
  rw [sourceZeroPrepAux_valuation_three h.b_ne_zero h.val_three]
  exact ⟨_, by ring⟩

theorem even_aux_seventeen (h : SourcePoleAdmissible D.b) :
    Even (padicValRat 17 (sourceZeroPrepAux D.b)) := by
  rw [sourceZeroPrepAux_valuation_seventeen h.b_ne_zero h.val_seventeen]
  exact ⟨_, by ring⟩

/-- **Disjoint supports.**  No prime divides both squarefree representatives: a
prime dividing `μ = 17 σ` but not `17` has positive odd `b`-valuation, so the
unit factor `1 - b/17` is a unit and the auxiliary quantity has even valuation
there; a prime dividing `θ` but not `17` cannot be `2` or `3`. -/
theorem supports_disjoint (h : SourcePoleAdmissible D.b) :
    ∀ (p : ℕ) [Fact p.Prime], ¬ ((p : ℕ) ∣ 17 * D.sigma ∧ (p : ℕ) ∣ D.theta) := by
  obtain ⟨c, hc0, hc⟩ := D.exists_sigma_class h.b_ne_zero
  obtain ⟨d, hd0, hd⟩ := D.exists_theta_class h.aux_ne_zero
  intro p _ hcon
  obtain ⟨h1, h2⟩ := hcon
  by_cases hp2 : p = 2
  · subst hp2
    rcases (Nat.prime_two.dvd_mul).mp h1 with hfac | hfac
    · exact absurd hfac (by norm_num)
    · exact D.not_dvd_sigma (p := 2) hc0 hc h.b_sq_two hfac
  by_cases hp3 : p = 3
  · subst hp3
    rcases (Nat.prime_three.dvd_mul).mp h1 with hfac | hfac
    · exact absurd hfac (by norm_num)
    · exact D.not_dvd_sigma (p := 3) hc0 hc h.b_sq_three hfac
  by_cases hp17 : p = 17
  · subst hp17
    exact D.not_dvd_theta (p := 17) hd0 hd (D.even_aux_seventeen h) h2
  · have hpσ : p ∣ D.sigma := by
      rcases (Fact.out : p.Prime).dvd_mul.mp h1 with hfac | hfac
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hfac with h1' | h17'
        · exact absurd h1' (Fact.out : p.Prime).ne_one
        · exact absurd h17' hp17
      · exact hfac
    obtain ⟨_, hbpos⟩ := D.odd_valuation_b_of_dvd_sigma h hp2 hp3 hp17 hc0 hc hpσ
    have hunit := sourceZeroPrepUnit_valuation_zero_of_valuation_div hp17 h.b_ne_zero hbpos
    have hauxval : padicValRat p (sourceZeroPrepAux D.b) =
        2 * padicValRat p (17 * D.b) := by
      rw [sourceZeroPrepAux_valuation_eq h.b_ne_zero h.b_ne_seventeen, hunit, add_zero]
    have hB : padicValRat p (17 * D.b) = padicValRat p D.b := by
      rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) h.b_ne_zero,
        show (17 : ℚ) = ((17 : ℕ) : ℚ) from by norm_num,
        sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) (fun h => hp17 h.symm),
        zero_add]
    rw [hB] at hauxval
    have heven : Even (padicValRat p (sourceZeroPrepAux D.b)) := by
      rw [hauxval]
      exact ⟨_, by ring⟩
    exact D.not_dvd_theta hd0 hd heven h2

/-- **`θ` is a local square at every prime dividing `μ`.**  At `p = 17` this is
the vanishing `v₁₇(1 - b/17) = 0`; at any other prime in the support of `σ` the
`b`-valuation is positive, so `1 - b/17` is a square unit. -/
theorem theta_local_square (h : SourcePoleAdmissible D.b) :
    ∀ (p : ℕ) [Fact p.Prime], p ∣ 17 * D.sigma →
      IsSquare (algebraMap ℚ (Padic p) ((D.theta : ℕ) : ℚ)) := by
  obtain ⟨c, hc0, hc⟩ := D.exists_sigma_class h.b_ne_zero
  obtain ⟨d, hd0, hd⟩ := D.exists_theta_class h.aux_ne_zero
  intro p _ h1
  by_cases hp2 : p = 2
  · subst hp2
    rcases (Nat.prime_two.dvd_mul).mp h1 with hfac | hfac
    · exact absurd hfac (by norm_num)
    · exact absurd hfac (D.not_dvd_sigma (p := 2) hc0 hc h.b_sq_two)
  by_cases hp3 : p = 3
  · subst hp3
    rcases (Nat.prime_three.dvd_mul).mp h1 with hfac | hfac
    · exact absurd hfac (by norm_num)
    · exact absurd hfac (D.not_dvd_sigma (p := 3) hc0 hc h.b_sq_three)
  by_cases hp17 : p = 17
  · subst hp17
    exact D.isSquare_theta hd0 hd (sourceZeroPrepAux_local_square_seventeen h.val_seventeen)
  · have hpσ : p ∣ D.sigma := by
      rcases (Fact.out : p.Prime).dvd_mul.mp h1 with hfac | hfac
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hfac with h1' | h17'
        · exact absurd h1' (Fact.out : p.Prime).ne_one
        · exact absurd h17' hp17
      · exact hfac
    obtain ⟨_, hbpos⟩ := D.odd_valuation_b_of_dvd_sigma h hp2 hp3 hp17 hc0 hc hpσ
    exact D.isSquare_theta hd0 hd
      (sourceZeroPrepAux_local_square_of_odd_pos_valuation hp2 hp17 h.b_ne_zero hbpos).1

/-- **`μ = 17 σ` is a local square at every prime dividing `θ`.**  Outside
`{2, 3, 17}` such a prime has `vₚ(b) = 0` and nonzero valuation of
`1 - b/17`, i.e. `b ≡ 17 (mod p)`, so `B ≡ 17²` is a square unit. -/
theorem mu_local_square (h : SourcePoleAdmissible D.b) :
    ∀ (p : ℕ) [Fact p.Prime], p ∣ D.theta →
      IsSquare (algebraMap ℚ (Padic p) (17 * (D.sigma : ℚ))) := by
  obtain ⟨c, hc0, hc⟩ := D.exists_sigma_class h.b_ne_zero
  obtain ⟨d, hd0, hd⟩ := D.exists_theta_class h.aux_ne_zero
  intro p _ h1
  by_cases hp2 : p = 2
  · subst hp2
    exact absurd h1 (D.not_dvd_theta (p := 2) hd0 hd (D.even_aux_two h))
  by_cases hp3 : p = 3
  · subst hp3
    exact absurd h1 (D.not_dvd_theta (p := 3) hd0 hd (D.even_aux_three h))
  by_cases hp17 : p = 17
  · subst hp17
    exact absurd h1 (D.not_dvd_theta (p := 17) hd0 hd (D.even_aux_seventeen h))
  · have hunit := D.unit_valuation_ne_zero_of_dvd_theta h hp2 hp17 hd0 hd h1
    have hB : padicValRat p (17 * D.b) = padicValRat p D.b := by
      rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) h.b_ne_zero,
        show (17 : ℚ) = ((17 : ℕ) : ℚ) from by norm_num,
        sourcePadicValRat_prime_eq_zero (p := p) (n := 17) (by decide) (fun h => hp17 h.symm),
        zero_add]
    have hvalθ : padicValRat p ((D.theta : ℕ) : ℚ) = 1 := by
      have hpos := sourcePadicValRat_pos_of_dvd (Fact.out : p.Prime) D.theta_ne_zero h1
      have hle := sourcePadicValRat_le_one_of_squarefree D.theta_squarefree (p := p)
      have hnn := sourcePadicValRat_natCast_nonneg (p := p) (n := D.theta)
      omega
    -- `vₚ(b) > 0` contradicts `vₚ(1 - b/17) ≠ 0`
    have hnotpos : ¬ 0 < padicValRat p D.b := by
      intro hpos
      exact hunit (sourceZeroPrepUnit_valuation_zero_of_valuation_div hp17 h.b_ne_zero hpos)
    -- `vₚ(b) < 0` would make `vₚ(B (B - b²)) = 3 vₚ(b)` odd, hence `vₚ(b)` odd,
    -- which admissibility excludes
    have hnotneg : ¬ padicValRat p D.b < 0 := by
      intro hlt
      have hunit_eq := sourceZeroPrepUnit_valuation_of_valuation_neg (p := p) hp17
        h.b_ne_zero hlt
      have hauxval : padicValRat p (sourceZeroPrepAux D.b) = 3 * padicValRat p D.b := by
        rw [sourceZeroPrepAux_valuation_eq h.b_ne_zero h.b_ne_seventeen, hB, hunit_eq]
        ring
      have haux_eq := D.valuation_aux_eq (p := p) hd0 hd
      rw [hvalθ] at haux_eq
      rw [hauxval] at haux_eq
      have hodd : Odd (padicValRat p D.b) := by
        obtain ⟨k, hk⟩ := show ∃ k : ℤ, 3 * padicValRat p D.b = 2 * k + 1 from by
          exact ⟨padicValRat p d, by linarith⟩
        exact ⟨k - padicValRat p D.b, by linarith⟩
      exact h.val_excl p hp2 hp3 hp17 ⟨hlt, hodd⟩
    have hbv : padicValRat p D.b = 0 := by
      rcases lt_trichotomy (padicValRat p D.b) 0 with h | h | h
      · exact absurd h hnotneg
      · exact h
      · exact absurd h hnotpos
    have hBsq := sourceZeroPrepB_local_square_of_unit_ne hp2 hp17 h.b_ne_zero
      h.b_ne_seventeen hbv hunit
    have hmul : 17 * D.b = (17 * (D.sigma : ℚ)) * c ^ 2 := by
      rw [hc]; ring
    rw [hmul, map_mul, map_pow] at hBsq
    refine IsSquare.of_mul_right (y := (algebraMap ℚ (Padic p) c) ^ 2) ?_ hBsq ⟨_, by ring⟩
    exact pow_ne_zero 2 (by simpa using hc0)

/-- The four assertions of the manuscript, packaged. -/
theorem sourceZeroPrepSquarefreeData_properties (h : SourcePoleAdmissible D.b) :
    ((24 : ℤ) ∣ 17 * (D.sigma : ℤ) - 17) ∧
      ((24 : ℤ) ∣ (D.theta : ℤ) - 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ ((p : ℕ) ∣ 17 * D.sigma ∧ (p : ℕ) ∣ D.theta)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ 17 * D.sigma →
        IsSquare (algebraMap ℚ (Padic p) ((D.theta : ℕ) : ℚ))) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ D.theta →
        IsSquare (algebraMap ℚ (Padic p) (17 * (D.sigma : ℚ)))) :=
  ⟨D.mu_mod24 h, D.theta_mod24 h, D.supports_disjoint h, D.theta_local_square h,
    D.mu_local_square h⟩

end SourceSquarefreePoleData

/-- **Unconditional existence of the squarefree representatives with the four
manuscript properties.**  For every admissible pole input there are positive
squarefree representatives of `b` and of `B (B - b²)` whose supports are
disjoint, which are `≡ 17` and `≡ 1` modulo `24`, and each of which is a local
square at all primes dividing the other. -/
theorem sourceZeroPrepSquarefreeData_exists {b : ℚ} (h : SourcePoleAdmissible b) :
    ∃ D : SourceSquarefreePoleData, D.b = b ∧
      (((24 : ℤ) ∣ 17 * (D.sigma : ℤ) - 17) ∧
        ((24 : ℤ) ∣ (D.theta : ℤ) - 1) ∧
        (∀ (p : ℕ) [Fact p.Prime], ¬ ((p : ℕ) ∣ 17 * D.sigma ∧ (p : ℕ) ∣ D.theta)) ∧
        (∀ (p : ℕ) [Fact p.Prime], p ∣ 17 * D.sigma →
          IsSquare (algebraMap ℚ (Padic p) ((D.theta : ℕ) : ℚ))) ∧
        (∀ (p : ℕ) [Fact p.Prime], p ∣ D.theta →
          IsSquare (algebraMap ℚ (Padic p) (17 * (D.sigma : ℚ))))) := by
  obtain ⟨D, hD⟩ := sourceSquarefreePoleData_exists h.b_pos h.b_lt
  exact ⟨D, hD, D.sourceZeroPrepSquarefreeData_properties (hD ▸ h)⟩

/-! ### The minimal residual global input

The squarefree representatives of `B = 17 b` and of `B (B - b²)` are available
unconditionally (`sourceZeroPrepSquarefreeData_exists`), so the entire remaining
arithmetic content of the zero-preparation system is the existence, for each
admissible pole input, of a nondegenerate preparation parameter `e` solving the
first conic equation together with one of the two second-equation square-class
alternatives, stated on the squarefree representative `θ` of `B (B - b²)`.

Since `B (B - b²) = θ d²` differs from `θ` by a rational square, replacing
`B (B - b²)` by `θ` in those square-class conditions is an equivalence
(`sourceBranch_aux_iff`).
-/

/-- Multiplicative invariance of the rational square class under a rational
square factor: `y z² e` is a square iff `y e` is. -/
theorem sourceIsSquare_mul_sq_mul_iff {y z e : ℚ} (hz : z ≠ 0) :
    IsSquare (y * z ^ 2 * e) ↔ IsSquare (y * e) := by
  constructor
  · intro h
    have h' : IsSquare ((y * e) * z ^ 2) := by
      rwa [show y * z ^ 2 * e = (y * e) * z ^ 2 by ring] at h
    exact IsSquare.of_mul_right (y := z ^ 2) (pow_ne_zero 2 hz) h' ⟨z, by ring⟩
  · rintro ⟨w, hw⟩
    exact ⟨w * z, by rw [show y * z ^ 2 * e = (y * e) * z ^ 2 by ring, hw]; ring⟩

/-- The second-equation square-class alternative for the auxiliary quantity
`B (B - b²)` is equivalent to the same alternative read on its squarefree
representative `θ`, including the extra `lam`-factors of the `lam`-branch. -/
theorem sourceBranch_aux_iff {b : ℚ} (D : SourceSquarefreePoleData) (_hDb : D.b = b)
    (haux : sourceZeroPrepAux D.b ≠ 0) (e : ℚ) :
    (IsSquare (sourceZeroPrepAux D.b * e) ∨
        ∃ lam : ℚ, lam ^ 2 ≠ 17 * D.b ∧
          IsSquare (sourceZeroPrepAux D.b * e * (lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) ↔
      (IsSquare ((D.theta : ℚ) * e) ∨
        ∃ lam : ℚ, lam ^ 2 ≠ 17 * D.b ∧
          IsSquare ((D.theta : ℚ) * e * (lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) := by
  obtain ⟨d, hd0, hd⟩ := D.exists_theta_class haux
  have key : ∀ e' : ℚ, IsSquare (sourceZeroPrepAux D.b * e') ↔
      IsSquare ((D.theta : ℚ) * e') := by
    intro e'
    rw [hd]
    exact sourceIsSquare_mul_sq_mul_iff (y := (D.theta : ℚ)) (z := d) (e := e') hd0
  constructor
  · rintro (hsq | ⟨lam, hlam, hsq⟩)
    · exact Or.inl ((key e).mp hsq)
    · refine Or.inr ⟨lam, hlam, ?_⟩
      have h' : IsSquare (sourceZeroPrepAux D.b * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
          (lam ^ 2 - 17 * D.b)))) := by
        rwa [show sourceZeroPrepAux D.b * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) = sourceZeroPrepAux D.b * e *
              (lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b) by ring]
      have hmain := (key (e * ((lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b)))).mp h'
      rwa [show (D.theta : ℚ) * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) = (D.theta : ℚ) * e *
              (lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b) by ring] at hmain
  · rintro (hsq | ⟨lam, hlam, hsq⟩)
    · exact Or.inl ((key e).mpr hsq)
    · refine Or.inr ⟨lam, hlam, ?_⟩
      have hE : IsSquare ((D.theta : ℚ) * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
          (lam ^ 2 - 17 * D.b)))) := by
        rwa [show (D.theta : ℚ) * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) = (D.theta : ℚ) * e *
              (lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b) by ring]
      have hmain := (key (e * ((lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b)))).mpr hE
      rwa [show sourceZeroPrepAux D.b * (e * ((lam ^ 2 + 3 * (17 * D.b)) *
            (lam ^ 2 - 17 * D.b))) = sourceZeroPrepAux D.b * e *
              (lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b) by ring] at hmain

/-- The residual global input: for every admissible pole input, positive
squarefree representatives `μ = 17 σ` of `B = 17 b` and `θ` of `B (B - b²)` with
the four properties of `sourceZeroPrepSquarefreeData_properties`, together with a
nondegenerate preparation parameter `e` solving the first preparation conic and
one of the two second-equation square-class alternatives expressed on `θ`
(`IsSquare (θ e)`, or `IsSquare (θ e (lam² + 3B)(lam² - B))` for some `lam` with
`lam² ≠ B`).  The equations are stated on the pole input `D.b` of the
representatives, which `b_eq` identifies with the given pole input. -/
structure SourceSquarefreePoleResidualData (b : ℚ) where
  /-- The two squarefree representatives. -/
  D : SourceSquarefreePoleData
  /-- `D` is attached to the given pole input. -/
  b_eq : D.b = b
  /-- The preparation parameter. -/
  e : ℚ
  /-- The first-conic coordinate. -/
  p₀ : ℚ
  e_ne_zero : e ≠ 0
  conic : p₀ ^ 2 = 17 * D.b * (1 - e) * (1 + 3 * e)
  branch :
    IsSquare ((D.theta : ℚ) * e) ∨
      ∃ lam : ℚ, lam ^ 2 ≠ 17 * D.b ∧
        IsSquare ((D.theta : ℚ) * e * (lam ^ 2 + 3 * (17 * D.b)) * (lam ^ 2 - 17 * D.b))

namespace SourceSquarefreePoleResidualData

variable {b : ℚ} (R : SourceSquarefreePoleResidualData b)

/-- Admissibility transfers from the pole input to the representative attached
to it. -/
theorem admissible (h : SourcePoleAdmissible b) : SourcePoleAdmissible R.D.b :=
  R.b_eq.symm ▸ h

/-- The square-class alternative, read on the auxiliary quantity `B (B - b²)`
instead of on its squarefree representative `θ`. -/
theorem branch_aux (haux : sourceZeroPrepAux R.D.b ≠ 0) :
    IsSquare (sourceZeroPrepAux R.D.b * R.e) ∨
      ∃ lam : ℚ, lam ^ 2 ≠ 17 * R.D.b ∧
        IsSquare (sourceZeroPrepAux R.D.b * R.e * (lam ^ 2 + 3 * (17 * R.D.b)) *
          (lam ^ 2 - 17 * R.D.b)) :=
  (sourceBranch_aux_iff R.D R.b_eq haux R.e).mpr R.branch

end SourceSquarefreePoleResidualData

/-- The minimal residual global input of the zero-preparation pole realization,
stated on the squarefree side. -/
def sourceSquarefreePoleRealizationResidual : Prop :=
  ∀ b : ℚ, SourcePoleAdmissible b → Nonempty (SourceSquarefreePoleResidualData b)

/-- **Reduction of prepared realization to the squarefree residual.**  Under the
residual input, every admissible pole input admits rational zero-preparation
coordinates `e p₀ q s` solving the two pole equations. -/
theorem sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual
    (h : sourceSquarefreePoleRealizationResidual) {b : ℚ} (hAdm : SourcePoleAdmissible b) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨R⟩ := h b hAdm
  have hRAdm : SourcePoleAdmissible R.D.b := R.admissible hAdm
  obtain ⟨e, p₀, q, s, heq⟩ :=
    (sourcePolePreparedRealization_iff_square_class R.D.b hRAdm.b_ne_zero
      hRAdm.b_ne_seventeen).mpr
      (Or.inr ⟨R.e, R.p₀, R.e_ne_zero, R.conic, R.branch_aux hRAdm.aux_ne_zero⟩)
  refine ⟨e, p₀, q, s, ?_⟩
  rw [← R.b_eq]
  exact heq

/-- **Converse: prepared coordinates on admissible inputs produce the squarefree
residual.**  The rational square class `IsSquare (17 b)` is excluded at every
admissible input by `sourceSeventeenMul_not_isSquare`. -/
theorem sourceSquarefreePoleRealizationResidual_of_prepared
    (h : ∀ b : ℚ, SourcePoleAdmissible b →
      ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s) :
    sourceSquarefreePoleRealizationResidual := by
  intro b hAdm
  obtain ⟨D, hDb⟩ := sourceSquarefreePoleData_exists hAdm.b_pos hAdm.b_lt
  have hDAdm : SourcePoleAdmissible D.b := hDb ▸ hAdm
  obtain ⟨e, p₀, q, s, heq⟩ := h D.b hDAdm
  have hsq := (sourcePolePreparedRealization_iff_square_class D.b hDAdm.b_ne_zero
    hDAdm.b_ne_seventeen).mp ⟨e, p₀, q, s, heq⟩
  have hv : ¬ IsSquare (17 * D.b) :=
    sourceSeventeenMul_not_isSquare D.b hDAdm.b_ne_zero hDAdm.b_sq_seventeen
  rcases hsq with hB | ⟨e', p₀', he', hconic, hbranch⟩
  · exact absurd hB hv
  · exact ⟨⟨D, hDb, e', p₀', he', hconic,
      (sourceBranch_aux_iff D rfl hDAdm.aux_ne_zero e').mp hbranch⟩⟩

/-- **The residual is exactly prepared realization on admissible inputs.** -/
theorem sourceSquarefreePoleRealizationResidual_iff_prepared :
    sourceSquarefreePoleRealizationResidual ↔
      ∀ b : ℚ, SourcePoleAdmissible b →
        ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s :=
  ⟨fun h _ hb => sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual h hb,
    sourceSquarefreePoleRealizationResidual_of_prepared⟩
/-! ### From the manuscript's hypothesis set to admissibility

The manuscript's prepared-realization premise assumes, in addition to the local
square conditions and valuation bounds, that the denominator of the pole input
is a square.  That extra assumption is exactly what removes negative odd
valuations, so it implies the exclusion used in `SourcePoleAdmissible`, and hence
the squarefree residual yields the manuscript's premise. -/

/-- A positive rational whose denominator is a square has no negative odd
`p`-adic valuations: if `vₚ(b) < 0` then `p` divides the denominator `k²`, hence
`p ∤ b.num`, and `vₚ(b) = -2 vₚ(k)` is even. -/
theorem sourceNot_neg_odd_padicValRat_of_den_sq {b : ℚ} {k : ℕ} (hk : b.den = k ^ 2)
    (p : ℕ) [Fact p.Prime] : ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b)) := by
  have hp : p.Prime := Fact.out
  rintro ⟨hlt, hodd⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_two, Nat.mul_zero] at hk
    exact absurd hk b.den_ne_zero
  -- `padicValRat` is `vₚ(num) - vₚ(den)`, and `vₚ(den) = 2 vₚ(k)`
  have hval : padicValRat p b = (padicValInt p b.num : ℤ) - 2 * (k.factorization p : ℤ) := by
    rw [padicValRat_def, hk, Nat.multiplicity_eq_factorization hp, Nat.factorization_pow,
      Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have hlt' : (padicValInt p b.num : ℤ) - 2 * (k.factorization p : ℤ) < 0 := by
    rw [← hval]; exact hlt
  have hnum : (0 : ℤ) ≤ (padicValInt p b.num : ℤ) := by positivity
  have hfac : 0 < k.factorization p := by omega
  have hpk : p ∣ k := (hp.dvd_iff_one_le_factorization hk0).mpr (by omega)
  -- `b.num` is coprime to `b.den = k²`, so `p ∤ b.num`
  have hcop : b.num.natAbs.Coprime k := by
    have h := Rat.reduced b
    rw [hk] at h
    exact h.coprime_dvd_right (show k ∣ k ^ 2 from ⟨k, by ring⟩)
  have hpnum : ¬ p ∣ b.num.natAbs := by
    intro hd
    have h1 : p ∣ Nat.gcd b.num.natAbs k := Nat.dvd_gcd hd hpk
    rw [hcop] at h1
    exact hp.not_dvd_one h1
  have hpnum' : ¬ (p : ℤ) ∣ b.num := by
    intro hd
    exact hpnum (by simpa using (Int.natAbs_dvd_natAbs.mpr hd))
  have hvz : padicValInt p b.num = 0 := padicValInt.eq_zero_of_not_dvd hpnum'
  rw [hvz] at hval
  have heven : Even (padicValRat p b) := by
    rw [hval]
    exact ⟨-(k.factorization p : ℤ), by ring⟩
  obtain ⟨a, ha⟩ := heven
  obtain ⟨c, hc⟩ := hodd
  omega

/-- The hypotheses of `sourcePolePreparedRealizationPremise` imply admissibility:
the denominator being a square supplies the exclusion of negative odd
valuations. -/
theorem sourcePoleAdmissible_of_hypotheses {b : ℚ} (hb0 : 0 < b) (hb17 : b < 17)
    (hden : ∃ k : ℕ, b.den = k ^ 2)
    (h2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (h3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (h17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) : SourcePoleAdmissible b where
  b_pos := hb0
  b_lt := hb17
  b_sq_two := h2
  b_sq_three := h3
  b_sq_seventeen := h17
  val_two := hv2
  val_three := hv3
  val_seventeen := hv17
  val_excl := by
    obtain ⟨k, hk⟩ := hden
    intro p _ _ _ _
    exact sourceNot_neg_odd_padicValRat_of_den_sq hk p

/-- **The squarefree residual implies the manuscript's prepared-realization
premise.**  This is the promised connection: the residual of
`sourceSquarefreePoleRealizationResidual` (a statement about squarefree
representatives that is not yet discharged) is exactly the extra arithmetic input
needed to obtain the source's zero-preparation coordinates at every admissible
pole input. -/
theorem sourcePolePreparedRealizationPremise_of_sourceSquarefreePoleRealizationResidual
    (h : sourceSquarefreePoleRealizationResidual) : sourcePolePreparedRealizationPremise := by
  intro b hb0 hb17 hden h2 h3 h17 hv2 hv3 hv17
  exact sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual h
    (sourcePoleAdmissible_of_hypotheses hb0 hb17 hden h2 h3 h17 hv2 hv3 hv17)
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
