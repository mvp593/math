/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactJacobianEstimate

/-!
# The unit-fibre estimate in its printed form, and the weakened retained input

This file re-derives the geometric-to-arithmetic step of
`SourceContactJacobianEstimate` from the analytic estimate in the form in which
the manuscript actually states it, and thereby weakens the retained input
`sourceModularUnitFiberInput`.

## What was assumed and what the manuscript prints

`SourceContactJacobianEstimate.sourceModularUnitFiberInput C₀` keeps, for every
`q` outside the four contact values of v45, a datum whose quaternionic branch
carries the *sharpened* unit-fibre estimate

  `h_F(J_H) ≤ (d_H/2) (log 6 + log N + 2 log d_H) − (g_H/2) log π`.

The printed source is weaker than this statement. `evaluation_of_differentials`
(v17) Corollary `cor:modularheight` states

  `h_F(J_H) ≤ (d_H/2) (log 12 + log N + 2 log d_H) + g_H log (2/√π)`,

and the multiplicity paper (`multiplicity_and_contact_heights`, v19,
proof of Theorem 5.1) uses exactly this printed form: it quotes the differential
evaluation, keeps the genus term `g_H log (2/√π)`, and feeds the comparison
`log 12 ≤ ℓ_R/2` (which is what `144 ≤ B_*` buys, not `log 6 ≤ ℓ_R/2`) plus
`g_H ≤ d_H` into `H_J = max 1 (h_F(J_H) + 3 g_H/2) ≤ 8 d_H ℓ_R`.

The two forms differ by `(d_H/2) log 2 + g_H log 2 ≥ 0`: the sharpened form is
strictly stronger, and the identity `log (2/√π) = log 2 − (1/2) log π`
(`sourceLog_genus_add_half_log_pi`) accounts for the whole difference.

## What is proved here

* §1: the arithmetic of the printed genus term, including the exact identity
  just displayed and its two monotonicity consequences.
* §2: the manuscript's numerical comparison. The printed estimate, together
  with `g_H ≤ d_H` and `144 ≤ R`, still gives `max 1 (h_F + 3 g_H/2) ≤ 8 d_H log R`
  and hence the `jacobian_height_le` field. The margin is comfortable:
  `5 d_H ℓ_R + d_H (log 2 + 3/2) ≤ 7.2 d_H ℓ_R ≤ 8 d_H ℓ_R`, so the constant `8`
  of the interface is not tight.
* §3: the weakened retained input `sourceModularUnitFiberManuscriptInput C₀`,
  whose quaternionic branch carries the printed estimate (with its explicit
  genus and the `2/√π` factor) instead of the sharpened one. It implies
  `sourceModularContactInput C₀`, hence the raw contact bound
  `h(q) ≤ 67 C₀ R² E(R) log R` and the five-contact height premise, with the
  same constant `C₀ = 210^300` and without reproving the numerical certificate.
* §4: the sharpened input implies the weakened one, so the new route subsumes
  `sourceModularContactInput_of_unitFiberInput`.

Nothing here is an axiom and there is no `sorry`. What remains unproved is
unchanged and is *not* hidden: for each `q` one must still supply the modular
realization (level `N`, character order `s`, character degree, multiplicity,
isogeny degree, and the isogeny-average field), the geometric comparison
`h(q) ≤ 2 h_F + 128`, and the printed differential-evaluation estimate itself.
Those are the genuinely unavailable geometric inputs; everything that is
arithmetic about them is proved here.
-/

namespace Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ## 1. The printed genus term `g log (2/√π)` -/

/-- `2/√π` is positive. -/
theorem sourceTwo_div_sqrt_pi_pos : (0 : ℝ) < 2 / Real.sqrt Real.pi := by
  have h := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- `√π ≤ 2`, because `π < 4`. -/
theorem sourceSqrt_pi_le_two : Real.sqrt Real.pi ≤ 2 := by
  nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_lt_four]

/-- `1 ≤ √π`, because `3 < π`. -/
theorem sourceOne_le_sqrt_pi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
  nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_gt_three]

/-- `2/√π ≤ 2`. -/
theorem sourceTwo_div_sqrt_pi_le_two : 2 / Real.sqrt Real.pi ≤ 2 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  linarith [sourceOne_le_sqrt_pi]

/-- `g log (2/√π) ≤ log 2` for `g ≤ 1`. -/
theorem sourceLog_two_div_sqrt_pi_le : Real.log (2 / Real.sqrt Real.pi) ≤ Real.log 2 := by
  refine Real.log_le_log sourceTwo_div_sqrt_pi_pos sourceTwo_div_sqrt_pi_le_two

/-- The printed factor `log (2/√π)` is nonnegative, because `2/√π ≥ 1`. -/
theorem sourceLog_two_div_sqrt_pi_nonneg : 0 ≤ Real.log (2 / Real.sqrt Real.pi) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  linarith [sourceSqrt_pi_le_two]

/-- **The exact difference between the printed and the sharpened genus terms:**
`log (2/√π) + (1/2) log π = log 2`. The sharpened estimate
`− (g/2) log π` therefore differs from the printed `+ g log (2/√π)` by exactly
`g log 2`. -/
theorem sourceLog_genus_add_half_log_pi :
    Real.log (2 / Real.sqrt Real.pi) + Real.log Real.pi / 2 = Real.log 2 := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
  have hlog : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
    Real.log_sqrt hπ.le
  rw [Real.log_div (by norm_num) hsqrt, hlog]
  ring

/-- **Absorbing the genus term.** With `0 ≤ g ≤ d` the printed genus
contribution is at most `d log 2`. This is the manuscript's "the genus is at
most `d_H`" step, in the printed normalization. -/
theorem sourceGenusLog_absorb {g d : ℝ} (hg0 : 0 ≤ g) (hgd : g ≤ d) :
    g * Real.log (2 / Real.sqrt Real.pi) ≤ d * Real.log 2 := by
  have hL0 := sourceLog_two_div_sqrt_pi_nonneg
  have hL2 := sourceLog_two_div_sqrt_pi_le
  have hd0 : (0 : ℝ) ≤ d := le_trans hg0 hgd
  calc g * Real.log (2 / Real.sqrt Real.pi)
      ≤ d * Real.log (2 / Real.sqrt Real.pi) := mul_le_mul_of_nonneg_right hgd hL0
    _ ≤ d * Real.log 2 := mul_le_mul_of_nonneg_left hL2 hd0

/-- **The printed estimate is weaker than the sharpened one.** The estimate of
`evaluation_of_differentials` Corollary `cor:modularheight` follows from the
sharpened unit-fibre estimate used in `sourceModularUnitFiberInput`, with slack
`(d/2) log 2 + g log 2`. -/
theorem sourceManuscriptEstimate_of_sharpEstimate {g d N hJ : ℝ}
    (hg0 : 0 ≤ g) (hd0 : 0 ≤ d)
    (hsharp : hJ ≤ d / 2 * (Real.log 6 + Real.log N + 2 * Real.log d) -
      g / 2 * Real.log Real.pi) :
    hJ ≤ d / 2 * (Real.log 12 + Real.log N + 2 * Real.log d) +
      g * Real.log (2 / Real.sqrt Real.pi) := by
  have hident := sourceLog_genus_add_half_log_pi
  have hgL : g * Real.log (2 / Real.sqrt Real.pi) =
      g * Real.log 2 - g * (Real.log Real.pi / 2) := by
    have h := congrArg (fun t => g * t) hident
    linarith
  have hlog12 : Real.log 12 = Real.log 6 + Real.log 2 := by
    rw [show (12 : ℝ) = 6 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ d / 2 * Real.log 2 := mul_nonneg (by linarith) hlog2
  have h2 : 0 ≤ g * Real.log 2 := mul_nonneg hg0 hlog2
  rw [hlog12, hgL]
  linarith

/-! ## 2. The manuscript's numerical comparison

The printed estimate and `g ≤ d_H` give `max 1 (h_F + 3 g_H/2) ≤ 8 d_H log R`
as soon as `C₀² ≤ R` and `144 ≤ R`. Everything except the printed estimate
itself is the degree chain of `SourceContactJacobianEstimate` §1. -/

/-- **`max 1 (h_F + 3 g_H/2) ≤ 8 d_H log R` from the printed estimate.** -/
theorem sourceUnitFiberHeight_le_manuscript {C₀ : ℝ} {Rnat N s : ℕ} {g d hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀R : C₀ ^ 2 ≤ (Rnat : ℝ)) (hR144 : 144 ≤ (Rnat : ℝ))
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * (Rnat : ℝ) ^ 2)
    (hrad : N.primeFactors ⊆ Rnat.primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ))
    (hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ (Rnat : ℝ))
    (hd : d = sourceModularDegree N s) (hg0 : 0 ≤ g) (hgd : g ≤ d)
    (hMS : hJ ≤ d / 2 * (Real.log 12 + Real.log (N : ℝ) + 2 * Real.log d) +
      g * Real.log (2 / Real.sqrt Real.pi)) :
    max 1 (hJ + 3 * g / 2) ≤ 8 * d * Real.log (Rnat : ℝ) := by
  set R : ℝ := (Rnat : ℝ) with hRdef
  set ℓ : ℝ := Real.log R with hℓdef
  have hR0 : (0 : ℝ) < R := by linarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    exact one_le_log_of_thirtysix_le (le_trans (by norm_num) hR144)
  have hdpos : (0 : ℝ) < d := by
    rw [hd]
    exact sourceModularDegree_pos hN hs
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hd]
    unfold sourceModularDegree
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs.ne')
    have hE1 : (1 : ℝ) ≤ sourceEulerFactor N := one_le_sourceEulerFactor N
    have hNs : (1 : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (N : ℝ) * (s : ℝ) := mul_le_mul hN1 hs1 (by norm_num) (by linarith)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * (s : ℝ) * sourceEulerFactor N :=
          mul_le_mul hNs hE1 (by norm_num) (by linarith)
  -- the degree chain `d ≤ C₀ R³`
  have hNle' : (N : ℝ) ≤ C₀ * R ^ 2 := by
    rw [hRdef]
    exact hNle
  have hdeg : sourceModularDegree N s ≤
      C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat := by
    simpa [hRdef] using sourceModularDegree_le_unitFiber hC₀.le hNle' hrad hsle
  have hR2nn : (0 : ℝ) ≤ C₀ * R ^ 2 := by positivity
  have hdR3 : d ≤ C₀ * R ^ 3 := by
    rw [hd]
    have h1 : C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤
        C₀ * R ^ 2 * R := by
      calc C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat
          = C₀ * R ^ 2 * ((sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat) := by
            ring
        _ ≤ C₀ * R ^ 2 * R := mul_le_mul_of_nonneg_left hUE hR2nn
    calc sourceModularDegree N s
        ≤ C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat := hdeg
      _ ≤ C₀ * R ^ 2 * R := h1
      _ = C₀ * R ^ 3 := by ring
  -- the three logarithmic comparisons
  have hlogd : Real.log d ≤ 7 / 2 * ℓ := by
    have hsq : d ^ 2 ≤ R ^ 7 := by
      have h1 : d ^ 2 ≤ (C₀ * R ^ 3) ^ 2 := pow_le_pow_left₀ hdpos.le hdR3 2
      have h2 : (C₀ * R ^ 3) ^ 2 ≤ R ^ 7 := by
        have hR6 : (0 : ℝ) ≤ R ^ 6 := by positivity
        have hstep : C₀ ^ 2 * R ^ 6 ≤ R * R ^ 6 :=
          mul_le_mul_of_nonneg_right hC₀R hR6
        calc (C₀ * R ^ 3) ^ 2 = C₀ ^ 2 * R ^ 6 := by ring
          _ ≤ R * R ^ 6 := hstep
          _ = R ^ 7 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < d ^ 2) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog' : 2 * Real.log d ≤ 7 * ℓ := by
      rw [hℓdef]
      simpa using hlog
    linarith
  have hlogN : Real.log (N : ℝ) ≤ 5 / 2 * ℓ := by
    have hsq : (N : ℝ) ^ 2 ≤ R ^ 5 := by
      have h1 : (N : ℝ) ^ 2 ≤ (C₀ * R ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hNle' 2
      have h2 : (C₀ * R ^ 2) ^ 2 ≤ R ^ 5 := by
        have hR4 : (0 : ℝ) ≤ R ^ 4 := by positivity
        have hstep : C₀ ^ 2 * R ^ 4 ≤ R * R ^ 4 :=
          mul_le_mul_of_nonneg_right hC₀R hR4
        calc (C₀ * R ^ 2) ^ 2 = C₀ ^ 2 * R ^ 4 := by ring
          _ ≤ R * R ^ 4 := hstep
          _ = R ^ 5 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog' : 2 * Real.log (N : ℝ) ≤ 5 * ℓ := by
      rw [hℓdef]
      simpa using hlog
    linarith
  have hlog12 : Real.log 12 ≤ ℓ / 2 := by
    have h := log_twelve_le_half_log (R := R) hR144
    rwa [hℓdef]
  -- the main estimate
  have hgenus := sourceGenusLog_absorb hg0 hgd
  have hlog2 : Real.log 2 ≤ 0.7 :=
    le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hmain : hJ + 3 * g / 2 ≤ 5 * d * ℓ + (d * Real.log 2 + 3 * d / 2) := by
    have hsum : Real.log 12 + Real.log (N : ℝ) + 2 * Real.log d ≤
        ℓ / 2 + 5 / 2 * ℓ + 2 * (7 / 2 * ℓ) := by linarith
    have hstep := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d / 2)
    have heq : d / 2 * (ℓ / 2 + 5 / 2 * ℓ + 2 * (7 / 2 * ℓ)) = 5 * d * ℓ := by ring
    have hstep' : d / 2 * (Real.log 12 + Real.log (N : ℝ) + 2 * Real.log d) ≤ 5 * d * ℓ := by
      rw [← heq]
      exact hstep
    have hg32 : 3 * g / 2 ≤ 3 * d / 2 := by linarith
    linarith
  have hfin : hJ + 3 * g / 2 ≤ 8 * d * ℓ := by
    have hdl2 : d * Real.log 2 ≤ d * 0.7 := mul_le_mul_of_nonneg_left hlog2 hdpos.le
    have hstep : (0 : ℝ) ≤ d * (3 * ℓ - 11 / 5) :=
      mul_nonneg hdpos.le (by linarith)
    nlinarith [hmain, hdl2, hstep]
  have hone : (1 : ℝ) ≤ 8 * d * ℓ := by nlinarith [hd1, hℓ1]
  simpa [hℓdef, hRdef] using max_le hone hfin

/-- The bound in the form of the `jacobian_height_le` field, from the printed
estimate. -/
theorem sourceJacobianHeight_le_of_manuscript {C₀ : ℝ} {Rnat N s : ℕ} {g d hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀R : C₀ ^ 2 ≤ (Rnat : ℝ)) (hR144 : 144 ≤ (Rnat : ℝ))
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * (Rnat : ℝ) ^ 2)
    (hrad : N.primeFactors ⊆ Rnat.primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ))
    (hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ (Rnat : ℝ))
    (hd : d = sourceModularDegree N s) (hg0 : 0 ≤ g) (hgd : g ≤ d)
    (hMS : hJ ≤ d / 2 * (Real.log 12 + Real.log (N : ℝ) + 2 * Real.log d) +
      g * Real.log (2 / Real.sqrt Real.pi)) :
    hJ ≤ 8 * d * Real.log (Rnat : ℝ) :=
  le_trans
    (le_trans (le_add_of_nonneg_right (by linarith : (0 : ℝ) ≤ 3 * g / 2)) (le_max_right _ _))
    (sourceUnitFiberHeight_le_manuscript hC₀ hC₀R hR144 hN hs hNle hrad hsle hUE hd hg0 hgd hMS)

/-- **The printed estimate at the contact cutoff** `R = B_* M₅(q)`, with the
explicit constant `C₀ = 210^300`: the certificate `C₀² ≤ B_*` supplies
`C₀² ≤ R`, and `144 ≤ B_*` supplies both `144 ≤ R` and `log 12 ≤ log R / 2`. -/
theorem sourceJacobianHeight_le_of_manuscript_cutoff {C₀ : ℝ} {q : ℚ} {N s : ℕ} {g hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300)
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
    (hrad : N.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex
      (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
    (hg0 : 0 ≤ g) (hgd : g ≤ sourceModularDegree N s)
    (hMS : hJ ≤ sourceModularDegree N s / 2 *
        (Real.log 12 + Real.log (N : ℝ) + 2 * Real.log (sourceModularDegree N s)) +
      g * Real.log (2 / Real.sqrt Real.pi)) :
    hJ ≤ 8 * sourceModularDegree N s *
      Real.log ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) := by
  set Rnat : ℕ := sourceCutoffProduct * sourceContactOddRadical q with hRnatdef
  set R : ℝ := (Rnat : ℝ) with hRdef
  have hpos := sourceContactOddRadical_pos q
  have hM1 : (1 : ℕ) ≤ sourceContactOddRadical q := Nat.one_le_iff_ne_zero.mpr hpos.ne'
  have hRcast : R = (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) := by
    rw [hRdef, hRnatdef]
    push_cast
    ring
  have hBle : (sourceCutoffProduct : ℝ) ≤ R := by
    rw [hRcast]
    calc (sourceCutoffProduct : ℝ) = (sourceCutoffProduct : ℝ) * 1 := by ring
      _ ≤ (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (by positivity)
  have hR144 : 144 ≤ R := le_trans sourceCutoffProduct_ge_144 hBle
  have hC₀R : C₀ ^ 2 ≤ R := by
    have h1 : C₀ ^ 2 ≤ ((210 : ℝ) ^ 300) ^ 2 := pow_le_pow_left₀ hC₀.le hC₀2 2
    have h2 : ((210 : ℝ) ^ 300) ^ 2 ≤ (sourceCutoffProduct : ℝ) :=
      sourceCutoffProduct_ge_constant_sq
    linarith
  have hNle' : (N : ℝ) ≤ C₀ * R ^ 2 := by
    rw [hRcast]
    exact hNle
  have hrad' : N.primeFactors ⊆ Rnat.primeFactors := by
    rw [hRnatdef]
    exact hrad
  have hsle' : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ) := by
    rw [hRnatdef]
    exact hsle
  have hRnat3 : 3 ≤ Rnat := by
    rw [hRnatdef]
    exact le_trans three_le_sourceCutoffProduct (Nat.le_mul_of_pos_right _ hpos)
  have hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ R := by
    rw [hRdef]
    exact sourceCharacterUnitIndex_mul_eulerFactor_le hRnat3
  have key := sourceJacobianHeight_le_of_manuscript (Rnat := Rnat) (N := N) (s := s)
    (g := g) (d := sourceModularDegree N s) (hJ := hJ)
    hC₀ hC₀R hR144 hN hs hNle' hrad' hsle' hUE rfl hg0 hgd hMS
  rw [← hRcast]
  exact key

/-! ## 3. The weakened retained input

The retained input with the *printed* unit-fibre estimate in place of the
sharpened one. Its quaternionic branch keeps the genus variable, the genus bound
`g ≤ d_H` and the printed factor `g log (2/√π)`; only the sharpened `log 6`,
`− (g/2) log π` form of `SourceContactShapeUnitFiber` is replaced. -/

/-- `SourceContactShape` with the `jacobian_height_le` field replaced by the
printed estimate of `evaluation_of_differentials` Corollary `cor:modularheight`
and the genus bound. -/
inductive SourceContactShapeManuscript (C₀ : ℝ) (q : ℚ) (faltingsHeight : ℝ) : Type
  | cm (height_le : faltingsHeight ≤
      854 * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)))
  | quaternionic
      (jacobianHeight : ℝ)
      (multiplicity : ℕ) (multiplicity_pos : 0 < multiplicity)
      (characterOrder : ℕ) (characterOrder_pos : 0 < characterOrder)
      (characterOrder_twoPower : ∃ k : ℕ, characterOrder = 2 ^ k)
      (characterOrder_dvd_index : characterOrder ∣
        sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q))
      (characterDegree : ℕ)
      (characterDegree_le : characterDegree ≤ 2 * multiplicity)
      (characterOrder_totient_le : characterOrder.totient ≤ characterDegree)
      (level : ℕ) (level_pos : 0 < level)
      (level_le : (level : ℝ) ≤
        C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
      (level_radical :
        level.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
      (kernelDegree : ℕ) (kernelDegree_pos : 0 < kernelDegree)
      (kernelDegree_le : (kernelDegree : ℝ) ≤ 1152 *
        (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
      (genus : ℝ) (genus_zero : 0 ≤ genus)
      (genus_le_degree : genus ≤ (level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)
      (unitFiber_le : jacobianHeight ≤
        ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level) / 2 *
          (Real.log 12 + Real.log (level : ℝ) +
            2 * Real.log ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)) +
        genus * Real.log (2 / Real.sqrt Real.pi))
      (isogeny_average : faltingsHeight ≤ jacobianHeight / (multiplicity : ℝ) +
        8 * (32 * Real.log 14 + Real.log (kernelDegree : ℝ) +
          Real.log (max 1 (max (Real.log (kernelDegree : ℝ))
            (jacobianHeight / (multiplicity : ℝ))))))

/-- The printed shape yields the shape of `SourceContactShape`, with the
`jacobian_height_le` field derived from the printed estimate. -/
noncomputable def SourceContactShapeManuscript.toShape {C₀ : ℝ} {q : ℚ}
    {faltingsHeight : ℝ} (hC₀ : 0 < C₀) (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300)
    (h : SourceContactShapeManuscript C₀ q faltingsHeight) :
    SourceContactShape C₀ q faltingsHeight := by
  cases h with
  | cm hle => exact SourceContactShape.cm hle
  | quaternionic jH m mpos co copos cotp codi cd cdl cotl lvl lpos lple lrad kd kdpos kdle
      g g0 gld ufl ia =>
    have hUpos : 0 < sourceCharacterUnitIndex
        (sourceCutoffProduct * sourceContactOddRadical q) :=
      sourceCharacterUnitIndex_pos _
    have hsle : (co : ℝ) ≤
        (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ) := by
      have h := Nat.le_of_dvd hUpos codi
      exact_mod_cast h
    refine SourceContactShape.quaternionic jH m mpos co copos cotp codi cd cdl cotl
      lvl lpos lple lrad kd kdpos kdle ?_ ia
    exact sourceJacobianHeight_le_of_manuscript_cutoff hC₀ hC₀2 lpos copos
      lple lrad hsle g0
      (by simpa [sourceModularDegree] using gld)
      (by simpa [sourceModularDegree] using ufl)

/-- The modular-realization datum with the printed shape. -/
structure SourceContactRealizationManuscript (C₀ : ℝ) (q : ℚ) where
  /-- Faltings height of the surface attached to `q`. -/
  faltingsHeight : ℝ
  /-- The geometric comparison of the contact height with the Faltings height. -/
  geometric_le : Height.logHeight₁ q ≤ 2 * max 0 faltingsHeight + 128
  /-- The Arakelov shape, with the printed estimate in place of the
  `jacobian_height_le` field. -/
  shape : SourceContactShapeManuscript C₀ q faltingsHeight

/-- **The weakened retained input.** Same as `sourceModularUnitFiberInput`, but
the analytic estimate is the printed one of
`evaluation_of_differentials` Corollary `cor:modularheight`. -/
def sourceModularUnitFiberManuscriptInput (C₀ : ℝ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
    Nonempty (SourceContactRealizationManuscript C₀ q)

/-- The weakened input implies the retained modular input. -/
theorem sourceModularContactInput_of_manuscriptInput {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberManuscriptInput C₀) :
    sourceModularContactInput C₀ := by
  intro q h0 h1 h2401 h32
  obtain ⟨r⟩ := h q h0 h1 h2401 h32
  exact ⟨{ faltingsHeight := r.faltingsHeight
           geometric_le := r.geometric_le
           shape := r.shape.toShape hC₀ hC₀2 }⟩

/-- **The raw contact bound from the weakened input.** For `C₀ ≥ 10^4` (in
particular `C₀ = 210^300`) every rational outside the four contact values
satisfies `h(q) ≤ 67 C₀ R² E(R) log R`, `R = B_* M₅(q)`. -/
theorem sourceRawContactBound_of_manuscriptInput {C₀ : ℝ} (hC₀ : 10000 ≤ C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberManuscriptInput C₀) :
    sourceRawContactBound C₀ :=
  sourceRawContactBound_of_modularContactInput hC₀
    (sourceModularContactInput_of_manuscriptInput (by linarith) hC₀2 h)

/-- **The five-contact height premise from the weakened input and the finite
certificate**, at the source's constant `C₀ = 210^300`. -/
theorem sourceContactHeightPremise_of_manuscriptInput'
    (h : sourceModularUnitFiberManuscriptInput ((210 : ℝ) ^ 300))
    (hcert : sourceContactQuadraticConstant ((210 : ℝ) ^ 300) <
      sourceContactDyadic 221231) :
    sourceContactHeightPremise :=
  sourceContactHeightPremise_of_rawContactBound _ (by positivity)
    (sourceRawContactBound_of_manuscriptInput tenThousand_le_210_pow_300
      (le_refl ((210 : ℝ) ^ 300)) h) hcert

/-! ## 4. The sharpened input implies the weakened one -/

/-- **The sharpened retained input implies the weakened one.** Each quaternionic
branch of `SourceContactShapeUnitFiber` yields the printed estimate of
`SourceContactShapeManuscript` by `sourceManuscriptEstimate_of_sharpEstimate`;
the remaining fields are unchanged. -/
theorem sourceModularUnitFiberManuscriptInput_of_sharpInput {C₀ : ℝ}
    (h : sourceModularUnitFiberInput C₀) :
    sourceModularUnitFiberManuscriptInput C₀ := by
  intro q h0 h1 h2401 h32
  obtain ⟨r⟩ := h q h0 h1 h2401 h32
  refine ⟨{ faltingsHeight := r.faltingsHeight,
             geometric_le := r.geometric_le,
             shape := ?_ }⟩
  cases r.shape with
  | cm hle => exact SourceContactShapeManuscript.cm hle
  | quaternionic jH m mpos co copos cotp codi cd cdl cotl lvl lpos lple lrad kd kdpos kdle
      g g0 gld ufl ia =>
    have hd0 : (0 : ℝ) ≤ (lvl : ℝ) * (co : ℝ) * sourceEulerFactor lvl := by
      have hE := sourceEulerFactor_nonneg lvl
      positivity
    exact SourceContactShapeManuscript.quaternionic jH m mpos co copos cotp codi cd cdl cotl
      lvl lpos lple lrad kd kdpos kdle g g0 gld
      (sourceManuscriptEstimate_of_sharpEstimate g0 hd0 (by
        simpa using ufl)) ia

/-- **Composite form.** The sharpened retained input yields the raw contact bound
directly through the printed estimate; this route is the one of
`sourceModularContactInput_of_unitFiberInput` with a strictly weaker analytic
hypothesis. -/
theorem sourceRawContactBound_of_unitFiberInput {C₀ : ℝ} (hC₀ : 10000 ≤ C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberInput C₀) :
    sourceRawContactBound C₀ :=
  sourceRawContactBound_of_manuscriptInput hC₀ hC₀2
    (sourceModularUnitFiberManuscriptInput_of_sharpInput h)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
