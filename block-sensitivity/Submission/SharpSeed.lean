/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.OAI.Combinatorics.Sensitivity.ConstructedSeed
import Submission.OAI.Combinatorics.Sensitivity.PowerAmplification

namespace OAI.Paper320.SharpSeed

/-!
# Parametrised sharp four-profile finite-seed certificate

A *parametrised* exact integer four-profile recurrence iteration
(definitions `stepProfile` / `iterateProfile`), a generic monotonicity /
domination lemma (`profile_le_iterate`), and a concrete finite-seed
certificate (`sharp_seed_bounds`) for the upstream tower + OR construction
with coefficients `(tc, gS, gJ, sink) = (16, 3, 3, 1)`, parameters
`M = 10^6`, `r = 1000 = ⌈√M⌉`, depth `d = 11`, initial level `L = d + 2 = 13`.

The concrete profile is computed by iterating the *recurrence arithmetic
only* (small kernel `decide` lemmas, one per stage, chunked); no `decide`
is ever applied to the tower function itself, and there is no
`native_decide`.  The exponent comparison is certified in integer form as
`A^501 < B^250`, i.e. `log B / log A > 501/250 = 2.004`
(numerically `log B / log A ≈ 2.00956`; the crude upstream bound
`2 * (d+2) * M^(d+1)` would give only `≈ 2.000`).

Honest scope note: the upstream coefficients `(16, 3)` are *fixed* by the
upstream `GoodLabeling` (cardinality-16 condition) and the upstream
recursive profile lemmas behind `tower_four_recurrences`.  Generalising
those to free `(tc, gS)` would require re-proving the recursive lemmas for
a parametrised labeling condition; that is not done here.  Instead the
recurrence *iteration* (`stepProfile`) is fully parametrised in
`(a, r, tc, gS, gJ, sink)`, and the instantiation uses the upstream
coefficients.  No budget hypothesis (`hbudget`) is used: direct iteration
of the four recurrences needs none.
-/

/-- One exact integer step of the four-profile recurrence.

Parameters: `a` is the out-degree coefficient (`M^2` upstream), `r` the
label count, `tc` the target-candidate coefficient (`16` upstream),
`gS`/`gJ` the gate-candidate coefficients (`3` upstream), and `sink`
the coefficient of `S1` in the zero-side side recurrence (`1` upstream).

Input profile is `(S0, S1, J0, J1)`; output is the next profile. -/
def stepProfile (a r tc gS gJ sink : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (tc * p.1 + sink * p.2.1 + gS * p.2.2.2,
   a * p.1 + r * p.2.1,
   tc * p.1 + gJ * p.2.2.2,
   a * p.2.2.1 + r * p.2.1)

/-- `n`-fold iteration of `stepProfile` from an initial profile. -/
def iterateProfile (a r tc gS gJ sink : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => p
  | n + 1 => stepProfile a r tc gS gJ sink (iterateProfile a r tc gS gJ sink p n)

/-- **Generic sharp iteration bound (parametrised).**  Any literal profiles
`S J` satisfying the four recurrences with coefficients
`(a, r, tc, gS, gJ, sink)` and bounded initially by the literal profile
`p₀ = (L₀, L₁, L₂, L₃)` are bounded at every stage `n ≤ d` by the exact
integer iteration `iterateProfile … p₀ n`.  This is the sharp replacement
for the crude `2L`-type quantitative bounds: no real-variable
normalisation and no budget hypothesis are involved. -/
theorem profile_le_iterate {a r tc gS gJ sink d : ℕ} {p₀ : ℕ × ℕ × ℕ × ℕ}
    (S J : ℕ → Bool → ℕ)
    (hS₀ : S 0 false ≤ p₀.1) (hS₁ : S 0 true ≤ p₀.2.1)
    (hJ₀ : J 0 false ≤ p₀.2.2.1) (hJ₁ : J 0 true ≤ p₀.2.2.2)
    (hstepS₀ : ∀ n < d, S (n + 1) false ≤ tc * S n false + sink * S n true + gS * J n true)
    (hstepS₁ : ∀ n < d, S (n + 1) true ≤ a * S n false + r * S n true)
    (hstepJ₀ : ∀ n < d, J (n + 1) false ≤ tc * S n false + gJ * J n true)
    (hstepJ₁ : ∀ n < d, J (n + 1) true ≤ a * J n false + r * S n true) :
    ∀ n ≤ d,
      S n false ≤ (iterateProfile a r tc gS gJ sink p₀ n).1 ∧
      S n true ≤ (iterateProfile a r tc gS gJ sink p₀ n).2.1 ∧
      J n false ≤ (iterateProfile a r tc gS gJ sink p₀ n).2.2.1 ∧
      J n true ≤ (iterateProfile a r tc gS gJ sink p₀ n).2.2.2 := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨hS₀, hS₁, hJ₀, hJ₁⟩
  | succ n ih =>
    have hnd : n < d := by omega
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc S (n + 1) false
          ≤ tc * S n false + sink * S n true + gS * J n true := hstepS₀ n hnd
        _ ≤ tc * (iterateProfile a r tc gS gJ sink p₀ n).1
            + sink * (iterateProfile a r tc gS gJ sink p₀ n).2.1
            + gS * (iterateProfile a r tc gS gJ sink p₀ n).2.2.2 := by gcongr
        _ = (iterateProfile a r tc gS gJ sink p₀ (n + 1)).1 := rfl
    · calc S (n + 1) true
          ≤ a * S n false + r * S n true := hstepS₁ n hnd
        _ ≤ a * (iterateProfile a r tc gS gJ sink p₀ n).1
            + r * (iterateProfile a r tc gS gJ sink p₀ n).2.1 := by gcongr
        _ = (iterateProfile a r tc gS gJ sink p₀ (n + 1)).2.1 := rfl
    · calc J (n + 1) false
          ≤ tc * S n false + gJ * J n true := hstepJ₀ n hnd
        _ ≤ tc * (iterateProfile a r tc gS gJ sink p₀ n).1
            + gJ * (iterateProfile a r tc gS gJ sink p₀ n).2.2.2 := by gcongr
        _ = (iterateProfile a r tc gS gJ sink p₀ (n + 1)).2.2.1 := rfl
    · calc J (n + 1) true
          ≤ a * J n false + r * S n true := hstepJ₁ n hnd
        _ ≤ a * (iterateProfile a r tc gS gJ sink p₀ n).2.2.1
            + r * (iterateProfile a r tc gS gJ sink p₀ n).2.1 := by gcongr
        _ = (iterateProfile a r tc gS gJ sink p₀ (n + 1)).2.2.2 := rfl

/-! ## Concrete seed: `M = 10^6`, `r = 1000`, depth `d = 11`, `L = 13`

The exact iterated profile (recurrence arithmetic only, one kernel
`decide` per stage — chunked).  Stage values were computed independently
in Python from the same recurrence and agree. -/

namespace Concrete

/-- Exact profile after stage 0. -/
def p0 : ℕ × ℕ × ℕ × ℕ := (13, 13000000, 0, 0)

/-- Exact profile after stage 1. -/
def p1 : ℕ × ℕ × ℕ × ℕ := (13000208, 13013000000000, 208, 13000000000)

/-- Exact profile after stage 2. -/
def p2 : ℕ × ℕ × ℕ × ℕ :=
  (13052208003328, 13013221000000000000, 39208003328, 13221000000000000)

/-- Exact profile after stage 3. -/
def p3 : ℕ × ℕ × ℕ × ℕ :=
  (13053092835328053248, 13065221224328000000000000, 39871835328053248, 52221224328000000000000)

/-- Exact profile after stage 4. -/
def p4 : ℕ × ℕ × ℕ × ℕ :=
  (13222093746797365248851968, 13066158056552381248000000000000, 156872522469365248851968,
    52937056552381248000000000000)

/-- Exact profile after stage 5. -/
def p5 : ℕ × ℕ × ℕ × ℕ :=
  (13225180779709473749843981631488, 13235159904853917630099968000000000000,
    159022723157092501843981631488, 169938680525917630099968000000000000)

/-- Exact profile after stage 6. -/
def p6 : ℕ × ℕ × ℕ × ℕ :=
  (13745187549324145871979869503706103808, 13238415939614327667474081599488000000000000,
    510027644470228241879901503706103808, 172257883061946419474081599488000000000000)

/-- Exact profile after stage 7. -/
def p7 : ℕ × ℕ × ℕ × ℕ :=
  (13755409511800956112230278075864059297660928, 13758425965263760199647343585305591808000000000000,
    516993572186628444756196476376059297660928, 523266060409842569547375585305591808000000000000)

/-- Exact profile after stage 8. -/
def p8 : ℕ × ℕ × ℕ × ℕ :=
  (15328444233045476723587266025671581056948762574848,
    13769167937766219872429925419449364889468928000000000000,
    1570018267781716523939922440365989248948762574848,
    530751998151892204955843819961364889468928000000000000)

/-- Exact profile after stage 9. -/
def p9 : ℕ × ℕ × ℕ × ℕ :=
  (15361669187329625214925034275589870303172623180201197568,
    15342213400983242943459695951091030421838231502848000000000000,
    1592501249563405342495108856140505413703695180201197568,
    1583787435719482743812352365785438613838231502848000000000000)

/-- Exact profile after stage 10. -/
def p10 : ℕ × ℕ × ℕ × ℕ :=
  (20093821494848688448900191848995755701277776773362883219161088,
    15377011400730608457868493971540961333594461411704045568000000000000,
    4751608093865445505440495897904725279439545270514883219161088,
    1607843462964388585438568552091596444125533411704045568000000000000)

/-- Exact profile after stage 11 (final). -/
def p11 : ℕ × ℕ × ℕ × ℕ :=
  (20200863290767691793199382030885334598062282091244556078131506577408,
    20109198506249419057358060342967296662611371234774587264729088000000000000,
    4823851890037083335330888059344373264467820679540510510131506577408,
    4766985105266176113898364391876266240773139731926587264729088000000000000)

/-- The exact sensitivity bound `A = max (M * S0) S1` at stage 11
(the `M * S0` branch is the larger one). -/
def A : ℕ := 20200863290767691793199382030885334598062282091244556078131506577408000000

/-- The exact block-sensitivity lower bound `B = M^2 * (2*M^2+1)^11`. -/
def B : ℕ :=
  2048000000011264000000028160000000042240000000042240000000029568000000014784000000005280000000001320000000000220000000000022000000000001000000000000

-- Chunked kernel `decide` certificate of the recurrence arithmetic only.
-- Each lemma is a single `stepProfile` application on explicit numerals.

theorem step_p0 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p0 = p1 := by decide
theorem step_p1 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p1 = p2 := by decide
theorem step_p2 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p2 = p3 := by decide
theorem step_p3 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p3 = p4 := by decide
theorem step_p4 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p4 = p5 := by decide
theorem step_p5 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p5 = p6 := by decide
theorem step_p6 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p6 = p7 := by decide
theorem step_p7 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p7 = p8 := by decide
theorem step_p8 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p8 = p9 := by decide
theorem step_p9 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p9 = p10 := by decide
theorem step_p10 : stepProfile (1000000 ^ 2) 1000 16 3 3 1 p10 = p11 := by decide

/-- The iterated profile at stage 11 is `p11`, assembled from the chunked
step lemmas (no `decide` over the whole 11-fold iteration). -/
theorem iterate_eleven :
    iterateProfile (1000000 ^ 2) 1000 16 3 3 1 (13, 13 * 1000000, 0, 0) 11 = p11 := by
  have h0 : ((13, 13 * 1000000, 0, 0) : ℕ × ℕ × ℕ × ℕ) = p0 := by decide
  rw [h0]
  have e1 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 1 = p1 := step_p0
  have e2 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 2 = p2 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 1) = p2
    rw [e1]; exact step_p1
  have e3 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 3 = p3 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 2) = p3
    rw [e2]; exact step_p2
  have e4 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 4 = p4 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 3) = p4
    rw [e3]; exact step_p3
  have e5 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 5 = p5 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 4) = p5
    rw [e4]; exact step_p4
  have e6 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 6 = p6 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 5) = p6
    rw [e5]; exact step_p5
  have e7 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 7 = p7 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 6) = p7
    rw [e6]; exact step_p6
  have e8 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 8 = p8 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 7) = p8
    rw [e7]; exact step_p7
  have e9 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 9 = p9 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 8) = p9
    rw [e8]; exact step_p8
  have e10 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 10 = p10 := by
    show stepProfile (1000000 ^ 2) 1000 16 3 3 1
      (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 9) = p10
    rw [e9]; exact step_p9
  show stepProfile (1000000 ^ 2) 1000 16 3 3 1
    (iterateProfile (1000000 ^ 2) 1000 16 3 3 1 p0 10) = p11
  rw [e10]; exact step_p10

/-- `A` is the `max (M * S0) S1` of the final profile `p11`. -/
theorem A_eq : A = max (1000000 * p11.1) p11.2.1 := by decide

/-- `B` is `M^2 * (2*M^2+1)^11` for `M = 10^6`. -/
theorem B_eq : B = 1000000 ^ 2 * (2 * 1000000 ^ 2 + 1) ^ 11 := by decide

set_option exponentiation.threshold 1000 in
/-- **Exponent certificate (kernel `decide`, recurrence numerals only):**
`A^501 < B^250`.  For `A > 1` this is equivalent (taking logs) to
`501 * log A < 250 * log B`, i.e. `log B / log A > 501/250 = 2.004`. -/
theorem exponent_gap : A ^ 501 < B ^ 250 := by decide

/-- `A > 1` (for the logarithmic exponent). -/
theorem one_lt_A : 1 < A := by decide

/-- `A^2 < B` (the strict quadratic gap needed for power amplification). -/
theorem A_sq_lt_B : A ^ 2 < B := by decide

end Concrete

/-! ## Sharp profile bounds for the tower construction -/

/-- **Sharp tower profile bounds.**  Direct iteration of the four upstream
recurrences (`tower_four_recurrences`) gives, at every stage `n ≤ d`, the
exact bounds `iterateProfile (M^2) r 16 3 3 1 (d+2, (d+2)*M, 0, 0) n` for
the literal tower side/joint sensitivities.  No budget hypothesis is
needed (contrast `construction_profiles`, which uses the crude
quantitative bound).  Proof: the generic `profile_le_iterate` applied to
the upstream initial-family bounds. -/
theorem sharp_profile_bounds {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    ∀ n ≤ d,
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).1 ∧
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) n).2.2.2 := by
  have hstep (n : ℕ) (hn : n < d) := tower_four_recurrences T A (constructionBase d M)
    (d + 1) n (by omega) hr (construction_base_nested d M)
  apply profile_le_iterate
    (S := towerSide T.toTournament A.label (constructionBase d M) (d + 1))
    (J := towerJoint T.toTournament A.label (constructionBase d M) (d + 1))
    (p₀ := (d + 2, (d + 2) * M, 0, 0))
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_zero d M
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_one d M
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M false).le
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M true).le
  · intro n hn; simpa using (hstep n hn).2.2.1
  · intro n hn; exact (hstep n hn).1
  · intro n hn; exact (hstep n hn).2.2.2
  · intro n hn; exact (hstep n hn).2.1

/-- Sharp terminal sensitivity-at bounds from `sharp_profile_bounds`
(mirroring `terminalPredicate_sensitivityAt`, but sharp and budget-free). -/
theorem sharp_terminalPredicate_sensitivityAt {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    (∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).1) ∧
    (∀ x, terminalPredicate d T A x = true →
      sensitivityAt (terminalPredicate d T A) x ≤
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).2.1) := by
  have hs := sharp_profile_bounds d T A hr d (le_refl d)
  have he : d + 1 - d = 1 := by omega
  simp only [towerSide] at hs
  rw [he] at hs
  exact ⟨fun x hx => (sensitivityAt_le_sideSensitivity _ false 0 x hx).trans hs.1,
    fun x hx => (sensitivityAt_le_sideSensitivity _ true 0 x hx).trans hs.2.1⟩

/-- Sharp final sensitivity bound:
`sensitivity (finalBoolean …) ≤ max (M * S0) S1` for the exact iterated
profile at stage `d`. -/
theorem sharp_finalBoolean_sensitivity {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    sensitivity (finalBoolean d T A) ≤
      max (M * (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).1)
        (iterateProfile (M ^ 2) r 16 3 3 1 (d + 2, (d + 2) * M, 0, 0) d).2.1 := by
  obtain ⟨h₀, h₁⟩ := sharp_terminalPredicate_sensitivityAt d T A hr
  have h := sensitivity_orCopies_le (K := Fin M) (terminalPredicate d T A) _ _ h₀ h₁
  simpa only [finalBoolean, Fintype.card_fin] using h

/-! ## The concrete finite-seed certificate -/

/-- **The sharp seed theorem.**  For the upstream tower + OR construction
with `M = 10^6`, `r = 1000 = ⌈√M⌉`, depth `d = 11` (so `L = d + 2 = 13`),
there is a Boolean function `f` on `Fin n → Bool` (the reindexed
`finalBoolean`) with

* `f (fun _ => false) = false`, `0 < n`, `f` nonconstant,
* `sensitivity f ≤ A` for the explicit numeral `A` above
  (`A = max (M * S0) S1`, `S` the exact 11-stage iterated profile —
  strictly sharper than the crude `2 * 13 * M^12`),
* `B ≤ blockSensitivityAt f (fun _ => false)` for the explicit numeral
  `B = M^2 * (2*M^2+1)^11`,
* `A^501 < B^250` (kernel-certified exponent `501/250 = 2.004`;
  numerically `log B / log A ≈ 2.00956`). -/
theorem sharp_seed_bounds :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < n ∧ f (fun _ => false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ Concrete.A ∧
      Concrete.B ≤ blockSensitivityAt f (fun _ => false) ∧
      Concrete.A ^ 501 < Concrete.B ^ 250 := by
  have hM : (0 : ℕ) < 1000000 := by norm_num
  have hr : (0 : ℕ) < Nat.ceil (Real.sqrt (1000000 : ℝ)) :=
    construction_label_count_pos hM
  obtain ⟨A⟩ := regular_goodLabeling_exists (show 3 ≤ 1000000 by norm_num)
  -- `√(10^6) = 1000` exactly, so the label count is `1000`.  (Two cast
  -- forms occur: `Real.sqrt ((1000000 : ℕ) : ℝ)` in `A` (from
  -- `regular_goodLabeling_exists`) and `Real.sqrt (1000000 : ℝ)` in `hr`
  -- (from `construction_label_count_pos`); handle both.)
  have hsqrtA : Nat.ceil (Real.sqrt ((1000000 : ℕ) : ℝ)) = 1000 := by
    rw [show ((1000000 : ℕ) : ℝ) = (1000 : ℝ) ^ 2 by norm_num]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    simp
  have hsqrtR : Nat.ceil (Real.sqrt (1000000 : ℝ)) = 1000 := by
    rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    simp
  rw [hsqrtA] at A
  rw [hsqrtR] at hr
  have hs0 : sensitivity (finalWitness 11 (regularCyclicTournament 1000000) A) ≤
      max (1000000 * (iterateProfile (1000000 ^ 2) 1000 16 3 3 1
          (11 + 2, (11 + 2) * 1000000, 0, 0) 11).1)
        (iterateProfile (1000000 ^ 2) 1000 16 3 3 1
          (11 + 2, (11 + 2) * 1000000, 0, 0) 11).2.1 := by
    rw [finalWitness, sensitivity_reindex]
    exact sharp_finalBoolean_sensitivity 11 (regularCyclicTournament 1000000) A hr
  have hs : sensitivity (finalWitness 11 (regularCyclicTournament 1000000) A) ≤ Concrete.A := by
    refine hs0.trans ?_
    have h11 : iterateProfile (1000000 ^ 2) 1000 16 3 3 1
        (11 + 2, (11 + 2) * 1000000, 0, 0) 11 = Concrete.p11 :=
      Concrete.iterate_eleven
    rw [Concrete.A_eq, h11]
  have hb : Concrete.B ≤ blockSensitivityAt
      (finalWitness 11 (regularCyclicTournament 1000000) A) (fun _ => false) := by
    rw [Concrete.B_eq]
    exact finalWitness_blockSensitivity 11 (regularCyclicTournament 1000000) A hr
  have hbp : 0 < Concrete.B := by
    rw [Concrete.B_eq]; positivity
  have hnc : ∃ x y, finalWitness 11 (regularCyclicTournament 1000000) A x ≠
      finalWitness 11 (regularCyclicTournament 1000000) A y :=
    nonconstant_of_blockSensitivityAt_pos _ _ (hbp.trans_le hb)
  exact ⟨constructionDimension 11 1000000 1000,
    finalWitness 11 (regularCyclicTournament 1000000) A,
    constructionDimension_pos hM hr,
    finalWitness_zero 11 _ A hr, hnc, hs, hb, Concrete.exponent_gap⟩

/-- **Logarithmic exponent form.**  From `sharp_seed_bounds`, the upstream
`power_amplification` (with `α = log B / log A`) gives a family with
`(sensitivity : ℝ) ^ α ≤ blockSensitivityAt (·) (fun _ => false)` and
`501/250 < α` (in fact `α ≈ 2.00956`, certified by `A^501 < B^250`). -/
theorem sharp_seed_exponent_gt :
    ∃ α : ℝ, (501 : ℝ) / 250 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ, 1 ≤ m →
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤
            (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop := by
  obtain ⟨n, f, hn, hf, hnc, hs, hb, hgap⟩ := sharp_seed_bounds
  obtain ⟨hα2, hall, hlim⟩ := power_amplification f hf Concrete.A Concrete.B
    hs hb Concrete.one_lt_A Concrete.A_sq_lt_B
  have hα : (501 : ℝ) / 250 < Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ) := by
    have hA1 : (1 : ℝ) < Concrete.A := by exact_mod_cast Concrete.one_lt_A
    have hlogA : (0 : ℝ) < Real.log (Concrete.A : ℝ) := Real.log_pos hA1
    apply (lt_div_iff₀ hlogA).mpr
    have hgapR : (Concrete.A : ℝ) ^ 501 < (Concrete.B : ℝ) ^ 250 := by
      exact_mod_cast hgap
    have h1 : Real.log ((Concrete.A : ℝ) ^ 501) < Real.log ((Concrete.B : ℝ) ^ 250) :=
      Real.log_lt_log (by positivity) hgapR
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    -- h1 : 501 * log A < 250 * log B; goal: (501/250) * log A < log B.
    linarith
  refine ⟨Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ), hα, _,
    fun m => iterateFin f m, ?_, hlim⟩
  intro m _
  obtain ⟨hn', hzero, hnc', hpow, _⟩ := hall m
  exact ⟨hn', hzero, hnc', hpow⟩

end OAI.Paper320.SharpSeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
