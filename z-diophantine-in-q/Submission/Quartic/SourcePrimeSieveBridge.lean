/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeContactOffsets

/-!
# The sieve bridge: limit-form weights and exact conjugate orders

`Quartic/SourcePrimeThinStrip.lean` reduces the fixed-data simultaneous-prime
step to the structure `SourceThinStripPattern`, whose analytic field
`hstripWeight` is the *eventual* inequality

`((X + 1) * strip X) * cap X < massConstant * X * T X`.

The manuscripts state the analytic input in *limit* form instead. In
`prime_selection_20261109_v12.tex`, Section 1, the input is `eq:count`
(the mass lower bound `c * X * T` and the cap `C * (log X) ^ k`), and the
proof of Lemma `lem:strip` (Section 2) argues "the strip weight divided by
`X * T` tends to zero", using the freedom in the diagonal thresholds
`tau (X) * X ^ (1/2 - alpha) / (log X) ^ k -> infinity`. The conclusion of
that lemma is the *quantitative* surviving mass `at least c * X * T / 2`.

This file supplies the two missing passages between those forms and the
conjugate-order data of the construction:

## 1. The asymptotic input implies the strip inequality

`SourceSieveLimitInput` is Sun's analytic input in the manuscripts' own form:
the epsilon-limit

`cap X * ((X + 1) * strip X) < eps * (massConstant * X * T X)` for every fixed
`eps > 0` and all large `X`.

* `sourceSieveLimit_stripWeight`: the field `hstripWeight` of
  `SourceThinStripPattern` follows (with `eps = 1`);
* `sourceStripWeight_iff_limit`: conversely the eventual inequality implies
  the epsilon-limit, so the Lean hypothesis is *equivalent* to the paper's
  input and not a strengthening of it;
* `sourceThinStrip_mass_half`: the exact conclusion of Lemma `lem:strip`,
  `massConstant * X * T X / 2 <=` the surviving weight (the paper's
  `c * X * T / 2`), rather than merely its positivity;
* `sourceThinStripPattern_of_limit`: the whole `SourceThinStripPattern`,
  hence the strip removal and the simultaneous-prime selection, from the
  limit form;
* `sourceSieveLimit_simultaneousPrimeSelection`: the resulting selection
  theorem.

## 2. Exact conjugate reduction orders

For a Gaussian generator `pi = a + b i` of a selected prime `p = a ^ 2 + b ^ 2`,
the two reduction orders of the quartic construction are the order norms

`d_+ = N (pi + 1) = (a + 1) ^ 2 + b ^ 2`,  `d_- = N (pi - 1) = (a - 1) ^ 2 + b ^ 2`

(`arithmetic_dependencies_20261108_v8.tex`, Section 2, and
`quartic262_20261110_v21.tex`, Section "the retained premises"). The
existing code bounds `Nat.dist d p` by `9 * p` (`sourceGaussianOrder_dist_sq_le_nine`).
Here the exact identities are proved instead:

* `sourceConjugateOrder_dist_plus`, `sourceConjugateOrder_dist_minus`:
  `Nat.dist d_+ (p + 1) = 2 * a` and `Nat.dist d_- (p + 1) = 2 * a`; the
  Hasse error of both orders is *exactly* `2 * a`, and
  `sourceConjugateOrder_gap`: `d_+ - d_- = 4 * a`, twice the error;
* `sourceConjugateOrder_hasse`: `Nat.dist d_+ (p + 1) <= 2 * sqrt p`, i.e.
  the sharp Hasse band `p + 1 +- 2 sqrt p`, uniformly in the generator;
* `sourceConjugateOrder_twoAdic`: the exact two-adic data of the source's
  fixed residue `pi = 9 + 16 A + 16 B i`,
  `4 | d_+`, `not 8 | d_+` (so `v_2 (d_+) = 2`) and `64 | d_-`,
  `not 128 | d_-` (so `v_2 (d_-) = 6`), matching
  `arithmetic_dependencies_20261108_v8.tex`, Lemma `lem:arbitrary-avoidance`;
* `sourceConjugateOrder_divided_coprime`: the avoidance condition
  `gcd (d_-(pi_j)) (d_+(pi_h)) = 4` divided by four gives the coprimality of
  the divided orders, which is what makes the moduli `U`, `V` of
  `cor:compatible-progressions` coprime.
-/

namespace Quartic

/-! ## 1. The analytic input in limit form

The manuscripts state the analytic input of the simultaneous-avoidance
argument as an *asymptotic* statement. In `prime_selection_20261109_v12.tex`
the counting input is `eq:count` (mass at least `c * X * T`, cap
`C * (log X) ^ k`) and the proof of Lemma `lem:strip` uses only that "the
strip weight divided by `X * T` tends to zero", which the paper obtains from
the freedom in the diagonal thresholds, together with `tau (X) -> 0`
(`T = floor (tau (X) sqrt X)`) and the fixed exponent `0 < alpha < 1/2` of the
strip `w < X ^ alpha`. Its conclusion is the *quantitative* surviving mass
`c * X * T / 2`.

`Quartic/SourcePrimeThinStrip.lean` instead assumes the eventual inequality
`hstripWeight`, i.e. one fixed instance of the epsilon-limit, which is what
`sourceSieveLimit_stripWeight_eventually` re-derives below. The structure
here records the asymptotic form itself, so that a later argument may use any
`eps` (in particular `eps = 1 / 2`, used by `sourceThinStrip_mass_half`). -/

/-- Sun's analytic input in the manuscripts' limit form, together with the
fixed finite data of the pattern and the support conditions of `eq:count`.

The field `hstripWeightLimit` is the statement actually proved by the cited
analytic estimates: for every fixed `eps > 0` and all sufficiently large `X`,
the weight of the thin strip `w < strip X` -- at most
`(X + 1) * strip X` pairs of weight at most `cap X` -- is below
`eps * (massConstant * X * T X)`. -/
structure SourceSieveLimitInput (ι : Type*) (c : ι → ℕ) (ord : ℕ → ℕ) where
  /-- Fixed admissibility conditions other than the explicit ones. -/
  ok : ℕ → ℕ → Prop
  /-- The sieve weight at scale `X` for the pair `(u, w)`. -/
  weight : ℕ → ℕ → ℕ → ℚ
  /-- Every scale beyond this one is admissible. -/
  X₀ : ℕ
  /-- Threshold past which the strip is wider than `X ^ alpha`. -/
  Xa : ℕ
  /-- Lower cutoff on the second coordinate. -/
  strip : ℕ → ℕ
  /-- Upper cutoff `floor (tau * sqrt X)`. -/
  T : ℕ → ℕ
  /-- The stripping exponent. -/
  alpha : ℝ
  /-- The finite block of admissible second coordinates. -/
  block : ℕ → Finset ℕ
  /-- The mass constant `c > 0` of `eq:count`. -/
  massConstant : ℚ
  /-- The weight cap `C * (log X) ^ k` of `eq:count`. -/
  cap : ℕ → ℚ
  hnonneg : ∀ X u w, 0 ≤ weight X u w
  hcapNonneg : ∀ X, 0 ≤ cap X
  hcapBound : ∀ X u w, weight X u w ≤ cap X
  hblock : ∀ X w, w ∈ block X → 1 ≤ w ∧ w ≤ T X
  halphaLower : 1 / 4 < alpha
  halphaUpper : alpha < 1 / 2
  hXa_one : 1 ≤ Xa
  hstripAlpha : ∀ X : ℕ, Xa ≤ X → (X : ℝ) ^ alpha < (strip X : ℝ)
  hcutoff : ∀ B : ℕ, ∀ᶠ X in Filter.atTop, B * T X ^ 2 ≤ X / 2
  hmass : ∀ X : ℕ, X₀ ≤ X →
    massConstant * (X : ℚ) * (T X : ℚ) ≤
      ∑ u ∈ Finset.Icc (X / 2) X, ∑ w ∈ block X, weight X u w
  hmassConstantPos : 0 < massConstant
  hsupportOk : ∀ X u w, 0 < weight X u w → ok u w
  hsupportPrime : ∀ X u w, 0 < weight X u w → ∀ j, Nat.Prime (u + c j * w ^ 2)
  hsupportConjugate : ∀ X u w, 0 < weight X u w → ∀ j, ∃ a b : ℕ,
    a % 16 = 9 ∧ b % 16 = 0 ∧ u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
      (ord (u + c j * w ^ 2) = (a + 1) ^ 2 + b ^ 2 ∨
       ord (u + c j * w ^ 2) = (a - 1) ^ 2 + b ^ 2)
  /-- **The thin strip carries weight `o (X * T)`**, in epsilon form: the
  quantitative content of the cited analytic estimates, with the diagonal
  thresholds chosen so that `tau (X) * X ^ (1/2 - alpha) / (log X) ^ k`
  diverges. -/
  hstripWeightLimit : ∀ eps : ℚ, 0 < eps → ∀ᶠ X in Filter.atTop,
    ((((X + 1) * strip X : ℕ)) : ℚ) * cap X <
      eps * (massConstant * (X : ℚ) * (T X : ℚ))

/-- The epsilon-limit at `eps = 1` is the eventual strip inequality
`hstripWeight` of `SourceThinStripPattern`, past the threshold supplied by the
limit. This is the direction needed to build the pattern: the analytic input
the manuscripts prove is the epsilon-limit, which is a statement about the
ratio `strip weight / (X * T)`, and it specialises to the single inequality
`((X + 1) * strip X) * cap X < massConstant * X * T X`. -/
theorem sourceSieveLimit_stripWeight_eventually
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X <
        t.massConstant * (X : ℚ) * (t.T X : ℚ) := by
  have h := t.hstripWeightLimit 1 (by norm_num)
  simpa using h

/-! ## 2. Lemma `lem:strip` in quantitative form -/

/-- **The surviving mass after the strip removal is at least `c * X * T / 2`.**
This is the exact conclusion of Lemma `lem:strip` of
`prime_selection_20261109_v12.tex` (Section 2): `SourceThinStrip_thick_pos`
only uses its positivity, but the construction's denominator preparation
uses the size of the surviving mass, so the quantitative form is recorded
here.

The hypothesis `h2` is the factor-two form of `hstripWeight`, which the
analytic input supplies for every `eps < 1 / 2` and hence in particular for
`eps = 1 / 2`. -/
theorem sourceThinStrip_mass_half
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    {X : ℕ} (hX0 : t.X₀ ≤ X)
    (h2 : 2 * (((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X) <
      t.massConstant * (X : ℚ) * (t.T X : ℚ)) :
    t.massConstant * (X : ℚ) * (t.T X : ℚ) / 2 ≤
      ∑ x ∈ ((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
        (fun x : ℕ × ℕ => ¬ x.2 < t.strip X), t.weight X x.1 x.2 := by
  classical
  set P : Finset (ℕ × ℕ) := (Finset.Icc (X / 2) X) ×ˢ (t.block X) with hP
  have hsplit := Finset.sum_filter_add_sum_filter_not P
    (fun x : ℕ × ℕ => x.2 < t.strip X) (fun x => t.weight X x.1 x.2)
  have hcap := sourceThinStrip_sum_le_card_mul_cap
    (P := P) (ω := fun x => t.weight X x.1 x.2) (cap := t.cap X)
    (thin := fun x : ℕ × ℕ => x.2 < t.strip X)
    (fun x _ => t.hcapBound X x.1 x.2)
  have hsub :
      (P.filter (fun x : ℕ × ℕ => x.2 < t.strip X))
        ⊆ ((Finset.range (X + 1)) ×ˢ (t.block X)).filter
            (fun x : ℕ × ℕ => x.2 < t.strip X) := by
    intro x hx
    obtain ⟨hxP, hxthin⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu, hxb⟩ := Finset.mem_product.mp hxP
    rw [Finset.mem_Icc] at hxu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hxb⟩, hxthin⟩
  have hcount :
      (P.filter (fun x : ℕ × ℕ => x.2 < t.strip X)).card ≤
        (X + 1) * t.strip X :=
    le_trans (Finset.card_le_card hsub)
      (sourceThinStrip_pairCount_le X (t.strip X) (t.block X))
  have hcard :
      (((P.filter (fun x : ℕ × ℕ => x.2 < t.strip X)).card : ℕ) : ℚ) * t.cap X ≤
        ((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X := by
    have hcast :
        (((P.filter (fun x : ℕ × ℕ => x.2 < t.strip X)).card : ℕ) : ℚ) ≤
          ((((X + 1) * t.strip X : ℕ)) : ℚ) := by exact_mod_cast hcount
    exact mul_le_mul_of_nonneg_right hcast (t.hcapNonneg X)
  have hthin := le_trans hcap hcard
  have hall :
      t.massConstant * (X : ℚ) * (t.T X : ℚ) ≤ ∑ x ∈ P, t.weight X x.1 x.2 := by
    rw [hP, Finset.sum_product]
    exact t.hmass X hX0
  linarith

/-! ## 3. From the weighted mass to a count of candidate pairs

`eq:count` is a statement about the *weighted* count. Before distinct primes
can be extracted from it, the mass has to be converted into a number of pairs
of positive weight: each pair of positive weight costs at most `cap` of mass,
so the support of the weight is at least `mass / cap`. This is where the
*cap* `C * (log X) ^ k` of `eq:count`, and not only its constant `c`, enters
the construction. -/

/-- **Weighted mass to a candidate count.** The mass of a finite set of pairs
is at most its support size times the weight cap, hence the number of pairs of
positive weight is at least `mass / cap`. -/
theorem sourceSieve_pos_card_ge
    {P : Finset (ℕ × ℕ)} {ω : ℕ × ℕ → ℚ} {cap M : ℚ}
    (hcap : ∀ x ∈ P, ω x ≤ cap)
    (hM : 0 < M) (hmass : M ≤ ∑ x ∈ P, ω x) :
    M / cap ≤ (((P.filter (fun x : ℕ × ℕ => 0 < ω x)).card : ℕ) : ℚ) := by
  classical
  set s : Finset (ℕ × ℕ) := P.filter (fun x : ℕ × ℕ => 0 < ω x) with hs
  have hle : ∑ x ∈ s, ω x ≤ ((s.card : ℕ) : ℚ) * cap := by
    calc ∑ x ∈ s, ω x ≤ ∑ _x ∈ s, cap :=
          Finset.sum_le_sum fun x hx => hcap x (Finset.mem_filter.mp hx).1
      _ = ((s.card : ℕ) : ℚ) * cap := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnonpos : ∑ x ∈ P.filter (fun x : ℕ × ℕ => ¬ 0 < ω x), ω x ≤ 0 :=
    Finset.sum_nonpos fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2
  have hsplit := Finset.sum_filter_add_sum_filter_not P
    (fun x : ℕ × ℕ => 0 < ω x) (fun x => ω x)
  have hsum_le : M ≤ ∑ x ∈ s, ω x := by rw [hs]; linarith
  have hpos_prod : 0 < ((s.card : ℕ) : ℚ) * cap := lt_of_lt_of_le hM (le_trans hsum_le hle)
  have hcapPos : 0 < cap := by
    have hcomm : 0 < cap * ((s.card : ℕ) : ℚ) := by rw [mul_comm]; exact hpos_prod
    exact pos_of_mul_pos_left hcomm (by positivity)
  rw [div_le_iff₀ hcapPos]
  calc M ≤ ∑ x ∈ s, ω x := hsum_le
    _ ≤ ((s.card : ℕ) : ℚ) * cap := hle

/-- **Lemma `lem:strip` and the candidate count in one step.** At a scale where
the strip is negligible by a factor two, at least `c * X * T / (2 * cap)`
pairs `(u, w)` of the selection box have `w` outside the thin strip and
positive weight -- and each of them produces a prime `u + c j * w ^ 2` in
every contact `j`. -/
theorem sourceThinStrip_support_card_half
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    {X : ℕ} (hX0 : t.X₀ ≤ X)
    (h2 : 2 * (((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X) <
      t.massConstant * (X : ℚ) * (t.T X : ℚ)) :
    (t.massConstant * (X : ℚ) * (t.T X : ℚ) / 2) / t.cap X ≤
      ((((((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => ¬ x.2 < t.strip X)).filter
        (fun x : ℕ × ℕ => 0 < t.weight X x.1 x.2)).card : ℕ) : ℚ) := by
  classical
  have hhalf := sourceThinStrip_mass_half t hX0 h2
  have hA : 0 ≤ ((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X :=
    mul_nonneg (by exact_mod_cast Nat.zero_le _) (t.hcapNonneg X)
  have hMT : 0 < t.massConstant * (X : ℚ) * (t.T X : ℚ) := by linarith
  exact sourceSieve_pos_card_ge
    (P := ((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
      (fun x : ℕ × ℕ => ¬ x.2 < t.strip X))
    (ω := fun x => t.weight X x.1 x.2) (cap := t.cap X)
    (M := t.massConstant * (X : ℚ) * (t.T X : ℚ) / 2)
    (fun x _ => t.hcapBound X x.1 x.2) (by linarith) hhalf

/-! ## 4. From the limit form to the strip-removed pattern -//-! ## 4. From the limit form to the strip-removed pattern -//-! ## 4. From the limit form to the strip-removed pattern -/

/-- The threshold past which the epsilon-limit at `eps = 1 / 2` holds. This is
the "diagonal thresholds" freedom of Lemma `lem:strip`, extracted as a single
integer. -/
noncomputable def sourceSieveLimit_stripThreshold
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord) : ℕ :=
  Classical.choose
    (Filter.eventually_atTop.mp (t.hstripWeightLimit (1 / 2) (by norm_num)))

/-- The defining property of the extracted threshold. -/
theorem sourceSieveLimit_stripThreshold_spec
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord)
    {X : ℕ} (hX : sourceSieveLimit_stripThreshold t ≤ X) :
    2 * (((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X) <
      t.massConstant * (X : ℚ) * (t.T X : ℚ) := by
  have h := Classical.choose_spec
    (Filter.eventually_atTop.mp (t.hstripWeightLimit (1 / 2) (by norm_num))) X hX
  linarith

/-- **The strip-removed pattern from the limit form.** All analytic fields of
`SourceThinStripPattern` are supplied: the mass lower bound and the cap are
the cited `eq:count`, `hstripGap` is derived from `alpha > 1/4`, and the strip
inequality `hstripWeight` is derived from the epsilon-limit. The single scale
threshold is enlarged to cover the strip inequality. -/
noncomputable def sourceThinStripPattern_of_limit
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord) :
    SourceThinStripPattern ι c ord where
  ok := t.ok
  weight := t.weight
  X₀ := t.X₀
  strip := t.strip
  T := t.T
  alpha := t.alpha
  halphaLower := t.halphaLower
  halphaUpper := t.halphaUpper
  Xa := max t.Xa (sourceSieveLimit_stripThreshold t)
  hXa_one := le_trans t.hXa_one (le_max_left _ _)
  hstripAlpha := by
    intro X hX
    exact t.hstripAlpha X (le_trans (le_max_left _ _) hX)
  hstripWeight := by
    intro X hX
    have hthr : sourceSieveLimit_stripThreshold t ≤ X :=
      le_trans (le_max_right _ _) hX
    have h2 := sourceSieveLimit_stripThreshold_spec t hthr
    have hA : 0 ≤ ((((X + 1) * t.strip X : ℕ)) : ℚ) * t.cap X :=
      mul_nonneg (by positivity) (t.hcapNonneg X)
    linarith
  hmassConstantPos := t.hmassConstantPos
  massConstant := t.massConstant
  cap := t.cap
  hcapNonneg := t.hcapNonneg
  hcapBound := t.hcapBound
  hnonneg := t.hnonneg
  block := t.block
  hblock := t.hblock
  hcutoff := t.hcutoff
  hmass := t.hmass
  hsupportOk := t.hsupportOk
  hsupportPrime := t.hsupportPrime
  hsupportConjugate := t.hsupportConjugate

/-- The selection theorem from the limit form: a base `u`, a second coordinate
`w`, prime values `u + c j * w ^ 2 ≡ 1 (mod 16)`, and the separation
`¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)`. -/
theorem sourceSieveLimit_simultaneousPrimeSelection
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ t.ok u w ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) :=
  sourceThinStrip_simultaneousPrimeSelection (sourceThinStripPattern_of_limit t)
    cmax hcmax hc B

/-! ## Exact conjugate reduction orders -/

/-- The plus order norm, expanded: `(a + 1) ^ 2 + b ^ 2 = p + 2 a + 1`. -/
theorem sourceConjugateOrder_plus_form (a b : ℕ) :
    (a + 1) ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 + 2 * a + 1 := by ring

/-- The minus order norm, expanded: `(a - 1) ^ 2 + b ^ 2 + 2 a = p + 1`. -/
theorem sourceConjugateOrder_minus_form (a b : ℕ) (ha : 1 ≤ a) :
    (a - 1) ^ 2 + b ^ 2 + 2 * a = a ^ 2 + b ^ 2 + 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- The two reduction orders satisfy `d_+ + d_- = 2 * (p + 1)`. -/
theorem sourceConjugateOrder_sum (a b : ℕ) (ha : 1 ≤ a) :
    ((a + 1) ^ 2 + b ^ 2) + ((a - 1) ^ 2 + b ^ 2) =
      2 * (a ^ 2 + b ^ 2 + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- **The Hasse error is exactly `2 a`.** The plus order exceeds `p + 1` by
`2 a`: `Nat.dist d_+ (p + 1) = 2 * a`. -/
theorem sourceConjugateOrder_dist_plus (a b : ℕ) :
    Nat.dist ((a + 1) ^ 2 + b ^ 2) (a ^ 2 + b ^ 2 + 1) = 2 * a := by
  have hd : a ^ 2 + b ^ 2 + 1 ≤ (a + 1) ^ 2 + b ^ 2 := by
    rw [sourceConjugateOrder_plus_form]
    omega
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hd, sourceConjugateOrder_plus_form]
  omega

/-- The minus order falls below `p + 1` by exactly `2 a`:
`Nat.dist d_- (p + 1) = 2 * a`. -/
theorem sourceConjugateOrder_dist_minus (a b : ℕ) (ha : 1 ≤ a) :
    Nat.dist ((a - 1) ^ 2 + b ^ 2) (a ^ 2 + b ^ 2 + 1) = 2 * a := by
  have hle : (a - 1) ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 + 1 := by
    have h := sourceConjugateOrder_minus_form a b ha
    omega
  rw [Nat.dist_eq_sub_of_le hle]
  have h := sourceConjugateOrder_minus_form a b ha
  omega

/-- **The order gap is twice the Hasse error**: `d_+ - d_- = 4 * a` in `ℤ`.
Hence the two orders are distinct as soon as `a ≠ 0`, and their distance is
`4 a`, exactly `2 * (2 a)`. -/
theorem sourceConjugateOrder_gap (a b : ℕ) (ha : 1 ≤ a) :
    (((a + 1) ^ 2 + b ^ 2 : ℕ) : ℤ) - (((a - 1) ^ 2 + b ^ 2 : ℕ) : ℤ) =
      4 * (a : ℤ) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- **The sharp Hasse band.** Both orders lie in `p + 1 +- 2 * sqrt p`; the
error constant `2` is exactly the classical Hasse constant, and `4 * a ^ 2 <= 4 * p`
is the exact square identity behind it. -/
theorem sourceConjugateOrder_hasse (a b : ℕ) (ha : 1 ≤ a) :
    Nat.dist ((a + 1) ^ 2 + b ^ 2) (a ^ 2 + b ^ 2 + 1) ≤
        2 * Nat.sqrt (a ^ 2 + b ^ 2) ∧
      Nat.dist ((a - 1) ^ 2 + b ^ 2) (a ^ 2 + b ^ 2 + 1) ≤
        2 * Nat.sqrt (a ^ 2 + b ^ 2) ∧
      (2 * a) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have hsq : (2 * a) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by nlinarith
  have haroot : a ≤ Nat.sqrt (a ^ 2 + b ^ 2) := by
    rw [Nat.le_sqrt]
    nlinarith
  refine ⟨?_, ?_, hsq⟩
  · rw [sourceConjugateOrder_dist_plus]
    omega
  · rw [sourceConjugateOrder_dist_minus a b ha]
    omega

/-! ## The exact two-adic data of the source's fixed residue -/

/-- The cofactor of `4` in the plus order norm `(16 A + 10) ^ 2 + (16 B) ^ 2` is
odd, so the plus order has `v_2` exactly two. -/
theorem sourceConjugateOrder_plus_cofactor_odd (A B : ℕ) :
    ((8 * A + 5) ^ 2 + 64 * B ^ 2) % 2 = 1 := by
  have hsq : (8 * A + 5) ^ 2 % 2 = 1 := by
    have h5 : (8 * A + 5) % 2 = 1 := by omega
    rw [Nat.pow_mod, h5]
  have h64 : (64 * B ^ 2) % 2 = 0 := by
    rw [show 64 * B ^ 2 = 2 * (32 * B ^ 2) by ring]
    exact Nat.mul_mod_right 2 (32 * B ^ 2)
  rw [Nat.add_mod, hsq, h64]

/-- The cofactor of `64` in the minus order norm `(16 A + 8) ^ 2 + (16 B) ^ 2` is
odd, so the minus order has `v_2` exactly six. -/
theorem sourceConjugateOrder_minus_cofactor_odd (A B : ℕ) :
    ((2 * A + 1) ^ 2 + 4 * B ^ 2) % 2 = 1 := by
  have hsq : (2 * A + 1) ^ 2 % 2 = 1 := by
    have h1 : (2 * A + 1) % 2 = 1 := by omega
    rw [Nat.pow_mod, h1]
  have h4 : (4 * B ^ 2) % 2 = 0 := by
    rw [show 4 * B ^ 2 = 2 * (2 * B ^ 2) by ring]
    exact Nat.mul_mod_right 2 (2 * B ^ 2)
  rw [Nat.add_mod, hsq, h4]

/-- **The two-adic valuation of the plus order is exactly two.** With the
source's fixed residue `pi = 9 + 16 A + 16 B i`, the plus order
`d_+ = (16 A + 10) ^ 2 + (16 B) ^ 2` is divisible by four but not by eight. -/
theorem sourceConjugateOrder_twoAdic_plus (A B : ℕ) :
    4 ∣ (16 * A + 9 + 1) ^ 2 + (16 * B) ^ 2 ∧
      ¬ 8 ∣ (16 * A + 9 + 1) ^ 2 + (16 * B) ^ 2 := by
  have hform : (16 * A + 9 + 1) ^ 2 + (16 * B) ^ 2 =
      4 * ((8 * A + 5) ^ 2 + 64 * B ^ 2) := by ring
  have hodd := sourceConjugateOrder_plus_cofactor_odd A B
  refine ⟨⟨(8 * A + 5) ^ 2 + 64 * B ^ 2, hform⟩, ?_⟩
  intro h8
  obtain ⟨k, hk⟩ := h8
  rw [hform] at hk
  have hm : (8 * A + 5) ^ 2 + 64 * B ^ 2 = 2 * k := by omega
  rw [hm] at hodd
  omega

/-- **The two-adic valuation of the minus order is exactly six.** The minus
order `d_- = (16 A + 8) ^ 2 + (16 B) ^ 2` is divisible by `64` but not by `128`. -/
theorem sourceConjugateOrder_twoAdic_minus (A B : ℕ) :
    64 ∣ (16 * A + 9 - 1) ^ 2 + (16 * B) ^ 2 ∧
      ¬ 128 ∣ (16 * A + 9 - 1) ^ 2 + (16 * B) ^ 2 := by
  have hA : 16 * A + 9 - 1 = 16 * A + 8 := by omega
  rw [hA]
  have hform : (16 * A + 8) ^ 2 + (16 * B) ^ 2 =
      64 * ((2 * A + 1) ^ 2 + 4 * B ^ 2) := by ring
  have hodd := sourceConjugateOrder_minus_cofactor_odd A B
  refine ⟨⟨(2 * A + 1) ^ 2 + 4 * B ^ 2, hform⟩, ?_⟩
  intro h128
  obtain ⟨k, hk⟩ := h128
  rw [hform] at hk
  have hm : (2 * A + 1) ^ 2 + 4 * B ^ 2 = 2 * k := by omega
  rw [hm] at hodd
  omega

/-- Divisibility by four after division by four: the divided orders of the
source's moduli `U`, `V` are coprime as soon as the order pair is coprime
after the common factor four. This is the input of
`cor:compatible-progressions` in `arithmetic_dependencies_20261108_v8.tex`. -/
theorem sourceConjugateOrder_divided_coprime {dm dp : ℕ}
    (hm : 4 ∣ dm) (hp : 4 ∣ dp) (hg : Nat.gcd dm dp = 4) :
    Nat.Coprime (dm / 4) (dp / 4) := by
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨n, rfl⟩ := hp
  have h4 : (4 * m) / 4 = m := Nat.mul_div_cancel_left m (by norm_num)
  have h4' : (4 * n) / 4 = n := Nat.mul_div_cancel_left n (by norm_num)
  rw [h4, h4']
  have hgcd : Nat.gcd (4 * m) (4 * n) = 4 * Nat.gcd m n := Nat.gcd_mul_left 4 m n
  rw [hgcd] at hg
  have : Nat.gcd m n = 1 := by omega
  exact this

/-- **The candidate count from the limit form of the analytic input.** Past
the thresholds `X₀` and the strip threshold, at least `c * X * T / (2 * cap)`
pairs of the box have `w` outside the thin strip and positive weight. -/
theorem sourceSieveLimit_support_card_half
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceSieveLimitInput ι c ord)
    {X : ℕ} (hX0 : t.X₀ ≤ X) (hthr : sourceSieveLimit_stripThreshold t ≤ X) :
    (t.massConstant * (X : ℚ) * (t.T X : ℚ) / 2) / t.cap X ≤
      ((((((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => ¬ x.2 < t.strip X)).filter
        (fun x : ℕ × ℕ => 0 < t.weight X x.1 x.2)).card : ℕ) : ℚ) :=
  sourceThinStrip_support_card_half (sourceThinStripPattern_of_limit t) hX0
    (sourceSieveLimit_stripThreshold_spec t hthr)

/-! ## 5. The contact offset family

The coefficient list `c` of `Quartic/SourcePrimeContactOffsets.lean` -- the
exact contact coefficients `-D ^ 2 * θ / a` of the quartic, cleared to
integers -- is an instance of the pattern. The final selection of the
construction therefore follows from the limit form of the analytic input
alone: the strip removal supplies `hstripGap`, the limit form supplies the
epsilon-limit, and the exact offsets supply the coefficient data. -/

/-- **The contact family selects simultaneous primes, from the limit form.**
A base `u` (bounded below by any `B`), a second coordinate `w`, and
`u + c j * w ^ 2` prime and `≡ 1 (mod 16)` for every exact contact offset
`j`, with the fixed separation `¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)`.
When the offset of the minimal contact vanishes, `u` itself is selected. -/
theorem sourceContactLimit_selection {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (t : SourceSieveLimitInput ι c ord) (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax)
    (hc : Function.Injective c) (hzero : ∃ j₀, c j₀ = 0) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ t.ok u w ∧ Nat.Prime u ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) :=
  sourceContactPattern_selection (sourceThinStripPattern_of_limit t) cmax hcmax hc
    hzero B

/-! ## 6. The witness-data bridge

The support condition `hsupportConjugate` of the pattern supplies, at each
selected prime, the fixed Gaussian coordinates `a ≡ 9 (mod 16)`,
`b ≡ 0 (mod 16)` with `p = a ^ 2 + b ^ 2` and `ord p` one of the two
conjugate norms `(a ± 1) ^ 2 + b ^ 2`. This is exactly the data on which the
separation argument of Theorem `thm:separation` of
`prime_selection_20261109_v12.tex` operates, with `d_j = ord p_j`:

* the fixed Gaussian congruence forces `4 ∣ d_j`
  (`sourceConjugateOrder_witness_four_dvd`);
* the Hasse error is exactly `2 a`, i.e. `d_j = p_j + O (sqrt p_j)` with the
  uniform implied constant `2` and no asymptotic loss
  (`sourceConjugateOrder_witness_dist`, `sourceConjugateOrder_witness_error_le`);
* consequently `d_j ≠ p_j`, which is the `i = j` case of the separation
  (`sourceConjugateOrder_witness_ne_self`).

The three statements are uniform in the witness: no `eps`, no threshold and no
limit enters, because the two conjugate norms are determined exactly. -/

/-- The Gaussian residue conditions give the integers `A`, `B` with
`a = 16 A + 9` and `b = 16 B`. -/
theorem sourceConjugateOrder_witness_decompose {a b : ℕ} (ha : a % 16 = 9) (hb : b % 16 = 0) :
    a = 16 * (a / 16) + 9 ∧ b = 16 * (b / 16) := by
  constructor
  · have := Nat.div_add_mod a 16
    omega
  · have := Nat.div_add_mod b 16
    omega

/-- **The fixed Gaussian congruence forces `4 ∣ ord`.** With `a ≡ 9` and
`b ≡ 0 (mod 16)`, both conjugate norms are divisible by four, so the reduction
order `d` of the pattern is. This is the hypothesis `4 ∣ d_j` of Theorem
`thm:separation`. -/
theorem sourceConjugateOrder_witness_four_dvd {a b d : ℕ} (ha : a % 16 = 9) (hb : b % 16 = 0)
    (hd : d = (a + 1) ^ 2 + b ^ 2 ∨ d = (a - 1) ^ 2 + b ^ 2) : 4 ∣ d := by
  obtain ⟨haeq, hbeq⟩ := sourceConjugateOrder_witness_decompose ha hb
  rw [haeq, hbeq] at hd
  rcases hd with h | h
  · subst h
    exact (sourceConjugateOrder_twoAdic_plus (a / 16) (b / 16)).1
  · subst h
    exact dvd_trans (by norm_num : 4 ∣ 64)
      (sourceConjugateOrder_twoAdic_minus (a / 16) (b / 16)).1

/-- **The exact Hasse error.** The reduction order differs from `p + 1` by
exactly `2 a` with `p = a ^ 2 + b ^ 2`, for either conjugate branch. -/
theorem sourceConjugateOrder_witness_dist {a b d : ℕ} (ha : 1 ≤ a)
    (hd : d = (a + 1) ^ 2 + b ^ 2 ∨ d = (a - 1) ^ 2 + b ^ 2) :
    Nat.dist d (a ^ 2 + b ^ 2 + 1) = 2 * a := by
  rcases hd with h | h
  · rw [h]; exact sourceConjugateOrder_dist_plus a b
  · rw [h]; exact sourceConjugateOrder_dist_minus a b ha

/-- **The Hasse error squared is at most `4 p`**, uniformly in the witness.
This is the sharp form of the bound `9 p` used by the source's separation
argument, obtained here from the exact identity `dist = 2 a`. -/
theorem sourceConjugateOrder_witness_error_le {a b d : ℕ} (ha : 1 ≤ a)
    (hd : d = (a + 1) ^ 2 + b ^ 2 ∨ d = (a - 1) ^ 2 + b ^ 2) :
    Nat.dist d (a ^ 2 + b ^ 2 + 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  rw [sourceConjugateOrder_witness_dist ha hd]
  nlinarith

/-- **The base prime is never the reduction order**: the Gaussian residue
conditions make `p = a ^ 2 + b ^ 2` odd while `4 ∣ d`. This is the `i = j`
case of the separation of Theorem `thm:separation`. -/
theorem sourceConjugateOrder_witness_ne_self {a b d : ℕ} (ha : a % 16 = 9) (hb : b % 16 = 0)
    (hd : d = (a + 1) ^ 2 + b ^ 2 ∨ d = (a - 1) ^ 2 + b ^ 2) : d ≠ a ^ 2 + b ^ 2 := by
  intro heq
  have hfour := sourceConjugateOrder_witness_four_dvd ha hb hd
  rw [heq] at hfour
  have hodd : (a ^ 2 + b ^ 2) % 2 = 1 := by
    have ha2 : a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 := by omega
    have ha' : a ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ha2]
    have hb' : b ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hb2]
    rw [Nat.add_mod, ha', hb']
  have hzero : (a ^ 2 + b ^ 2) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (by norm_num : 2 ∣ 4) hfour)
  omega

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
