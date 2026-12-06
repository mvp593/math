/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessDetectorContactInputCircuit
import Quartic.SourceDetectorProduct
import Quartic.SourcePreparedSquarefreeData

/-!
# The detector trace and pole rows from actual packed trace pairs

The detector trace system of the v45/v21 source (`SourceDetectorTraceRows.lean`)
is stored in two cleared rows:

* `w₀ ^ 2 - 2 w₀ τ - 2 w₁ ^ 2 = 0` (the norm/trace row, i.e. `τ = Norm W / Tr W`),
* `(1 + q) 𝔟 = γ ^ 2 τ ^ 2` with `γ = 408 / 409` (the pole row),

together with the reciprocal-trace relation `τ * Tr(W⁻¹) = 1`.  The stored
coordinates are *scaled*: the scale of the packed trace pair `W = w₀ + w₁ ρ` is
`traceScale`, so the physical (unscaled) detector data are
`physicalW₀, physicalW₁, physicalTau, physicalPole` of `SourceDetectorProduct.lean`.

The rows above are read off `OldRows` in `SourceDetectorTraceRows.lean` and
`SourceDetectorProduct.lean` (`trace_of_oldRows`, `physicalTrace_of_oldRows`).
What those modules do **not** provide is the converse direction required by the
simultaneous realization step: given a *chosen* rational packed trace pair one
must produce the τ and the pole `𝔟` of the trace system, and the resulting pole
must be a genuine `SourcePoleAdmissible` pole input
(`0 < 𝔟 < 17`, local squares and orders `≥ 3, 1, 2` at `2, 3, 17`, no negative
odd order elsewhere).  This module supplies exactly that.

## What is proved here

* `packedReciprocalTrace w₀ w₁ = 2 w₀ / (w₀ ^ 2 - 2 w₁ ^ 2)` and
  `packedNormOverTrace w₀ w₁ = (w₀ ^ 2 - 2 w₁ ^ 2) / (2 w₀)` are the source's
  reciprocal trace `Tr(W⁻¹)` and norm-over-trace coordinate.
  `packedTrace_row` derives the exact trace row and the relation
  `τ * Tr(W⁻¹) = 1` from the norm equation alone, so the trace "time" row is
  *built* from the packed pair rather than assumed.
* `tracePole γ R T = γ ^ 2 * R / T ^ 2` is the manuscript pole input. The two
  lemmas `tracePole_eq_of_rows` and `poleRow_of_data` relate it to the trace rows.
* `detectorTraceRows_of_packedTrace`: for a nonzero detector weight `q`
  (`(1 + q) * R = 1`) and any rational trace pair with `w₀ ≠ 0` and nonzero norm,
  the chosen `w₀, w₁` with `τ := packedNormOverTrace w₀ w₁` and
  `𝔟 := tracePole γ R (packedReciprocalTrace w₀ w₁)` satisfy **`DetectorTraceRows`
  exactly**, i.e. both the trace row and the pole row hold for these values.
* `tracePole_pos`, `tracePole_lt_seventeen`: the real scale `0 < 𝔟 < 17` from
  `0 < R`, `R ≤ 16` and `1 ≤ T` — the source's real preparation bounds.
* `padicValRat_tracePole`: the exact `p`-adic scale
  `vₚ 𝔟 = 2 vₚ γ + vₚ R - 2 vₚ T`, and `tracePole_admissible`: a square weight
  with orders `≥ 3, 1, 2` at `2, 3, 17` gives `SourcePoleAdmissible 𝔟`
  (the local square classes follow because `γ²`, `R = s²` and `T ^ {-2}` are
  squares, and a rational square has even order at every prime).
* `concreteT`, `concretePole`: one explicit rational realization of a whole
  trace system, from the source's own asymptotic data
  `W = 7/5` (so `Tr(W⁻¹) = 10/7 ∈ (1, 3)`), `R = (101/103)²` (so
  `q = 408/10201 > 0` and `(1 + q) R = 1`), and `γ = 408/409`:
  `concretePole = (144228/210635)²`, with `concrete_rows` proving the exact
  trace and pole rows, `concrete_val_two/three/seventeen` giving the exact
  orders `4, 2, 2`, and `concrete_admissible` proving `SourcePoleAdmissible`.
* `concreteTrace_order_two/three/seventeen` (`v₂ = 1`, `v₃ = v₁₇ = 0`) and
  `one_lt_concreteT`, `concreteT_lt_three`: the four external trace inputs which
  `SourceDetectorPoleInputPreparation.lean` still lists as hypotheses (the exact
  trace orders and the real bounds `1 ≤ Tr(W⁻¹) < 3`) hold for this explicit
  trace pair.  `tracePole_admissible_of_orders` states the admissibility in
  exactly that shape: the orders `2 vₚ γ + vₚ R - 2 vₚ T`, `R = s²`, and the
  real bounds on `R` and `T` alone.
* `physicalPole_of_scale`, `physicalTraceRows_of_scale`: the *same* rational data
  produce the physical detector rows — any assignment `x` whose stored
  coordinates are the chosen ones scaled by `x 143` has
  `physicalPole x 0 = 𝔟`, and the normalized rows hold for the physical data.
  `concrete_physicalPole_admissible` and
  `concrete_physicalPole_admissible_contactAt2` (using
  `physicalPole_contactAt2Assign` of the contact-input circuit) give the
  admissible pole at the contact-filled assignment as well; the contact fill
  does not disturb the trace/pole scale.

## What is not proved here

* This is a *realization of the trace/pole subsystem*, not an `OldRows` witness:
  nothing here proves `SourceRowsComplete`, `SourceRowsSound` or
  `sourcePolePreparedRealizationPremise`, and no other indexed row is filled.
* The weight `R` is a chosen rational square here; deriving a square `R` with
  those local orders from the ten-contact factorization is the separate content
  of `SourceDetectorWitnessPreparation.lean` / `SourceDetectorPoleInputPreparation.lean`,
  and the analytic simultaneous selection of that data with the prime pattern
  remains open.
* `SourcePrimeContactCircuitBridge.lean` connects these formulas to the
  prime-pattern weight and uses its local admissibility theorem.
-/

namespace Quartic.Detector

noncomputable def packedReciprocalTrace (w₀ w₁ : ℚ) : ℚ := 2 * w₀ / (w₀ ^ 2 - 2 * w₁ ^ 2)

noncomputable def packedNormOverTrace (w₀ w₁ : ℚ) : ℚ := (w₀ ^ 2 - 2 * w₁ ^ 2) / (2 * w₀)

theorem packedTrace_row {w₀ w₁ : ℚ} (hw : w₀ ≠ 0) (hn : w₀ ^ 2 - 2 * w₁ ^ 2 ≠ 0) :
    w₀ ^ 2 - 2 * w₀ * packedNormOverTrace w₀ w₁ - 2 * w₁ ^ 2 = 0 ∧
      packedNormOverTrace w₀ w₁ * packedReciprocalTrace w₀ w₁ = 1 := by
  have h2 : (2 : ℚ) * w₀ ≠ 0 := by positivity
  constructor
  · rw [packedNormOverTrace]; field_simp; ring
  · rw [packedNormOverTrace, packedReciprocalTrace]; field_simp

def tracePole (γ R T : ℚ) : ℚ := γ ^ 2 * R / T ^ 2

theorem tracePole_eq_of_rows {γ R q τ b : ℚ} (hrow : (1 + q) * b = γ ^ 2 * τ ^ 2)
    (hR : (1 + q) * R = 1) (hτ : τ * T = 1) : b = tracePole γ R T := by
  have hT : T ≠ 0 := by rintro rfl; rw [mul_zero] at hτ; exact zero_ne_one hτ
  have hτ' : τ = T⁻¹ := eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hτ)
  rw [hτ'] at hrow
  rw [tracePole]
  calc
    b = ((1 + q) * R) * b := by rw [hR, one_mul]
    _ = R * ((1 + q) * b) := by ring
    _ = R * (γ ^ 2 * T⁻¹ ^ 2) := by rw [hrow]
    _ = γ ^ 2 * R / T ^ 2 := by rw [inv_pow]; field_simp

theorem poleRow_of_data {γ R q T τ : ℚ} (hR : (1 + q) * R = 1) (hτ : τ * T = 1) :
    (1 + q) * tracePole γ R T = γ ^ 2 * τ ^ 2 := by
  have hT : T ≠ 0 := by rintro rfl; rw [mul_zero] at hτ; exact zero_ne_one hτ
  have hτ' : τ = T⁻¹ := eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hτ)
  rw [hτ', tracePole, inv_pow]
  field_simp
  linear_combination γ ^ 2 * hR

theorem detectorTraceRows_of_packedTrace {R q w₀ w₁ : ℚ} (hq : q ≠ 0)
    (hR : (1 + q) * R = 1) (hw : w₀ ≠ 0) (hn : w₀ ^ 2 - 2 * w₁ ^ 2 ≠ 0) :
    DetectorTraceRows q (tracePole ((408 : ℚ) / 409) R (packedReciprocalTrace w₀ w₁)) w₀ w₁
      (packedNormOverTrace w₀ w₁) := by
  obtain ⟨ht, hτ⟩ := packedTrace_row hw hn
  exact ⟨hq, ht, poleRow_of_data hR hτ⟩

theorem tracePole_pos {R T : ℚ} (hR : 0 < R) (hT : T ≠ 0) :
    0 < tracePole ((408 : ℚ) / 409) R T := by
  have hT2 : (0 : ℚ) < T ^ 2 := by positivity
  have hγ : (0 : ℚ) < ((408 : ℚ) / 409) ^ 2 := by norm_num
  rw [tracePole]
  exact div_pos (mul_pos hγ hR) hT2

theorem tracePole_lt_seventeen {R T : ℚ} (hR : R ≤ 16) (hT : 1 ≤ T) :
    tracePole ((408 : ℚ) / 409) R T < 17 := by
  have hT2 : (1 : ℚ) ≤ T ^ 2 := by nlinarith
  have hT2pos : (0 : ℚ) < T ^ 2 := lt_of_lt_of_le one_pos hT2
  have hRT : R / T ^ 2 ≤ 16 := by
    rw [div_le_iff₀ hT2pos]; nlinarith
  have hfac : tracePole ((408 : ℚ) / 409) R T = ((408 : ℚ) / 409) ^ 2 * (R / T ^ 2) := by
    rw [tracePole]; ring
  rw [hfac]
  have hγ : (0 : ℚ) ≤ ((408 : ℚ) / 409) ^ 2 := by norm_num
  have hmono := mul_le_mul_of_nonneg_left hRT hγ
  have hnum : ((408 : ℚ) / 409) ^ 2 * 16 < 17 := by norm_num
  linarith

theorem padicValRat_tracePole {p : ℕ} [Fact p.Prime] {γ R T : ℚ} (hγ : γ ≠ 0)
    (hR : R ≠ 0) (hT : T ≠ 0) :
    padicValRat p (tracePole γ R T) = 2 * padicValRat p γ + padicValRat p R -
      2 * padicValRat p T := by
  rw [tracePole,
    padicValRat.div (mul_ne_zero (pow_ne_zero 2 hγ) hR) (pow_ne_zero 2 hT),
    padicValRat.mul (pow_ne_zero 2 hγ) hR, padicValRat.pow, padicValRat.pow]
  ring

theorem tracePole_sq_of_sq {γ R T s : ℚ} (hR : R = s ^ 2) (hT : T ≠ 0) :
    tracePole γ R T = (γ * s / T) ^ 2 := by
  rw [hR, tracePole]; field_simp

theorem isSquare_padic_of_rat_square {p : ℕ} [Fact p.Prime] {b s : ℚ} (h : b = s ^ 2) :
    IsSquare (algebraMap ℚ (Padic p) b) := by
  refine ⟨algebraMap ℚ (Padic p) s, ?_⟩
  rw [h, map_pow, pow_two]

theorem not_neg_odd_padicValRat_of_square {p : ℕ} [Fact p.Prime] {b s : ℚ} (h : b = s ^ 2) :
    ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b)) := by
  have hv : padicValRat p b = 2 * padicValRat p s := by
    rw [h, padicValRat.pow]; push_cast; ring
  rintro ⟨_, hodd⟩
  rw [hv] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

theorem tracePole_admissible {R T s : ℚ} (hR : R = s ^ 2) (hR0 : 0 < R) (hR16 : R ≤ 16)
    (hT1 : 1 ≤ T) (hTne : T ≠ 0)
    (h2 : 3 ≤ padicValRat 2 (tracePole ((408 : ℚ) / 409) R T))
    (h3 : 1 ≤ padicValRat 3 (tracePole ((408 : ℚ) / 409) R T))
    (h17 : 2 ≤ padicValRat 17 (tracePole ((408 : ℚ) / 409) R T)) :
    SourcePoleAdmissible (tracePole ((408 : ℚ) / 409) R T) := by
  have hsq : tracePole ((408 : ℚ) / 409) R T = ((408 : ℚ) / 409 * s / T) ^ 2 :=
    tracePole_sq_of_sq hR hTne
  exact
    { b_pos := tracePole_pos hR0 hTne
      b_lt := tracePole_lt_seventeen hR16 hT1
      b_sq_two := isSquare_padic_of_rat_square hsq
      b_sq_three := isSquare_padic_of_rat_square hsq
      b_sq_seventeen := isSquare_padic_of_rat_square hsq
      val_two := h2
      val_three := h3
      val_seventeen := h17
      val_excl := fun p _ _ _ _ => not_neg_odd_padicValRat_of_square hsq }

theorem padicValRat_natDivNat {p a n e k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hn0 : n ≠ 0)
    (hfac : a = p ^ e * k) (hk : ¬ p ∣ k) (hn : ¬ p ∣ n) :
    padicValRat p ((a : ℚ) / n) = (e : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hnum : padicValRat p (a : ℚ) = (e : ℤ) := by
    change padicValRat p ((a : ℕ) : ℚ) = (e : ℤ)
    rw [padicValRat.of_nat, hfac,
      Nat.multiplicity_mul (pow_ne_zero e hp.pos.ne') (by
        rintro rfl
        exact hk (dvd_zero p)),
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd hk]
    push_cast
    ring
  have hden : padicValRat p (n : ℚ) = 0 := by
    change padicValRat p ((n : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    exact_mod_cast multiplicity_eq_zero_of_not_dvd hn
  rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hn0), hnum, hden]
  ring

noncomputable def concreteT : ℚ := packedReciprocalTrace (7 / 5) 0

noncomputable def concretePole : ℚ := tracePole ((408 : ℚ) / 409) (((101 : ℚ) / 103) ^ 2) concreteT

theorem concreteT_eq : concreteT = 10 / 7 := by
  rw [concreteT, packedReciprocalTrace]; norm_num

theorem concreteNormOverTrace_eq : packedNormOverTrace (7 / 5) 0 = 7 / 10 := by
  rw [packedNormOverTrace]; norm_num

theorem concreteWeight : (1 + (408 : ℚ) / 10201) * (((101 : ℚ) / 103) ^ 2) = 1 := by
  norm_num

theorem concrete_rows :
    DetectorTraceRows ((408 : ℚ) / 10201) concretePole (7 / 5) 0 (7 / 10) := by
  have h := detectorTraceRows_of_packedTrace (R := (((101 : ℚ) / 103) ^ 2))
    (q := (408 : ℚ) / 10201) (w₀ := 7 / 5) (w₁ := 0)
    (by norm_num) concreteWeight (by norm_num) (by norm_num)
  rw [concreteNormOverTrace_eq] at h
  simpa [concretePole, concreteT] using h

theorem concretePole_eq : concretePole = (((144228 : ℕ) : ℚ) / ((210635 : ℕ) : ℚ)) ^ 2 := by
  rw [concretePole, concreteT, packedReciprocalTrace, tracePole]; norm_num

theorem concrete_val_two : padicValRat 2 concretePole = 4 := by
  rw [concretePole_eq, padicValRat.pow]
  rw [padicValRat_natDivNat (p := 2) (a := 144228) (n := 210635) (e := 2) (k := 36057)
    Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast

theorem concrete_val_three : padicValRat 3 concretePole = 2 := by
  rw [concretePole_eq, padicValRat.pow]
  rw [padicValRat_natDivNat (p := 3) (a := 144228) (n := 210635) (e := 1) (k := 48076)
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast

theorem concrete_val_seventeen : padicValRat 17 concretePole = 2 := by
  rw [concretePole_eq, padicValRat.pow]
  rw [padicValRat_natDivNat (p := 17) (a := 144228) (n := 210635) (e := 1) (k := 8484)
    (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  push_cast

theorem concrete_admissible : SourcePoleAdmissible concretePole := by
  have h := tracePole_admissible (R := (((101 : ℚ) / 103) ^ 2)) (T := concreteT)
    (s := (101 : ℚ) / 103) rfl (by norm_num) (by norm_num)
    (by rw [concreteT_eq]; norm_num) (by rw [concreteT_eq]; norm_num)
    (by show 3 ≤ padicValRat 2 concretePole; rw [concrete_val_two]; norm_num)
    (by show 1 ≤ padicValRat 3 concretePole; rw [concrete_val_three]; norm_num)
    (by show 2 ≤ padicValRat 17 concretePole; rw [concrete_val_seventeen])
  simpa [concretePole] using h

theorem concreteTrace_order_two : padicValRat 2 concreteT = 1 := by
  rw [concreteT_eq]
  have h := padicValRat_natDivNat (p := 2) (a := 10) (n := 7) (e := 1) (k := 5)
    Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem concreteTrace_order_three : padicValRat 3 concreteT = 0 := by
  rw [concreteT_eq]
  have h := padicValRat_natDivNat (p := 3) (a := 10) (n := 7) (e := 0) (k := 10)
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem concreteTrace_order_seventeen : padicValRat 17 concreteT = 0 := by
  rw [concreteT_eq]
  have h := padicValRat_natDivNat (p := 17) (a := 10) (n := 7) (e := 0) (k := 10)
    (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using h

theorem one_lt_concreteT : 1 < concreteT := by
  rw [concreteT_eq]; norm_num

theorem concreteT_lt_three : concreteT < 3 := by
  rw [concreteT_eq]; norm_num

theorem tracePole_admissible_of_orders {R T s : ℚ} (hR : R = s ^ 2) (hs : s ≠ 0)
    (hR0 : 0 < R) (hR16 : R ≤ 16) (hT1 : 1 ≤ T) (hTne : T ≠ 0)
    (h2 : 3 ≤ 2 * padicValRat 2 ((408 : ℚ) / 409) + padicValRat 2 R -
      2 * padicValRat 2 T)
    (h3 : 1 ≤ 2 * padicValRat 3 ((408 : ℚ) / 409) + padicValRat 3 R -
      2 * padicValRat 3 T)
    (h17 : 2 ≤ 2 * padicValRat 17 ((408 : ℚ) / 409) + padicValRat 17 R -
      2 * padicValRat 17 T) :
    SourcePoleAdmissible (tracePole ((408 : ℚ) / 409) R T) := by
  have hγ : ((408 : ℚ) / 409) ≠ 0 := by norm_num
  have hRne : R ≠ 0 := by rw [hR]; exact pow_ne_zero 2 hs
  refine tracePole_admissible hR hR0 hR16 hT1 hTne ?_ ?_ ?_
  · rw [padicValRat_tracePole hγ hRne hTne]; exact h2
  · rw [padicValRat_tracePole hγ hRne hTne]; exact h3
  · rw [padicValRat_tracePole hγ hRne hTne]; exact h17

theorem physicalPole_of_scale {x : Fin 258 → ℚ} {B : ℚ} (h143 : x 143 ≠ 0)
    (h147 : x 147 = B * x 143) : physicalPole x 0 = B := by
  rw [show physicalPole x 0 = x 143 * x 147 / x 143 ^ 2 from rfl, h147]
  field_simp

theorem physicalTraceRows_of_scale {x : Fin 258 → ℚ} {B w₀ w₁ τ : ℚ} (h143 : x 143 ≠ 0)
    (h147 : x 147 = B * x 143) (h144 : x 144 = w₀ * x 143) (h145 : x 145 = w₁ * x 143)
    (h146 : x 146 = τ * x 143) (hrows : DetectorTraceRows (q x 0) B w₀ w₁ τ) :
    DetectorTraceRows (q x 0) (physicalPole x 0) (physicalW₀ x 0) (physicalW₁ x 0)
      (physicalTau x 0) := by
  have hP := physicalPole_of_scale h143 h147
  have hW₀ : physicalW₀ x 0 = w₀ := by
    rw [show physicalW₀ x 0 = x 144 / x 143 from rfl, h144]
    field_simp
  have hW₁ : physicalW₁ x 0 = w₁ := by
    rw [show physicalW₁ x 0 = x 145 / x 143 from rfl, h145]
    field_simp
  have hτ : physicalTau x 0 = τ := by
    rw [show physicalTau x 0 = x 146 / x 143 from rfl, h146]
    field_simp
  rw [hP, hW₀, hW₁, hτ]
  exact hrows

theorem concrete_physicalRows {x : Fin 258 → ℚ} (hq : q x 0 = (408 : ℚ) / 10201)
    (h143 : x 143 ≠ 0)
    (h147 : x 147 = concretePole * x 143) (h144 : x 144 = (7 / 5) * x 143)
    (h145 : x 145 = 0) (h146 : x 146 = (7 / 10) * x 143) :
    DetectorTraceRows (q x 0) (physicalPole x 0) (physicalW₀ x 0) (physicalW₁ x 0)
      (physicalTau x 0) := by
  have hrows : DetectorTraceRows (q x 0) concretePole (7 / 5) 0 (7 / 10) := by
    rw [hq]; exact concrete_rows
  refine physicalTraceRows_of_scale h143 h147 h144 ?_ h146 hrows
  rw [h145]; ring

theorem concrete_physicalPole_admissible {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0)
    (h147 : x 147 = concretePole * x 143) : SourcePoleAdmissible (physicalPole x 0) := by
  rw [physicalPole_of_scale h143 h147]
  exact concrete_admissible

theorem concrete_physicalPole_admissible_contactAt2 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0)
    (h147 : x 147 = concretePole * x 143) :
    SourcePoleAdmissible (physicalPole (contactAt2Assign x) 0) := by
  rw [physicalPole_contactAt2Assign]
  exact concrete_physicalPole_admissible h143 h147

end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
