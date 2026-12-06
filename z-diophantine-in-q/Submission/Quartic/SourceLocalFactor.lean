/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! The unique-minimum argument for the four valuation tests in each factor
of the trace product. Zero summands have value `⊤`, so they require no
nonvanishing hypotheses on the individual test quantities. -/

open scoped BigOperators

namespace Quartic

private theorem additiveValuation_sum_eq_min {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {m : ℕ} (f : Fin m → F)
    (j : Fin m) (hj : v (f j) < ⊤)
    (h : ∀ i, i ≠ j → v (f j) < v (f i)) :
    v (∑ i, f i) = v (f j) := by
  classical
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)]
  exact v.map_add_eq_of_lt_left (v.map_lt_sum' hj fun i hi =>
    h i (by simpa using (Finset.mem_sdiff.mp hi).2))

/-- The five possible finite term valuations in each of the four factors.
The last class is modulo eight, unlike the first three nonconstant classes. -/
def sourceFactorResidue (ν : ℤ) (i : Fin 5) (a : ℤ) : Prop :=
  ![a = 0, a % 4 = (-ν) % 4, a % 4 = ν % 4, a % 4 = 2, a % 8 = 4] i

private theorem sourceFactorResidue_distinct {ν a : ℤ} (hν : Odd ν)
    (i j : Fin 5) (hij : i ≠ j) (hi : sourceFactorResidue ν i a)
    (hj : sourceFactorResidue ν j a) : False := by
  obtain ⟨k, hk⟩ := hν
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | change _ at hi hj; unfold sourceFactorResidue at hi hj; dsimp at hi hj; omega

/-- Local factor lemma: its value is at most zero, is attained by a unique
finite term, and can be zero only if every nonconstant term has positive
value. This is the residue argument before taking the trace. -/
theorem sourceFactor_minimum {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))
    (f : Fin 5 → F) {ν : ℤ} (hν : Odd ν) (hf₀ : f 0 = 1)
    (hf : ∀ (i : Fin 5) (a : ℤ), v (f i) = (a : WithTop ℤ) → sourceFactorResidue ν i a) :
    let T := ∑ i, f i
    T ≠ 0 ∧ v T ≤ 0 ∧ (∀ i, v T ≤ v (f i)) ∧
      (v T = 0 → ∀ i : Fin 5, i ≠ 0 → 0 < v (f i)) := by
  classical
  have h0 : v (f 0) = 0 := by rw [hf₀, v.map_one]
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => v (f i))
    ⟨(0 : Fin 5), Finset.mem_univ _⟩
  have hle (i : Fin 5) : v (f j) ≤ v (f i) := hj i (Finset.mem_univ i)
  have htop : v (f j) < ⊤ := (hle 0).trans_lt (by rw [h0]; simp)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop.ne
  have hstrict (i : Fin 5) (hi : i ≠ j) : v (f j) < v (f i) := by
    refine lt_of_le_of_ne (hle i) fun heq => ?_
    exact sourceFactorResidue_distinct hν i j hi (hf i a (heq.symm.trans ha.symm))
      (hf j a ha.symm)
  have hv := additiveValuation_sum_eq_min v f j htop hstrict
  have hv₀ : v (∑ i, f i) ≤ 0 := by rw [hv, ← h0]; exact hle 0
  refine ⟨fun hz => (hv ▸ v.top_iff.mpr hz) |> htop.ne, hv₀, fun i => hv.trans_le (hle i), ?_⟩
  intro hT i hi
  have hj₀ : j = 0 := by
    by_contra hj₀
    have hh := hstrict 0 (Ne.symm hj₀)
    rw [← hv, hT, h0] at hh
    exact (lt_irrefl _ hh)
  have hh := hstrict i (hj₀ ▸ hi)
  rwa [← hv, hT] at hh

/-- The five terms of a local test factor. The middle two test exponents
vary between the four factors, but each is either two or four. -/
def sourceFactorTerms {F : Type*} [Field F] (q d c h b : F) (e₂ e₃ : ℕ) : Fin 5 → F :=
  ![1, q ^ 9 * d ^ 4, q ^ 3 * c ^ e₂, q ^ 2 * h ^ e₃, q ^ 4 * b ^ 4]

private theorem finite_power_term_value {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q x : F} {ν a : ℤ} {m n : ℕ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hm : m ≠ 0)
    (ha : v (q ^ n * x ^ m) = (a : WithTop ℤ)) :
    ∃ b : ℤ, v x = (b : WithTop ℤ) ∧ a = m * b - n * ν := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow hm, mul_zero, v.map_zero] at ha
    exact WithTop.top_ne_coe ha
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  rw [v.map_mul, v.map_pow, v.map_pow, hq, ← hb, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj] at ha
  refine ⟨b, hb.symm, ?_⟩
  simp only [nsmul_eq_mul, mul_neg] at ha
  linarith

/-- If the tested reciprocal abscissas have even finite valuation, the
exact term powers give the residue classes used by `sourceFactor_minimum`. -/
theorem sourceFactorTerms_residues {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))
    {q d c h b : F} {ν : ℤ} (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν)
    {e₂ e₃ : ℕ} (h₂ : e₂ = 4 ∨ (e₂ = 2 ∧ ∀ a : ℤ, v c = (a : WithTop ℤ) → Even a))
    (h₃ : e₃ = 4 ∨ (e₃ = 2 ∧ ∀ a : ℤ, v h = (a : WithTop ℤ) → Even a))
    (hb : ∀ a : ℤ, v b = (a : WithTop ℤ) → Even a) :
    ∀ (i : Fin 5) (a : ℤ), v (sourceFactorTerms q d c h b e₂ e₃ i) = (a : WithTop ℤ) →
      sourceFactorResidue ν i a := by
  intro i a ha
  obtain ⟨k, hk⟩ := hν
  fin_cases i
  · change v 1 = (a : WithTop ℤ) at ha
    change a = 0
    rw [v.map_one] at ha
    exact (WithTop.coe_inj.mp ha).symm
  · change v (q ^ 9 * d ^ 4) = (a : WithTop ℤ) at ha
    change a % 4 = (-ν) % 4
    obtain ⟨z, _, hz⟩ := finite_power_term_value v hq (by decide) ha
    omega
  · change v (q ^ 3 * c ^ e₂) = (a : WithTop ℤ) at ha
    change a % 4 = ν % 4
    rcases h₂ with rfl | ⟨rfl, hc⟩
    · obtain ⟨z, _, hz⟩ := finite_power_term_value v hq (by decide) ha
      omega
    · obtain ⟨z, hzc, hz⟩ := finite_power_term_value v hq (by decide) ha
      obtain ⟨w, hw⟩ := hc z hzc
      omega
  · change v (q ^ 2 * h ^ e₃) = (a : WithTop ℤ) at ha
    change a % 4 = 2
    rcases h₃ with rfl | ⟨rfl, hh⟩
    · obtain ⟨z, _, hz⟩ := finite_power_term_value v hq (by decide) ha
      omega
    · obtain ⟨z, hzh, hz⟩ := finite_power_term_value v hq (by decide) ha
      obtain ⟨w, hw⟩ := hh z hzh
      omega
  · change v (q ^ 4 * b ^ 4) = (a : WithTop ℤ) at ha
    change a % 8 = 4
    obtain ⟨z, hzb, hz⟩ := finite_power_term_value v hq (by decide) ha
    obtain ⟨w, hw⟩ := hb z hzb
    omega

/-- Integer rounding for all nonconstant terms, before reinstating the
`⊤` case for zero tests. These are the bounds at the place attaining the
maximum trace-product valuation. -/
theorem sourceFactor_test_orders {ν d c₁ i h a b : ℤ} (hν : 0 < ν)
    (hh : Even h)
    (hd : -ν < 2 * (4*d - 9*ν)) (hc₁ : -ν < 2 * (4*c₁ - 3*ν))
    (hi : -ν < 2 * (4*i - 2*ν)) (hH : -ν < 2 * (2*h - 2*ν))
    (ha : -ν < 2 * (2*a - 3*ν)) (hb : -ν < 2 * (4*b - 4*ν)) :
    3 ≤ d ∧ 1 ≤ c₁ ∧ 1 ≤ i ∧ 2 ≤ h ∧ 1 ≤ a ∧ 1 ≤ b := by
  obtain ⟨z, hz⟩ := hh
  omega

/-- At a place where `D` is a unit, a finite valuation of the affine
abscissa on `y² = x³ - D*x` is even. -/
theorem sourceFactor_even_abscissa {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {D x y : F} (hD : v D = 0)
    (hxy : y ^ 2 = x ^ 3 - D * x) {a : ℤ} (ha : v x = (a : WithTop ℤ)) : Even a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · have h₃ : v (x ^ 3) = ((3*a : ℤ) : WithTop ℤ) := by
      rw [v.map_pow, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
      rfl
    have h₁ : v (D*x) = (a : WithTop ℤ) := by rw [v.map_mul, hD, ha, zero_add]
    have he : v (y ^ 2) = ((3*a : ℤ) : WithTop ℤ) := by
      rw [hxy, v.map_sub_eq_of_lt_left, h₃]
      rw [h₃, h₁, WithTop.coe_lt_coe]
      omega
    have hfin : v y ≠ ⊤ := by
      intro ht
      rw [v.map_pow, ht, show (2 : ℕ) • (⊤ : WithTop ℤ) = ⊤ by rfl] at he
      exact WithTop.top_ne_coe he
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [v.map_pow, ← hb, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at he
    exact ⟨b-a, by omega⟩
  · exact ⟨0, by simp⟩
  · have h₃ : v (x ^ 3) = ((3*a : ℤ) : WithTop ℤ) := by
      rw [v.map_pow, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
      rfl
    have h₁ : v (D*x) = (a : WithTop ℤ) := by rw [v.map_mul, hD, ha, zero_add]
    have he : v (y ^ 2) = (a : WithTop ℤ) := by
      rw [hxy, v.map_sub_eq_of_lt_right, h₁]
      rw [h₃, h₁, WithTop.coe_lt_coe]
      omega
    have hfin : v y ≠ ⊤ := by
      intro ht
      rw [v.map_pow, ht, show (2 : ℕ) • (⊤ : WithTop ℤ) = ⊤ by rfl] at he
      exact WithTop.top_ne_coe he
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [v.map_pow, ← hb, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at he
    exact ⟨b, by omega⟩

/-- Reciprocal abscissa parity, permitting `x = 0` with the zero reciprocal.
The identity point can likewise be assigned the zero test value. -/
theorem sourceFactor_even_reciprocal {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {D x y : F} (hD : v D = 0)
    (hxy : y ^ 2 = x ^ 3 - D * x) {a : ℤ} (ha : v x⁻¹ = (a : WithTop ℤ)) : Even a := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, inv_zero, v.map_zero] at ha
    exact WithTop.top_ne_coe ha
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  have he := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, v.map_one, ← hb, ha, ← WithTop.coe_add] at he
  have h₀ : (0 : ℤ) = b + a := WithTop.coe_inj.mp he
  have hab : a = -b := by omega
  rw [hab, even_neg]
  exact sourceFactor_even_abscissa v hD hxy hb.symm

/-- Literal factor terms, with comparisons numbered 1–4 in the paper
but 0–3 in `C` and `A`. `B` also contains the reference value `B₀`. -/
def sourceTestTerms {F : Type*} [Field F] (q DH I G : F)
    (C A : Fin 4 → F) (B : Fin 5 → F) : Fin 4 → Fin 5 → F :=
  ![sourceFactorTerms q (C 1) (C 0) DH (B 1) 4 2,
    sourceFactorTerms q G (A 2) (B 0) (B 2) 2 2,
    sourceFactorTerms q (C 2) (A 1) I (B 3) 2 4,
    sourceFactorTerms q (C 3) (A 0) (A 3) (B 4) 2 2]

/-- The four factors all have finite nonpositive valuation and no
cancellation of the minimum, assuming the prescribed abscissa parities. -/
theorem sourceTestTerms_minimum {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))
    {q DH I G : F} {C A : Fin 4 → F} {B : Fin 5 → F}
    {ν : ℤ} (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)
    (k : Fin 4) :
    let f := sourceTestTerms q DH I G C A B k
    let T := ∑ i, f i
    T ≠ 0 ∧ v T ≤ 0 ∧ (∀ i, v T ≤ v (f i)) ∧
      (v T = 0 → ∀ i : Fin 5, i ≠ 0 → 0 < v (f i)) := by
  refine sourceFactor_minimum v _ hν ?_ ?_
  · fin_cases k <;> rfl
  · fin_cases k
    · exact sourceFactorTerms_residues v hq hν (Or.inl rfl) (Or.inr ⟨rfl, hDH⟩) (hB 1)
    · exact sourceFactorTerms_residues v hq hν (Or.inr ⟨rfl, hA 2⟩) (Or.inr ⟨rfl, hB 0⟩) (hB 2)
    · exact sourceFactorTerms_residues v hq hν (Or.inr ⟨rfl, hA 1⟩) (Or.inl rfl) (hB 3)
    · exact sourceFactorTerms_residues v hq hν (Or.inr ⟨rfl, hA 0⟩) (Or.inr ⟨rfl, hA 3⟩) (hB 4)

/-- The trace product of the four exact local test factors. -/
def sourceTestProduct {F : Type*} [Field F] (q DH I G : F)
    (C A : Fin 4 → F) (B : Fin 5 → F) : F :=
  ∏ k : Fin 4, ∑ i : Fin 5, sourceTestTerms q DH I G C A B k i

/-- The product is nonzero and its valuation is a lower bound for each
term in each factor, since all four factor valuations are nonpositive. -/
theorem sourceTestProduct_le_terms {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))
    {q DH I G : F} {C A : Fin 4 → F} {B : Fin 5 → F}
    {ν : ℤ} (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a) :
    let W := sourceTestProduct q DH I G C A B
    W ≠ 0 ∧ v W ≤ 0 ∧ ∀ k i, v W ≤ v (sourceTestTerms q DH I G C A B k i) := by
  let T (k : Fin 4) := ∑ i : Fin 5, sourceTestTerms q DH I G C A B k i
  have hmin (k : Fin 4) := sourceTestTerms_minimum v (I := I) (G := G) (C := C) hq hν hDH hA hB k
  have hne (k : Fin 4) : T k ≠ 0 := (hmin k).1
  have h0 (k : Fin 4) : v (T k) ≤ 0 := (hmin k).2.1
  choose z hz using fun k => WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (hne k))
  have hz0 (k : Fin 4) : z k ≤ 0 := by
    have h := h0 k
    rw [← hz k] at h
    exact_mod_cast h
  let W := sourceTestProduct q DH I G C A B
  have hw : W = T 0 * T 1 * T 2 * T 3 := Fin.prod_univ_four T
  have hv : v W = ((z 0 + z 1 + z 2 + z 3 : ℤ) : WithTop ℤ) := by
    simp only [hw, v.map_mul, ← hz, WithTop.coe_add]
  have hzle (k : Fin 4) : z 0 + z 1 + z 2 + z 3 ≤ z k := by
    have h₀ := hz0 0
    have h₁ := hz0 1
    have h₂ := hz0 2
    have h₃ := hz0 3
    fin_cases k
    · change _ ≤ z 0; omega
    · change _ ≤ z 1; omega
    · change _ ≤ z 2; omega
    · change _ ≤ z 3; omega
  refine ⟨?_, ?_, ?_⟩
  · change W ≠ 0
    rw [hw]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)) (hne 3)
  · change v W ≤ 0
    rw [hv]
    exact_mod_cast (hzle 0).trans (hz0 0)
  · intro k i
    have hh : v W ≤ v (T k) := by rw [hv, ← hz k, WithTop.coe_le_coe]; exact hzle k
    exact hh.trans ((hmin k).2.2.1 i)

/-- The `I`-term in the third test factor gives a quantitative
valuation lower bound, not merely `v I ≥ 1`: if the source detector has
odd pole order `ν` and `ν + 2ℓ > 0`, then `8 v(I) > 3ν`. This sharper
consequence is useful when comparing the gap discrepancy with a selected
source contact order. -/
theorem sourceTestProduct_input_order_bound {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q DH I G : F}
    {C A : Fin 4 → F} {B : Fin 5 → F} {ν ℓ : ℤ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)
    (hW : v (sourceTestProduct q DH I G C A B) = (ℓ : WithTop ℤ))
    (hℓ : 0 < ν + 2*ℓ) :
    ((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I := by
  have hterms := sourceTestProduct_le_terms v (I := I) (G := G) (C := C)
    hq hν hDH hA hB |>.2.2
  have hterm := hterms 2 3
  rw [hW] at hterm
  have hterm' : (ℓ : WithTop ℤ) ≤ v (q ^ 2 * I ^ 4) := by
    simpa [sourceTestTerms, sourceFactorTerms] using hterm
  by_cases hI : I = 0
  · rw [hI, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hI)
    have htest : v (q ^ 2 * I ^ 4) = ((-2*ν + 4*j : ℤ) : WithTop ℤ) := by
      rw [v.map_mul, v.map_pow, v.map_pow, hq, ← hj]
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
      rw [← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hbound : ℓ ≤ -2*ν + 4*j := by
      rw [htest] at hterm'
      exact WithTop.coe_le_coe.mp hterm'
    have hineq : 3*ν + 1 ≤ 8*j := by omega
    rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
    exact_mod_cast hineq

private theorem test_order_of_term {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q x : F} {ν ℓ r : ℤ} {n m : ℕ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hm : m ≠ 0)
    (ht : (ℓ : WithTop ℤ) ≤ v (q ^ n * x ^ m))
    (hr : ∀ j : ℤ, v x = (j : WithTop ℤ) → ℓ ≤ m*j - n*ν → r ≤ j) :
    (r : WithTop ℤ) ≤ v x := by
  by_cases hx : x = 0
  · rw [hx, v.map_zero]; exact le_top
  have hq₀ : q ≠ 0 := by
    intro hz
    rw [hz, v.map_zero] at hq
    exact WithTop.top_ne_coe hq
  have hne := mul_ne_zero (pow_ne_zero n hq₀) (pow_ne_zero m hx)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hne)
  obtain ⟨j, hj, hval⟩ := finite_power_term_value v hq hm ha.symm
  rw [← ha, WithTop.coe_le_coe, hval] at ht
  rw [hj, WithTop.coe_le_coe]
  exact hr j hj ht

/-- All sixteen orders from a strict bound on the valuation of the product
at a single place. The input bound `0 < ν + 2ℓ` is the output of the
trace/pole step, not assumed automatically for arbitrary test coordinates. -/
theorem sourceTestProduct_extract_orders {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q DH I G : F}
    {C A : Fin 4 → F} {B : Fin 5 → F} {ν ℓ : ℤ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν) (hν₀ : 0 < ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)
    (hW : v (sourceTestProduct q DH I G C A B) = (ℓ : WithTop ℤ))
    (hℓ : 0 < ν + 2*ℓ) :
    (2 : WithTop ℤ) ≤ v DH ∧ (3 : WithTop ℤ) ≤ v G ∧
      (1 : WithTop ℤ) ≤ v I ∧ (1 : WithTop ℤ) ≤ v (C 0) ∧
      (3 : WithTop ℤ) ≤ v (C 1) ∧ (3 : WithTop ℤ) ≤ v (C 2) ∧
      (3 : WithTop ℤ) ≤ v (C 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (A k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k)) := by
  have hb := (sourceTestProduct_le_terms v (I := I) (G := G) (C := C) hq hν hDH hA hB).2.2
  rw [hW] at hb
  have hdeep {x : F} (hx : (ℓ : WithTop ℤ) ≤ v (q ^ 9 * x ^ 4)) :
      (3 : WithTop ℤ) ≤ v x := test_order_of_term v (r := 3) hq (by decide) hx (by intros; omega)
  have hB₄ {x : F} (hx : (ℓ : WithTop ℤ) ≤ v (q ^ 4 * x ^ 4)) :
      (1 : WithTop ℤ) ≤ v x := test_order_of_term v hq (by decide) hx (by intros; omega)
  have hA₃ {x : F} (hx : (ℓ : WithTop ℤ) ≤ v (q ^ 3 * x ^ 2)) :
      (1 : WithTop ℤ) ≤ v x := test_order_of_term v hq (by decide) hx (by intros; omega)
  have hA₂ {x : F} (hx : (ℓ : WithTop ℤ) ≤ v (q ^ 2 * x ^ 2)) :
      (1 : WithTop ℤ) ≤ v x := test_order_of_term v hq (by decide) hx (by intros; omega)
  refine ⟨?_, hdeep (hb 1 1), ?_, ?_, hdeep (hb 0 1), hdeep (hb 2 1), hdeep (hb 3 1), ?_, ?_⟩
  · exact test_order_of_term v (r := 2) hq (m := 2) (n := 2) (by decide) (hb 0 3) (by
      intro j hj hj'
      obtain ⟨w, hw⟩ := hDH j hj
      omega)
  · exact test_order_of_term v hq (m := 4) (n := 2) (by decide) (hb 2 3) (by intros; omega)
  · exact test_order_of_term v hq (m := 4) (n := 3) (by decide) (hb 0 2) (by intros; omega)
  · intro k
    fin_cases k
    · exact hA₃ (hb 3 2)
    · exact hA₃ (hb 2 2)
    · exact hA₃ (hb 1 2)
    · exact hA₂ (hb 3 3)
  · intro k
    fin_cases k
    · exact hA₂ (hb 1 3)
    · exact hB₄ (hb 0 4)
    · exact hB₄ (hb 1 4)
    · exact hB₄ (hb 2 4)
    · exact hB₄ (hb 3 4)

/-- Bundled local consequences: the ordinary order extraction together with
its stronger quantitative input-order estimate. -/
theorem sourceTestProduct_extract_orders_with_input_bound {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q DH I G : F}
    {C A : Fin 4 → F} {B : Fin 5 → F} {ν ℓ : ℤ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν) (hν₀ : 0 < ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)
    (hW : v (sourceTestProduct q DH I G C A B) = (ℓ : WithTop ℤ))
    (hℓ : 0 < ν + 2*ℓ) :
    ((2 : WithTop ℤ) ≤ v DH ∧ (3 : WithTop ℤ) ≤ v G ∧
      (1 : WithTop ℤ) ≤ v I ∧ (1 : WithTop ℤ) ≤ v (C 0) ∧
      (3 : WithTop ℤ) ≤ v (C 1) ∧ (3 : WithTop ℤ) ≤ v (C 2) ∧
      (3 : WithTop ℤ) ≤ v (C 3) ∧
      (∀ k, (1 : WithTop ℤ) ≤ v (A k)) ∧ (∀ k, (1 : WithTop ℤ) ≤ v (B k))) ∧
      ((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I := by
  exact ⟨sourceTestProduct_extract_orders v hq hν hν₀ hDH hA hB hW hℓ,
    sourceTestProduct_input_order_bound v hq hν hDH hA hB hW hℓ⟩

/-- The first comparison factor has its own quantitative order bound,
coming from the `q^3 * C₀^4` term of the first test factor. -/
theorem sourceTestProduct_c0_order_bound {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {q DH I G : F}
    {C A : Fin 4 → F} {B : Fin 5 → F} {ν ℓ : ℤ}
    (hq : v q = ((-ν : ℤ) : WithTop ℤ)) (hν : Odd ν)
    (hDH : ∀ a : ℤ, v DH = (a : WithTop ℤ) → Even a)
    (hA : ∀ k (a : ℤ), v (A k) = (a : WithTop ℤ) → Even a)
    (hB : ∀ k (a : ℤ), v (B k) = (a : WithTop ℤ) → Even a)
    (hW : v (sourceTestProduct q DH I G C A B) = (ℓ : WithTop ℤ))
    (hℓ : 0 < ν + 2*ℓ) :
    ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v (C 0) := by
  have hterm := (sourceTestProduct_le_terms v (I := I) (G := G) (C := C)
    hq hν hDH hA hB).2.2 0 2
  rw [hW] at hterm
  have hterm' : (ℓ : WithTop ℤ) ≤ v (q ^ 3 * (C 0) ^ 4) := by
    simpa [sourceTestTerms, sourceFactorTerms] using hterm
  by_cases hC : C 0 = 0
  · rw [hC, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hC)
    have htest : v (q ^ 3 * (C 0) ^ 4) = ((-3*ν+4*j : ℤ) : WithTop ℤ) := by
      rw [v.map_mul, v.map_pow, v.map_pow, hq, ← hj]
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
      rw [← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hbound : ℓ ≤ -3*ν + 4*j := by
      rw [htest] at hterm'
      exact WithTop.coe_le_coe.mp hterm'
    have hineq : 5*ν + 1 ≤ 8*j := by omega
    rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
    exact_mod_cast hineq

/-- Convert a quantitative comparison-factor bound to any requested integral
order whose threshold is met. -/
theorem sourceTestProduct_c0_order_ge_of_bound {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {C0 : F} {ν d : ℤ}
    (hbound : ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v C0)
    (hd : 0 ≤ d) (hthreshold : 8*d ≤ 5*ν+1) :
    (d : WithTop ℤ) ≤ v C0 := by
  by_cases hC : C0 = 0
  · rw [hC, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hC)
    rw [← hj] at hbound
    have hb : 5*ν+1 ≤ 8*j := by
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe] at hbound
      exact hbound
    have hjd : d ≤ j := by omega
    rw [← hj]
    exact_mod_cast hjd

/-- Convert a quantitative input-factor bound to any requested integral
order whose threshold is met. -/
theorem sourceTestProduct_input_order_ge_of_bound {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {I : F} {ν d : ℤ}
    (hbound : ((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I)
    (hd : 0 ≤ d) (hthreshold : 8*d ≤ 3*ν+1) :
    (d : WithTop ℤ) ≤ v I := by
  by_cases hI : I = 0
  · rw [hI, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hI)
    rw [← hj] at hbound
    have hb : 3*ν+1 ≤ 8*j := by
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe] at hbound
      exact hbound
    have hjd : d ≤ j := by omega
    rw [← hj]
    exact_mod_cast hjd

/-- For pole order at least three, the sharper comparison-factor bound
forces the first comparison factor to have valuation at least two. -/
theorem sourceTestProduct_c0_order_ge_two {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {C0 : F} {ν : ℤ}
    (hbound : ((5*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v C0)
    (hν : 3 ≤ ν) : (2 : WithTop ℤ) ≤ v C0 := by
  by_cases hC : C0 = 0
  · rw [hC, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hC)
    rw [← hj] at hbound
    have hb : 5*ν+1 ≤ 8*j := by
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe] at hbound
      exact hbound
    have hj2 : 2 ≤ j := by omega
    rw [← hj]
    change ((2 : ℤ) : WithTop ℤ) ≤ (j : WithTop ℤ)
    exact_mod_cast hj2

/-- If the detector pole order is at least three, the quantitative bound
forces the input factor to have valuation at least two. -/
theorem sourceTestProduct_input_order_ge_two {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {I : F} {ν : ℤ}
    (hbound : ((3*ν+1 : ℤ) : WithTop ℤ) ≤ 8 • v I)
    (hν : 3 ≤ ν) : (2 : WithTop ℤ) ≤ v I := by
  by_cases hI : I = 0
  · rw [hI, v.map_zero]
    exact le_top
  · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hI)
    rw [← hj] at hbound
    have hb : 3*ν+1 ≤ 8*j := by
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe] at hbound
      exact hbound
    have hj2 : 2 ≤ j := by omega
    rw [← hj]
    change ((2 : ℤ) : WithTop ℤ) ≤ (j : WithTop ℤ)
    exact_mod_cast hj2

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
