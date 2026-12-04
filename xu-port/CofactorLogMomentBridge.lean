import Artin.AcceptedSieveSources
import PrimeNumberTheoremAnd.Erdos970.MertensClassical
import ClassicalMertensBridge
import ReciprocalSquareTail

open Filter
open scoped BigOperators

namespace PrimitiveRootPrimes

/-- Finite Euler factors retain a uniform lower bound when their total
omission is small. This is the elementary product estimate needed for the
square-factor correction in the cofactor Euler product. -/
theorem prod_one_sub_ge_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf0 a (Finset.mem_insert_self _ _)
    have hfas := hf1 a (Finset.mem_insert_self _ _)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - f i) := Finset.prod_nonneg fun i hi => by
      have := hf1 i (Finset.mem_insert_of_mem hi)
      exact sub_nonneg.mpr this
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 := by
      calc
        ∏ i ∈ s, (1 - f i) ≤ ∏ _i ∈ s, (1 : ℝ) := Finset.prod_le_prod₀
          (fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi)))
          (fun i hi => by linarith [hf0 i (Finset.mem_insert_of_mem hi)])
        _ = 1 := by simp
    have hsum0 := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg hfa (sub_nonneg.mpr hP1), hsum0]

private theorem primesLE_eq_Ioc_primes (N : ℕ) :
    Nat.primesLE N = (Finset.Ioc 0 N).filter Nat.Prime := by
  classical
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- An absolute lower bound for the finite square-factor correction. -/
theorem product_one_sub_ge_half {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hsum : ∑ i ∈ s, f i ≤ 1 / 2) :
    1 / 2 ≤ ∏ i ∈ s, (1 - f i) := by
  have h := prod_one_sub_ge_one_sub_sum s f hf0 hf1
  linarith

/-- The unmarked interval is exactly the difference of the two ordinary
prime-prefix sets. -/
theorem unmarkedPrimes_eq_prefix_sdiff (Y Z : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z =
      Nat.primesLE ⌊Z⌋₊ \ Nat.primesLE ⌊Y⌋₊ := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpPrime := hp'.2.1
    have hpY : Y < (p : ℝ) := hp'.2.2.1
    have hpZ : (p : ℝ) ≤ Z := hp'.2.2.2.1
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor_iff hZ |>.mpr hpZ, hpPrime⟩, ?_⟩
    intro hpSmall
    have hpSmall' := Nat.mem_primesLE.mp hpSmall
    have hpLE : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp hpSmall'.1
    linarith
  · intro hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpPrimeData := Nat.mem_primesLE.mp hp'.1
    have hpY : Y < (p : ℝ) := by
      by_contra h
      have hpLE : (p : ℝ) ≤ Y := le_of_not_gt h
      have hpSmall : p ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY).mpr hpLE
      exact hp'.2 (Nat.mem_primesLE.mpr ⟨hpSmall, hpPrimeData.2⟩)
    have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff hZ).mp hpPrimeData.1
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpPrimeData.2, hpY, hpZ, by simp⟩
    apply Finset.mem_range.mpr
    omega

/-- The reciprocal Euler factors over an unmarked prime interval are the
ratio of the two ordinary Euler products. -/
theorem unmarkedPrimeEulerFactor_eq_ratio (Y Z : ℝ) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hYZ : Y ≤ Z) :
    (∏ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
      (1 - (p : ℝ)⁻¹)) = Artin.MarkedSource.eulerV Z / Artin.MarkedSource.eulerV Y := by
  let PY := Nat.primesLE ⌊Y⌋₊
  let PZ := Nat.primesLE ⌊Z⌋₊
  have hsubset : PY ⊆ PZ := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    apply Nat.mem_primesLE.mpr
    refine ⟨(Nat.le_floor_iff hZ).mpr ?_, hp'.2⟩
    exact (Nat.le_floor_iff hY).mp hp'.1 |>.trans hYZ
  have hset := unmarkedPrimes_eq_prefix_sdiff Y Z hY hZ
  have hsplit := Finset.prod_sdiff hsubset (f := fun p : ℕ =>
    (1 : ℝ) - (p : ℝ)⁻¹)
  have hratio :
      (∏ p ∈ PZ \ PY, (1 - (p : ℝ)⁻¹)) =
        (∏ p ∈ PZ, (1 - (p : ℝ)⁻¹)) /
          (∏ p ∈ PY, (1 - (p : ℝ)⁻¹)) := by
    have hpos : 0 < ∏ p ∈ PY, (1 - (p : ℝ)⁻¹) := by
      unfold PY
      exact Artin.RoughCompanion.eulerV_pos Y
    rw [← hsplit]
    field_simp [ne_of_gt hpos]
  rw [hset, hratio]
  rfl

/-- The square-reciprocal mass on the actual allowed prime interval is at
most one half once its lower endpoint is at least two. -/
theorem unmarkedPrime_squareMass_le_half (Y Z : ℝ) (hY : 2 ≤ Y) (hZ : 0 ≤ Z) :
    (∑ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
      ((p : ℝ)⁻¹) ^ 2) ≤ 1 / 2 := by
  let s := Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z
  have hsub : s ⊆ Finset.Icc 3 ⌊Z⌋₊ := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpprime := hp'.2.1
    have hp3 : 3 ≤ p := by
      have hgt : Y < (p : ℝ) := hp'.2.2.1
      have hthreeR : (2 : ℝ) < p := lt_of_le_of_lt hY hgt
      have hthreeNat : 2 < p := by exact_mod_cast hthreeR
      omega
    have hpZ : (p : ℝ) ≤ Z := hp'.2.2.2.1
    exact Finset.mem_Icc.mpr ⟨hp3, Nat.le_floor_iff hZ |>.mpr hpZ⟩
  have hsum :
      (∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2) ≤
        ∑ p ∈ Finset.Icc 3 ⌊Z⌋₊, ((p : ℝ)⁻¹) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact sq_nonneg ((p : ℝ)⁻¹)
  calc
    _ = ∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2 := rfl
    _ ≤ ∑ p ∈ Finset.Icc 3 ⌊Z⌋₊, ((p : ℝ)⁻¹) ^ 2 := hsum
    _ ≤ 1 / 2 := reciprocalSquareTail_le_half _

/-- On a prime set whose square-reciprocal mass is bounded, the factors
`1 + 1/p` dominate the reciprocal Euler factors up to an absolute constant. -/
theorem primeProduct_lower_from_squareMass {s : Finset ℕ}
    (hsum : (∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2) ≤ 1 / 2)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (1 / 2) / (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) ≤
      ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  have hq := product_one_sub_ge_half s (fun p => ((p : ℝ)⁻¹) ^ 2)
    (fun p _ => sq_nonneg _)
    (fun p hp' => by
      have hprime := hp p hp'
      have hp2 : 1 ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
      have hi : 0 ≤ (p : ℝ)⁻¹ := by positivity
      have hi1 : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hp2
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)])
    (by simpa using hsum)
  have hden : 0 < ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp'
    have hprime := hp p hp'
    have hp2 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp2
    linarith
  have hfactor : ∀ p ∈ s,
      1 + (p : ℝ)⁻¹ = (1 - ((p : ℝ)⁻¹) ^ 2) / (1 - (p : ℝ)⁻¹) := by
    intro p hp'
    have hprime := hp p hp'
    have hp2 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp2
    let z : ℝ := (p : ℝ)⁻¹
    have hz : 1 - z ≠ 0 := ne_of_gt (by dsimp [z]; linarith)
    change 1 + z = (1 - z ^ 2) / (1 - z)
    field_simp [hz]
    ring
  calc
    (1 / 2) / (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) ≤
        (∏ p ∈ s, (1 - ((p : ℝ)⁻¹) ^ 2)) /
          (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) :=
      div_le_div_of_nonneg_right hq (le_of_lt hden)
    _ = ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp'
      rw [hfactor p hp']

/-- The finite cofactor product dominates the ratio of the two exact
ordinary Euler products, with a uniform square-factor loss. -/
theorem unmarkedProduct_lower_from_eulerV (Y Z : ℝ) (hY : 2 ≤ Y)
    (hZ : 0 ≤ Z) (hYZ : Y ≤ Z) :
    ((1 / 2 : ℝ) * Artin.MarkedSource.eulerV Y) / Artin.MarkedSource.eulerV Z ≤
      ∏ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
        (1 + (p : ℝ)⁻¹) := by
  have hsquare := unmarkedPrime_squareMass_le_half Y Z (by linarith) hZ
  have hp : ∀ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z, Nat.Prime p :=
    fun p hp => Artin.CofactorAsymptotics.unmarkedPrimes_prime ∅ Y Z hp
  have hbasic := primeProduct_lower_from_squareMass hsquare hp
  have hratio := unmarkedPrimeEulerFactor_eq_ratio Y Z (by linarith) hZ hYZ
  have hposY := Artin.RoughCompanion.eulerV_pos Y
  have hposZ := Artin.RoughCompanion.eulerV_pos Z
  have hEq :
      ((1 / 2 : ℝ) * Artin.MarkedSource.eulerV Y) / Artin.MarkedSource.eulerV Z =
      (1 / 2) / (Artin.MarkedSource.eulerV Z / Artin.MarkedSource.eulerV Y) := by
    field_simp [ne_of_gt hposY, ne_of_gt hposZ]
  rw [hratio] at hbasic
  rw [hEq]
  exact hbasic

/-- The logarithmic prime moment used in the cofactor argument. This is an
immediate consequence of the pinned PNT archive's explicit log-prime sum
formula; restricting to primes above any fixed lower cutoff only decreases it. -/
theorem classicalCofactorLogMoment :
    ∀ Y : ℝ, 1 ≤ Y → ∀ᶠ Z : ℝ in atTop,
      (∑ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
        Real.log (p : ℝ) / ((p : ℝ) + 1)) ≤ (4 / 3 : ℝ) * Real.log Z := by
  intro Y hY
  let C : ℝ := Real.log 4 + 4
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop (Real.exp (3 * C))] with Z hZ
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZ
  have hZlog : 3 * C ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos (3 * C)) hZ
    simpa using this
  have hZone : 1 ≤ Z := by
    have h : 1 ≤ Real.exp (3 * C) := Real.one_le_exp (by linarith)
    exact h.trans hZ
  have hprimeSum := Erdos970.Mertens.sum_log_prime_div_eq_log hZone
  have hprimeUpper :
      (∑ p ∈ Nat.primesLE ⌊Z⌋₊, Real.log (p : ℝ) / (p : ℝ)) ≤
        Real.log Z + C := by
    rw [primesLE_eq_Ioc_primes]
    have hh := (abs_le.mp hprimeSum).2
    dsimp [C]
    linarith
  have hsubset : Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z ⊆
      Nat.primesLE ⌊Z⌋₊ := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Nat.mem_primesLE.mpr
    exact ⟨Nat.le_floor hp'.2.2.2.1, hp'.2.1⟩
  have hsum :
      (∑ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
        Real.log (p : ℝ) / ((p : ℝ) + 1)) ≤
      ∑ p ∈ Nat.primesLE ⌊Z⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
          Real.log (p : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Artin.CofactorAsymptotics.unmarkedPrimes_prime ∅ Y Z hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        have hden : 0 < (p : ℝ) := by positivity
        exact div_le_div_of_nonneg_left hlog hden (by linarith)
      _ ≤ ∑ p ∈ Nat.primesLE ⌊Z⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
          intro p hp _
          have hprime := (Nat.mem_primesLE.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          exact div_nonneg hlog (by positivity))
  calc
    _ ≤ Real.log Z + C := hsum.trans hprimeUpper
    _ ≤ (4 / 3 : ℝ) * Real.log Z := by nlinarith [hZlog]

/-- The full ordinary-prime cofactor product bound follows from the classical
Euler-product Mertens upper and lower estimates. -/
theorem classicalCofactorProductLower :
    ∃ c₀ Y₀ : ℝ, 0 < c₀ ∧ 1 < Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → ∀ᶠ Z : ℝ in atTop,
        c₀ * Real.log Z / Real.log Y ≤
          ∏ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
            (1 + 1 / (p : ℝ)) := by
  obtain ⟨c, hc, hLower⟩ := classicalMertensLower
  obtain ⟨G, hG, hUpper⟩ := classicalMertensUpper
  obtain ⟨yLower, hyLower⟩ := Filter.eventually_atTop.mp hLower
  obtain ⟨zUpper, hzUpper⟩ := Filter.eventually_atTop.mp hUpper
  let Y₀ := max yLower 2
  have hY₀ : 1 < Y₀ := by dsimp [Y₀]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc₀ : 0 < c / (2 * G) := div_pos hc (by positivity)
  refine ⟨c / (2 * G), Y₀, hc₀, hY₀, ?_⟩
  intro Y hY
  have hYtwo : 2 ≤ Y := le_trans (le_max_right yLower 2) hY
  have hYlower : c / Real.log Y ≤ Artin.MarkedSource.eulerV Y :=
    hyLower Y (le_trans (le_max_left yLower 2) hY)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  filter_upwards [eventually_ge_atTop zUpper, eventually_ge_atTop Y] with Z hzU hzY
  have hYZ : Y ≤ Z := hzY
  have hZtwo : 2 ≤ Z := le_trans hYtwo hYZ
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hZlower : zUpper ≤ Z := hzU
  have hZupper : Artin.MarkedSource.eulerV Z ≤ G / Real.log Z := hzUpper Z hZlower
  have hLowerMul : c ≤ Artin.MarkedSource.eulerV Y * Real.log Y :=
    (div_le_iff₀ hlogY).mp hYlower
  have hUpperMul : Artin.MarkedSource.eulerV Z * Real.log Z ≤ G :=
    (le_div_iff₀ hlogZ).mp hZupper
  have hratio :
      (c * Real.log Z) / (G * Real.log Y) ≤
        Artin.MarkedSource.eulerV Y / Artin.MarkedSource.eulerV Z := by
    rw [div_le_div_iff₀ (mul_pos hG hlogY) (Artin.RoughCompanion.eulerV_pos Z)]
    calc
      c * Real.log Z * Artin.MarkedSource.eulerV Z =
          c * (Artin.MarkedSource.eulerV Z * Real.log Z) := by ring
      _ ≤ (Artin.MarkedSource.eulerV Y * Real.log Y) * G := by
        apply mul_le_mul hLowerMul hUpperMul
        · exact le_of_lt (mul_pos (Artin.RoughCompanion.eulerV_pos Z) hlogZ)
        · exact le_of_lt (mul_pos (Artin.RoughCompanion.eulerV_pos Y) hlogY)
      _ = Artin.MarkedSource.eulerV Y * (G * Real.log Y) := by ring
  have hbase := unmarkedProduct_lower_from_eulerV Y Z hYtwo (by linarith) hYZ
  have hscale :
      (1 / 2 : ℝ) * (Artin.MarkedSource.eulerV Y / Artin.MarkedSource.eulerV Z) ≤
        ∏ p ∈ Artin.CofactorAsymptotics.unmarkedPrimes ∅ Y Z,
          (1 + 1 / (p : ℝ)) := by
    have hEq :
        (1 / 2 : ℝ) * (Artin.MarkedSource.eulerV Y / Artin.MarkedSource.eulerV Z) =
          ((1 / 2 : ℝ) * Artin.MarkedSource.eulerV Y) /
            Artin.MarkedSource.eulerV Z := by ring
    rw [hEq]
    simpa [one_div] using hbase
  have hdesired :
      c / (2 * G) * Real.log Z / Real.log Y ≤
        (1 / 2 : ℝ) * (Artin.MarkedSource.eulerV Y / Artin.MarkedSource.eulerV Z) := by
    have hmul := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      c / (2 * G) * Real.log Z / Real.log Y =
          (1 / 2 : ℝ) * ((c * Real.log Z) / (G * Real.log Y)) := by
            field_simp [ne_of_gt hG, ne_of_gt hlogY]
      _ ≤ _ := hmul
  exact hdesired.trans hscale

/-- Discharge the complete classical cofactor-products input in the
accepted-source package. -/
theorem classicalCofactorProducts : Artin.ClassicalCofactorProducts := by
  obtain ⟨c₀, Y₀, hc₀, hY₀, hproduct⟩ := classicalCofactorProductLower
  refine ⟨c₀, Y₀, hc₀, hY₀, hproduct, ?_⟩
  intro Y hY
  exact classicalCofactorLogMoment Y (by linarith)

#print axioms prod_one_sub_ge_one_sub_sum
#print axioms product_one_sub_ge_half
#print axioms primeProduct_lower_from_squareMass
#print axioms unmarkedPrime_squareMass_le_half
#print axioms classicalCofactorLogMoment
#print axioms classicalCofactorProductLower
#print axioms classicalCofactorProducts

end PrimitiveRootPrimes
