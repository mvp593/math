import Artin.MarkedSource
import ArtinPrimitiveRoots.TypeII.Defs
import WeightIdentity

open scoped BigOperators

namespace PrimitiveRootPrimes

local notation "XBand" => ArtinPrimitiveRoots.TypeII.primeBand
local notation "BForm" => Artin.MarkedSource.primeBand

theorem archived_primeBand_eq (x a : ℝ) : BForm a x = XBand x a := by
  classical
  ext p
  unfold ArtinPrimitiveRoots.TypeII.primeBand
  rw [Artin.MarkedSource.primeBand_eq_markedBandTail, Artin.MarkedBandTail.mem_primeBand]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hb := Nat.le_floor_iff (Real.exp_pos (2 * Real.rpow (Real.log x) a)).le (n := p)
  rw [hb]
  tauto

theorem archived_markedWeight_eq {K : ℕ} (b : Artin.MarkedSource.Bands K)
    (q x : ℝ) {h : ℕ} (hh : h ≠ 0) :
    Artin.MarkedSource.markedWeight b q x h =
      ArtinPrimitiveRoots.TypeII.markedWeight x K b.exponent q h := by
  classical
  have hω (i : Fin K) : Artin.ConcreteSelector.primeCount (b.group x i) h =
      ArtinPrimitiveRoots.TypeII.bandOmega x (b.exponent i) h := by
    unfold Artin.ConcreteSelector.primeCount Artin.MarkedSource.Bands.group
      ArtinPrimitiveRoots.TypeII.bandOmega
    rw [archived_primeBand_eq]
    congr 1
    ext p
    rw [Finset.mem_inter, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · exact fun H => ⟨H.2, H.1.2.1⟩
    · exact fun H => ⟨⟨(Finset.mem_filter.mp H.1).2.1, H.2, hh⟩, H.1⟩
  have hV (i : Fin K) : b.mass x i =
      ArtinPrimitiveRoots.TypeII.bandMass x (b.exponent i) := by
    simp only [Artin.MarkedSource.Bands.mass, Artin.MarkedSource.Bands.group,
      archived_primeBand_eq, ArtinPrimitiveRoots.TypeII.bandMass, one_div]
  rw [Artin.MarkedSource.markedWeight]
  simp only [hω, hV, marked_weight_product, ArtinPrimitiveRoots.TypeII.markedWeight,
    ArtinPrimitiveRoots.TypeII.markedOmega]
  have hpos (i : Fin K) : 0 < ArtinPrimitiveRoots.TypeII.bandOmega x (b.exponent i) h ↔
      ∃ p ∈ XBand x (b.exponent i), p ∣ h := by
    rw [ArtinPrimitiveRoots.TypeII.bandOmega, Finset.card_pos, Finset.Nonempty]
    simp only [Finset.mem_filter]
  simp only [hpos]

theorem archived_mass_eq {K : ℕ} (b : Artin.MarkedSource.Bands K) (x : ℝ) (i : Fin K) :
    b.mass x i = ArtinPrimitiveRoots.TypeII.bandMass x (b.exponent i) := by
  simp only [Artin.MarkedSource.Bands.mass, Artin.MarkedSource.Bands.group,
    archived_primeBand_eq, ArtinPrimitiveRoots.TypeII.bandMass, one_div]

theorem archived_markedInvariant {K : ℕ} {b : Artin.MarkedSource.Bands K} {x : ℝ}
    {F : ℕ → ℂ} (h : Artin.MarkedSource.InvariantSelector b x F) :
    ArtinPrimitiveRoots.TypeII.IsMarkedInvariant x K b.exponent F := by
  classical
  refine ⟨h.1, fun p n hp _ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero]
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact h.2 i p (by simpa only [Artin.MarkedSource.Bands.group, archived_primeBand_eq] using hi) n hn

theorem archived_roughCutoff_eq (x : ℝ) :
    Artin.MarkedSource.W x = ArtinPrimitiveRoots.TypeII.roughCutoff x := by
  change Real.exp (Real.rpow (Real.log x) (6 / 25)) =
    Real.exp (Real.rpow (Real.log x) (24 / 100))
  congr 2
  norm_num

theorem archived_isRough_iff_roughAbove (x : ℝ) (n : ℕ) :
    Artin.MarkedCriterion.IsRough (Artin.MarkedSource.W x) n ↔
      ArtinPrimitiveRoots.TypeII.roughAbove n (ArtinPrimitiveRoots.TypeII.roughCutoff x) := by
  rw [archived_roughCutoff_eq]
  rfl

theorem mem_xu_dyadicIntegers {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H ↔ H ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * H := by
  classical
  simp only [ArtinPrimitiveRoots.TypeII.dyadicIntegers, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)]
  tauto

/-- Fixed default scales for a selected coefficient family when no dyad is active. -/
theorem fallback_scales {δ c₁ c₂ : ℝ} (hδ : 2 * δ < 1) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.rpow x δ ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x := by
  open Filter in
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hδ)).eventually_ge_atTop (1 / c₁)),
    eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  have hxpos : 0 < x := by linarith
  have hfactor : 1 ≤ c₁ * x ^ (1 - 2 * δ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc₁).mp hx
  have hs (h : 0 ≤ c₁ * x) : Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) = c₁ * x := by
    simpa only [pow_two] using Real.sq_sqrt h
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_⟩
  · calc
      (Real.rpow x δ)^2 = x ^ (2 * δ) := by
        rw [pow_two]
        change x ^ δ * x ^ δ = x ^ (2 * δ)
        rw [← Real.rpow_add hxpos, two_mul]
      _ ≤ (c₁ * x ^ (1 - 2 * δ)) * x ^ (2 * δ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hxpos.le (2 * δ))
      _ = c₁ * x := by
        rw [mul_assoc, ← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
  · rw [hs (mul_nonneg hc₁.le hxpos.le)]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hc₁₂ hxpos.le⟩

/-- Transfer the source's roughness and logarithmic coefficient bounds to a
coefficient truncated to an arbitrary finite subset of a dyad. This is the
first-variable analogue of `archived_beta_on_dyad` and feeds dynamically
selected source intervals into `CoefficientFamily`. -/
theorem archived_alpha_on_dyad {x C H : ℝ} (hx : 1 ≤ x) (hH : 0 ≤ H)
    {S : Finset ℕ} (hS : ∀ n ∈ S, H ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * H)
    (alpha : ℕ → ℂ)
    (hAlpha : ∀ n ∈ S,
      ‖alpha n‖ ≤ (Real.log x) ^ C ∧
        (alpha n ≠ 0 → Artin.MarkedCriterion.IsRough (Artin.MarkedSource.W x) n)) :
    let alpha' : ℕ → ℂ := fun n => if n ∈ S then alpha n else 0
    (∀ n, alpha' n ≠ 0 →
      n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H ∧
        ArtinPrimitiveRoots.TypeII.roughAbove n
          (ArtinPrimitiveRoots.TypeII.roughCutoff x)) ∧
    (∀ n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H,
      ‖alpha' n‖ ≤ Real.rpow (Real.log x) C) := by
  classical
  dsimp only
  constructor
  · intro n hn
    by_cases hs : n ∈ S
    · simp only [ite_eq_left hs] at hn
      refine ⟨(mem_xu_dyadicIntegers hH n).mpr (hS n hs), ?_⟩
      exact (archived_isRough_iff_roughAbove x n).mp ((hAlpha n hs).2 hn)
    · exact (hn (ite_eq_right hs)).elim
  · intro n _
    change ‖if n ∈ S then alpha n else 0‖ ≤ (Real.log x) ^ C
    by_cases hs : n ∈ S
    · simpa only [ite_eq_left hs] using (hAlpha n hs).1
    · rw [ite_eq_right hs, norm_zero]
      exact Real.rpow_nonneg (Real.log_nonneg hx) _

theorem archived_beta_on_dyad {x C H : ℝ} (hx : 1 ≤ x) (hH : 0 ≤ H)
    {T : Finset ℕ} (hT : Artin.MarkedSource.InDyad H T) {β : ℕ → ℂ}
    (hβ : Artin.MarkedSource.CoefficientOn x C T β) :
    let β' : ℕ → ℂ := fun n => if n ∈ T then β n else 0
    (∀ n, β' n ≠ 0 → n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H ∧
      ArtinPrimitiveRoots.TypeII.roughAbove n (ArtinPrimitiveRoots.TypeII.roughCutoff x)) ∧
    (∀ n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H, ‖β' n‖ ≤ Real.rpow (Real.log x) C) := by
  classical
  dsimp only
  constructor
  · intro n hn
    by_cases ht : n ∈ T
    · simp only [ite_eq_left ht] at hn
      refine ⟨(mem_xu_dyadicIntegers hH n).mpr (hT n ht), ?_⟩
      rw [← archived_roughCutoff_eq]
      exact (hβ n ht).2 hn
    · exact (hn (ite_eq_right ht)).elim
  · intro n _
    change ‖if n ∈ T then β n else 0‖ ≤ (Real.log x) ^ C
    by_cases ht : n ∈ T
    · simpa only [ite_eq_left ht] using (hβ n ht).1
    · rw [ite_eq_right ht, norm_zero]
      exact Real.rpow_nonneg (Real.log_nonneg hx) _

theorem archived_bilinear_zeroExtend {K : ℕ} (b : Artin.MarkedSource.Bands K)
    (q x H : ℝ) (hH : 0 ≤ H) (S T : Finset ℕ)
    (hS : ∀ m ∈ S, 1 < m) (hT : Artin.MarkedSource.InDyad H T)
    (hTpos : ∀ n ∈ T, 0 < n) (α β F : ℕ → ℂ) :
    Artin.MarkedReplacement.bilinear S T α β (fun h =>
      F h * (Artin.MarkedSource.markedWeight b q x h : ℂ)) =
    ∑ m ∈ S, ∑ n ∈ ArtinPrimitiveRoots.TypeII.dyadicIntegers H,
      α m * (if n ∈ T then β n else 0) * F (m * n - 1) *
        (ArtinPrimitiveRoots.TypeII.markedWeight x K b.exponent q (m * n - 1) : ℂ) := by
  unfold Artin.MarkedReplacement.bilinear
  apply Finset.sum_congr rfl
  intro m hm
  have hTD : T ⊆ ArtinPrimitiveRoots.TypeII.dyadicIntegers H := fun n hn =>
    (mem_xu_dyadicIntegers hH n).mpr (hT n hn)
  calc
    _ = ∑ n ∈ T, α m * (if n ∈ T then β n else 0) * F (m * n - 1) *
          (ArtinPrimitiveRoots.TypeII.markedWeight x K b.exponent q (m * n - 1) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hp : 1 < m * n := (hS m hm).trans_le
        (Nat.le_mul_of_pos_right _ (hTpos n hn))
      dsimp only
      simp only [ite_eq_left hn, archived_markedWeight_eq b q x (Nat.sub_ne_zero_of_lt hp), mul_assoc]
    _ = _ := by
      apply Finset.sum_subset hTD
      intro n _ hn
      rw [ite_eq_right hn]
      simp

#print axioms archived_primeBand_eq
#print axioms archived_markedWeight_eq
#print axioms archived_mass_eq
#print axioms archived_markedInvariant
#print axioms archived_roughCutoff_eq
#print axioms archived_isRough_iff_roughAbove
#print axioms archived_alpha_on_dyad
#print axioms mem_xu_dyadicIntegers
#print axioms fallback_scales
#print axioms archived_beta_on_dyad
#print axioms archived_bilinear_zeroExtend

end PrimitiveRootPrimes
