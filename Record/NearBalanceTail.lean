import Record.WeightedTail

namespace OAI.QuantitativeVanDerWaerden

open scoped BigOperators
open FairBitTail

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

/-- A support is near-balanced when neither Boolean color occupies less than
`(1/2 - ε)` of it. -/
noncomputable def nearBalanceBad (S : Finset Label) (ε : ℝ) : Finset (Label → Bool) := by
  classical
  exact Finset.univ.filter fun ω =>
    ∃ b : Bool, ((1 / 2 : ℝ) - ε) * (S.card : ℝ) >
      ((S.filter fun i => ω i = b).card : ℝ)

@[simp] theorem mem_nearBalanceBad (S : Finset Label) (ε : ℝ) (ω : Label → Bool) :
    ω ∈ nearBalanceBad S ε ↔
      ∃ b : Bool, ((1 / 2 : ℝ) - ε) * (S.card : ℝ) >
        ((S.filter fun i => ω i = b).card : ℝ) := by
  classical
  simp [nearBalanceBad]

/-- A sharper balanced-coloring tail, obtained from the weighted Chernoff
lemma with unit weights. -/
theorem near_balance_tail (S : Finset Label) (ε : ℝ) (hε : 0 ≤ ε) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
      (nearBalanceBad S ε) ≤ 2 * Real.exp (-2 * ε ^ 2 * (S.card : ℝ)) := by
  classical
  let w : Label → ℝ := fun _ => 1
  have hsub : nearBalanceBad S ε ⊆ weightedBad S w ε := by
    intro ω hω
    rw [mem_nearBalanceBad] at hω
    rw [mem_weightedBad]
    rcases hω with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [weightedDeviation_eq]
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    have hbc : ((S.filter fun i => ω i = b).card : ℝ) <
        ((1 / 2 : ℝ) - ε) * (S.card : ℝ) := hb
    nlinarith
  have hprob := weightedBad_tail S w ε 1 hε (by norm_num) (by
    intro i hi
    simp [w])
  have hprob' := hprob
  change (∑ ω ∈ weightedBad S w ε,
      FiniteProbability.bernoulliWeight (1 / 2) ω) ≤ _ at hprob'
  simp_rw [bernoulli_half_eq_fairWeight] at hprob'
  unfold FiniteProbability.prob
  simp_rw [bernoulli_half_eq_fairWeight]
  calc
    (∑ ω ∈ nearBalanceBad S ε, weight ω) ≤
        ∑ ω ∈ weightedBad S w ε, weight ω := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro ω hω hω'
          exact weight_nonneg ω
    _ ≤ 2 * Real.exp (-(2 * ε ^ 2 * (∑ i ∈ S, w i) / 1)) := hprob'
    _ = 2 * Real.exp (-2 * ε ^ 2 * (S.card : ℝ)) := by
      simp [w]

end OAI.QuantitativeVanDerWaerden
