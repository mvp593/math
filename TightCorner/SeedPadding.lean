/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Probability.MatroidProphet.FiniteBits
import OAI.Probability.MatroidProphet.SeedLaw
import OAI.Probability.MatroidProphet.ProductSplit

/-! Uniform Bernoulli seed coordinates may be padded with unused independent coordinates
without changing the expectation of a function that only depends on the used set. -/

namespace OAI.MatroidProphet

open Finset

/-- If a function of a sampled subset only depends on its intersection with `U`, then
coordinates in `V \ U` do not affect its Bernoulli expectation. -/
theorem bitsExpectation_ignores_complement
    {α : Type*} [DecidableEq α]
    (q : α → ℝ) (V U : Finset α) (hU : U ⊆ V)
    (f : Finset α → ℝ)
    (hf : ∀ S ⊆ V, f S = f (S ∩ U)) :
    bitsExpectation q V f = bitsExpectation q U f := by
  rw [bitsExpectation_split q V U hU]
  have hinner : ∀ S ⊆ V \ U,
      bitsExpectation q U (fun T => f (S ∪ T)) = bitsExpectation q U f := by
    intro S hS
    apply bitsExpectation_congr q U
    intro T hT
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr (by
      intro x hxS hxU
      have hxnot := (Finset.mem_sdiff.mp (hS hxS)).2
      exact hxnot hxU)
    have hinter : (S ∪ T) ∩ U = T := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS | hxT, hxU⟩
        · exact (Finset.disjoint_left.mp hdisj hxS hxU).elim
        · exact hxT
      · intro hxT
        exact ⟨Or.inr hxT, hT hxT⟩
    rw [hf (S ∪ T) (union_subset (hS.trans sdiff_subset) (hT.trans hU)), hinter]
  have houter := bitsExpectation_congr q (V \ U) (fun S hS => hinner S hS)
  rw [houter, bitsExpectation_const]

/-- A direct padding formula: extending the Bernoulli universe from `U` to `V` leaves
expectations unchanged for a payoff evaluated only on the sampled coordinates in `U`. -/
theorem bitsExpectation_restrict_depends_only
    {α : Type*} [DecidableEq α]
    (q : α → ℝ) (V U : Finset α) (hU : U ⊆ V)
    (f : Finset α → ℝ) :
    bitsExpectation q V (fun S => f (S ∩ U)) = bitsExpectation q U f := by
  calc
    bitsExpectation q V (fun S => f (S ∩ U)) =
        bitsExpectation q U (fun S => f (S ∩ U)) := by
          apply bitsExpectation_ignores_complement q V U hU
          intro S hS
          simp [Finset.inter_assoc]
    _ = bitsExpectation q U f := by
          apply bitsExpectation_congr q U
          intro S hS
          rw [Finset.inter_eq_left.mpr hS]

/-- The corresponding marginalization formula for the fair/biased finite seed measure: the
law of the used coordinates is unchanged when irrelevant coordinates are retained in the seed. -/
theorem integral_bernoulliSeedLaw_restrict
    {k : ℕ} (q : Fin k → ℝ)
    (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1)
    (U : Finset (Fin k)) (f : Finset (Fin k) → ℝ) :
    (∫ r, f (seedSet r ∩ U) ∂bernoulliSeedLaw q h0 h1) =
      bitsExpectation q U f := by
  rw [integral_bernoulliSeedLaw]
  have hrewrite : bitsExpectation q Finset.univ
      (fun S => f (seedSet (setSeed S) ∩ U)) =
      bitsExpectation q Finset.univ (fun S => f (S ∩ U)) := by
    apply bitsExpectation_congr
    intro S hS
    rw [seedSet_setSeed]
  rw [hrewrite]
  have hU : U ⊆ (Finset.univ : Finset (Fin k)) := by
    intro x hx
    simp
  exact bitsExpectation_restrict_depends_only q Finset.univ U hU f

end OAI.MatroidProphet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
