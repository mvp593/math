import Submission.HeightLabels

namespace OAI.PlanarUnitDistances.AlgebraicObstruction
open Filter UnitDistances.UltraField

variable {U : Ultrafilter ℕ} {t J : ℕ → ℝ} {P : ℕ → Finset ℂ}
  {E : ℕ → ℂ → ℂ → Prop} {K : ℕ → Type}
  [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
  {e : ∀ n,K n →+* ℂ} {ell : ∀ n,ℂ → ℂ → K n}

omit [∀ n, IsGalois ℚ (K n)] in
/-- Reorient the actual labelled graph before selecting a grid, so that a
line on either side can supply the anchors. The labels need not be symmetric. -/
theorem Hypotheses.transpose (H : Hypotheses U t J P E K e ell) :
    Hypotheses U t J P (fun n a b => E n b a) K e (fun n a b => ell n b a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n a ha b hb he
    exact H.nonzero n b hb a ha he
  · intro n a ha b hb he
    have h := H.distance n b hb a ha he
    calc
      (a-b)*(star a-star b) = (b-a)*(star b-star a) := by ring
      _ = _ := h
  · obtain ⟨c,hc,h⟩ := H.large
    exact ⟨c,hc,fun n a ha b hb he => h n b hb a ha he⟩
  · obtain ⟨b,hb,h⟩ := H.rectangle
    refine ⟨b,hb,?_⟩
    intro n p hp p' hp' r hr r' hr' e₁ e₂ e₃ e₄
    simpa only [mul_comm (ell n r p') (ell n r' p)] using
      h n r hr r' hr' p hp p' hp' e₁ e₃ e₂ e₄
  · intro n a ha b hb he c hc hab
    exact H.no_circle n b hb a ha he c hc hab.symm

lemma transpose_edge_count (A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop) (n : ℕ) :
    (GenericGrid.edges (fun n (b : B n) (a : A n) => E n a b) n).card =
    (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card := by
  have h := (mass_indicator (B n) (A n) (fun b a => E n a b)).symm.trans
    ((show FiniteGraphPruning.mass (indicator (fun b a => E n a b)) (B n) (A n) =
      FiniteGraphPruning.mass (indicator (E n)) (A n) (B n) from by
      classical
      unfold FiniteGraphPruning.mass
      exact Finset.sum_comm).trans (mass_indicator (A n) (B n) (E n)))
  exact_mod_cast h

end OAI.PlanarUnitDistances.AlgebraicObstruction
