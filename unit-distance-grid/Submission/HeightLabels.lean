import Submission.OAI.Geometry.UnitDistances.Obstruction
import Submission.DifferentialGrid

/-! The height-transfer calculation is independent of the grid sizes. -/
namespace OAI.PlanarUnitDistances.AlgebraicObstruction
open Filter UnitDistances.UltraField
open UnitDistances.ExactSmallHeightField UnitDistances.ExactHeightObstruction

variable {U : Ultrafilter ℕ} {t J : ℕ → ℝ} {P : ℕ → Finset ℂ}
  {E : ℕ → ℂ → ℂ → Prop} {K : ℕ → Type}
  [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
  {e : ∀ n,K n →+* ℂ} {ell : ∀ n,ℂ → ℂ → K n}

lemma grid_labels_fin {n m : ℕ} [NeZero n] [NeZero m] (hJ : Tendsto J U atTop)
    [Algebra (constants (K := K) hJ) (UltraCurve.CU U)]
    (hcomm : ∀ r : constants (K := K) hJ,
      UltraHeightGrid.complexMap U K e r=algebraMap (constants (K := K) hJ) (UltraCurve.CU U) r)
    (H : Hypotheses U t J P E K e ell) (p : Fin n → ℕ → ℂ) (r : Fin m → ℕ → ℂ)
    (hgrid : ∀ᶠ n in U,∀ i j,p i n∈P n ∧ r j n∈P n ∧ E n (p i n) (r j n)) :
    let l := fun i j => EdgeLabels.label U K e ell (p i) (r j)
    (∀ i j,Transcendental (constants (K := K) hJ) (l i j)) ∧
    (∀ i j,∃ c : constants (K := K) hJ,
      l i j*l 0 0=l i 0*l 0 j*algebraMap (constants (K := K) hJ) (UltraCurve.CU U) c) ∧
    (∀ i j,(z U (p i)-z U (r j))*(w U (p i)-w U (r j))=2-l i j-(l i j)⁻¹) := by
  obtain ⟨c,hc,hlarge⟩ := H.large
  obtain ⟨b,hb,hsmall⟩ := H.rectangle
  refine ⟨?_,?_,?_⟩
  · intro i j
    apply EdgeLabels.transcendental U K J hJ e hcomm ell (p i) (r j) hc
    filter_upwards [hgrid] with n hn
    exact hlarge n _ (hn i j).1 _ (hn i j).2.1 (hn i j).2.2
  · intro i j
    apply EdgeLabels.rectangle U K J hJ e hcomm ell (p i) (p 0) (r j) (r 0) b hb
    · filter_upwards [hgrid] with n hn
      exact ⟨H.nonzero n _ (hn i 0).1 _ (hn i 0).2.1 (hn i 0).2.2,
        H.nonzero n _ (hn 0 j).1 _ (hn 0 j).2.1 (hn 0 j).2.2⟩
    · filter_upwards [hgrid] with n hn
      exact hsmall n _ (hn i j).1 _ (hn 0 j).1 _ (hn i j).2.1 _ (hn i 0).2.1
        (hn i j).2.2 (hn i 0).2.2 (hn 0 j).2.2 (hn 0 0).2.2
  · intro i j
    apply EdgeLabels.distance U K e ell (p i) (r j)
    filter_upwards [hgrid] with n hn
    exact H.distance n _ (hn i j).1 _ (hn i j).2.1 (hn i j).2.2

/-- Label the actual witnesses returned by generic-grid extraction. The
geometry and independence are kept separate from the small-height field. -/
noncomputable def labelGridFin {n m : ℕ} [NeZero n] [NeZero m] (hJ : Tendsto J U atTop)
    [Algebra (constants (K := K) hJ) (UltraCurve.CU U)]
    (hcomm : ∀ r : constants (K := K) hJ,
      UltraHeightGrid.complexMap U K e r=algebraMap (constants (K := K) hJ) (UltraCurve.CU U) r)
    (H : Hypotheses U t J P E K e ell) (p : Fin n → ℕ → ℂ) (r : Fin m → ℕ → ℂ)
    (hgrid : ∀ᶠ n in U,∀ i j,p i n∈P n ∧ r j n∈P n ∧ E n (p i n) (r j n)) :
    GridRefinement.LabelGrid (constants (K := K) hJ) (UltraCurve.CU U) n m where
  z := fun i => z U (p i)
  w := fun i => w U (p i)
  a := fun j => z U (r j)
  b := fun j => w U (r j)
  l := fun i j => EdgeLabels.label U K e ell (p i) (r j)
  trans := (grid_labels_fin hJ hcomm H p r hgrid).1
  rect := (grid_labels_fin hJ hcomm H p r hgrid).2.1
  dist := (grid_labels_fin hJ hcomm H p r hgrid).2.2

lemma star_anchor_injective {m : ℕ} (r : Fin m → ℕ → ℂ)
    (ha : Function.Injective (fun j => z U (r j))) :
    Function.Injective (fun j => w U (r j)) := by
  intro j j' h
  apply ha
  rw [mk_eq_mk] at h ⊢
  filter_upwards [h] with n hn
  exact star_injective hn

end OAI.PlanarUnitDistances.AlgebraicObstruction
