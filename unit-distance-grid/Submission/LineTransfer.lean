import Submission.UltraWitness

namespace OAI.PlanarUnitDistances.AlgebraicObstruction
open Filter Polynomial UnitDistances.UltraField UnitDistances.ExactSmallHeightField
open UnitDistances.ExactHeightObstruction PowerGrowth GridRefinement

/-- When the left locus is plane-generic and the right locus is a line, run
extraction at 6×4 and use the five-generator budget. The input is already
oriented so that the line supplies the four anchors. -/
theorem plane_line_six_four (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n) (H : Hypotheses U t J P E K e ell)
    (L : Subfield (UltraCurve.CU U)) [Countable L]
    (s c : L) (hs : s ≠ 0)
    (hplane : DenseLoci.Uniform U t A id star)
    (hright : ∀ r : ℕ → ℂ, (∀ᶠ n in U, r n ∈ B n) → w U r = (s : UltraCurve.CU U)*z U r+c) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) := UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
    P A B E hsub hA hB he K e ell (fun _ => rfl) H
    (fun p : ℂ => ![p,star p]) (fun r : ℂ => fun _ : Fin 1 => r)
    (by intro i; fin_cases i <;> simp) (fun _ => rfl)
    (LocusBlocks.plane_uniformBlocks U t ht A id star hplane)
    (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (b : B n) => (b:ℂ))
      (fun _ => Subtype.val_injective)) 5 3 L
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow, ← map_one (mk U (fun _ => ℂ)), ← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  have hsc (q : L) : (q : UltraCurve.CU U) = algebraMap L (UltraCurve.CU U) q := rfl
  have hline : ∀ j, G.b j = (s : UltraCurve.CU U)*G.a j+c := by
    intro j
    have hmem : ∀ᶠ n in U, r j n ∈ B n := by
      filter_upwards [hgrid] with n hn
      exact (hn 0 j).2.1
    have heq := hright (r j) hmem
    rw [ha,hb]
    rw [hsc s,hsc c]
    simpa only [hsc] using heq
  let f : L[X][X] := X-C (C s*X+C c)
  have hf : f ≠ 0 := by
    intro h
    have h₁ := congrArg (fun f : L[X][X] => f.coeff 1) h
    simp [f] at h₁
  have hroot : ∀ j, f.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0 := by
    intro j
    simp [f, hline j, hsc]
  have hj : AlgebraicIndependent L (Sum.elim (PlaneParameters G.z G.w) G.a) := by
    simp only [hz,hw,ha]
    apply joint_single_anchors
    convert hjoint using 1
    funext ij
    rcases ij with ⟨i,j⟩ | ij
    · fin_cases j <;> rfl
    · rfl
  have ha' : AlgebraicIndependent L G.a := hj.comp Sum.inr Sum.inr_injective
  have hb' : Function.Injective G.b := by
    rw [hb]
    apply star_anchor_injective
    rw [← ha]
    exact ha'.injective
  apply plane_curve_witness G L I hI f hf hroot hj hb'
  exact Or.inr ⟨rfl,s,c,hs,hline⟩

end OAI.PlanarUnitDistances.AlgebraicObstruction
