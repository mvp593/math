import Submission.LineTransfer
import Submission.Orientation

namespace OAI.PlanarUnitDistances.AlgebraicObstruction
open Filter Polynomial UnitDistances.UltraField UnitDistances.ExactSmallHeightField
open UnitDistances.ExactHeightObstruction PowerGrowth BivariateMaps GridRefinement FiniteGraphPruning

/-- Transfer for two oriented curve loci. The common-line case is excluded
here and has its own 4×3 transfer. If an anchor line is present one can
select only 6×4, with the affine relation used in the normalization itself. -/
theorem curve_curve_refined (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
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
    (f g : L[X][X]) (hf : Irreducible (bimap (algebraMap L (UltraCurve.CU U)) f))
    (hg : Irreducible (bimap (algebraMap L (UltraCurve.CU U)) g))
    (hfd : f.natDegree ≠ 0) (hgd : g.natDegree ≠ 0)
    (hfs : (Bivariate.swap f).natDegree = f.natDegree) (hgs : (Bivariate.swap g).natDegree ≠ 0)
    (hleft : ∀ p : ℕ → ℂ, (∀ᶠ n in U, p n ∈ A n) → f.eval₂ (aeval (z U p)).toRingHom (w U p) = 0)
    (hright : ∀ r : ℕ → ℂ, (∀ᶠ n in U, r n ∈ B n) → g.eval₂ (aeval (z U r)).toRingHom (w U r) = 0)
    (N : ℕ) (hsize : N = 7 ∨ N = 5 ∧ ∃ s c : L, s ≠ 0 ∧
      ∀ z w : UltraCurve.CU U, g.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c)
    (hunit : g ∣ f → ∀ u v : L, ∃ z w : UltraCurve.CU U, f.eval₂ (aeval z).toRingHom w=0 ∧
      (z-(u : UltraCurve.CU U))*(w-(v : UltraCurve.CU U))≠1) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) := UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
    P A B E hsub hA hB he K e ell (fun _ => rfl) H
    (fun p : ℂ => fun _ : Fin 1 => p) (fun r : ℂ => fun _ : Fin 1 => r) (fun _ => rfl) (fun _ => rfl)
    (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (a : A n) => (a:ℂ))
      (fun _ => Subtype.val_injective))
    (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (b : B n) => (b:ℂ))
      (fun _ => Subtype.val_injective)) N 3 L
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow, ← map_one (mk U (fun _ => ℂ)), ← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  have hl i : f.eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0 := by
    rw [hz,hw]
    exact hleft (p i) (hgrid.mono fun n hn => (hn i 0).1)
  have hr j : g.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0 := by
    rw [ha,hb]
    exact hright (r j) (hgrid.mono fun n hn => (hn 0 j).2.1)
  have hj : AlgebraicIndependent L (Sum.elim (CurveParameters G.z) G.a) := by
    simp only [hz,ha]
    exact joint_single_anchors _ _ hjoint
  have ha' : AlgebraicIndependent L G.a := hj.comp Sum.inr Sum.inr_injective
  have hb' : Function.Injective G.b := by
    rw [hb]
    apply star_anchor_injective
    rw [← ha]
    exact ha'.injective
  apply curve_curve_witness G L I hI f g hf hg hfd hgd hfs hgs hl hr hj hb' _ hunit
  rcases hsize with h | ⟨h,s,c,hs,hline⟩
  · exact Or.inl (congrArg (·+1) h)
  · exact Or.inr ⟨congrArg (·+1) h,s,c,hs,fun j => (hline _ _).mp (hr j)⟩

/-- Extract a plane-left/curve-anchor grid of the requested size. -/
theorem plane_curve_from_loci_of_grid (rows cols : ℕ) (general : GridRefinement.UniversalGridObstruction.{0} (rows+1) (cols+1))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n) (H : Hypotheses U t J P E K e ell)
    (hplane : DenseLoci.Uniform U t A id star)
    (hcurve : DenseLoci.OnCurve U B id star) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) :=
    UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨D,g,hg,hgroots⟩ := hcurve
  let gu := UltraCurve.locus U g D
  let L := CountableCoefficients.field 0 gu
  let g' : L[X][X] := CountableCoefficients.descend L gu
    (CountableCoefficients.coeff_mem_right 0 gu)
  have hgmap : BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g'=gu :=
    CountableCoefficients.descend_map L gu (CountableCoefficients.coeff_mem_right 0 gu)
  have hgI : Irreducible (BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g') := by
    rw [hgmap]
    exact UltraCurve.locus_irreducible U g D hg
  obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
    P A B E hsub hA hB he K e ell (fun _ => rfl) H
    (fun p : ℂ => ![p,star p]) (fun r : ℂ => fun _ : Fin 1 => r)
    (by intro i; fin_cases i <;> simp) (fun _ => rfl)
    (LocusBlocks.plane_uniformBlocks U t ht A id star hplane)
    (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (b : B n) => (b : ℂ))
      (fun _ => Subtype.val_injective)) rows cols L
  have hr (j) : g'.eval₂ (aeval (z U (r j))).toRingHom (w U (r j)) = 0 := by
    apply locus_root_descend U g D (fun n => (hg n).2) g' hgmap (r j)
    filter_upwards [hgrid,hgroots] with n hn hroots
    exact hroots _ (hn 0 j).2.1
  have hrG (j) : g'.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0 := by
    rw [ha,hb]
    exact hr j
  have hj0 : AlgebraicIndependent L (Sum.elim (PlaneParameters G.z G.w)
      (fun ij : Fin (cols+1) × Fin 1 => G.a ij.1)) := by
    simp only [hz,hw,ha]
    convert hjoint using 1
    funext ij
    rcases ij with ⟨i,j⟩ | ⟨i,j⟩
    · fin_cases j
      · change z U (p i) = mk U (fun _ => ℂ) (p i)
        rfl
      · change w U (p i) = mk U (fun _ => ℂ) (fun n => star (p i n))
        rfl
    · fin_cases j
      change z U (r i) = mk U (fun _ => ℂ) (r i)
      rfl
  have hj : AlgebraicIndependent L (Sum.elim (PlaneParameters G.z G.w) G.a) :=
    joint_single_anchors (PlaneParameters G.z G.w) G.a hj0
  have ha' : AlgebraicIndependent L G.a := hj.comp Sum.inr Sum.inr_injective
  have hb' : Function.Injective G.b := by
    rw [hb]
    apply star_anchor_injective
    rw [← ha]
    exact ha'.injective
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow,← map_one (mk U (fun _ => ℂ)),← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  have hg0 : g' ≠ 0 := by
    intro hzero
    apply hgI.ne_zero
    rw [hzero]
    simp
  exact G.false_of_obstruction (general _ _) L I hI (.planeCurve g' hg0 hrG hj hb')

theorem plane_curve_from_loci_8x4 (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n) (H : Hypotheses U t J P E K e ell)
    (hplane : DenseLoci.Uniform U t A id star)
    (hcurve : DenseLoci.OnCurve U B id star) : False :=
  plane_curve_from_loci_of_grid 7 3 (fun k F _ _ _ _ _ _ => grid_obstruction_eight_four (k := k) (F := F))
    U hU t J ht hJ P A B E hsub hA hB he K e ell H hplane hcurve

/-- Dispatch a plane/curve pair to 6×4 when the descended anchor locus is
an affine graph line, otherwise apply the given obstruction at its own dimensions. The line case
is detected before any generic-grid extraction, so it uses only 24 selected
edges. -/
theorem plane_curve_line_or_grid (rows cols : ℕ) (general : GridRefinement.UniversalGridObstruction.{0} (rows+1) (cols+1))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n) (H : Hypotheses U t J P E K e ell)
    (hplane : DenseLoci.Uniform U t A id star)
    (hcurve : DenseLoci.OnCurve U B id star) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) :=
    UltraHeightGrid.complexAlgebra U K hJ e
  have hcurveOriginal := hcurve
  obtain ⟨D,g,hg,hgroots⟩ := hcurve
  let gu := UltraCurve.locus U g D
  let L := CountableCoefficients.field 0 gu
  let g' : L[X][X] := CountableCoefficients.descend L gu
    (CountableCoefficients.coeff_mem_right 0 gu)
  have hgmap : BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g'=gu :=
    CountableCoefficients.descend_map L gu (CountableCoefficients.coeff_mem_right 0 gu)
  by_cases hline : ∃ s c : L, s ≠ 0 ∧ ∀ z w : UltraCurve.CU U,
      g'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c
  · obtain ⟨s,c,hs,hline⟩ := hline
    have hright : ∀ r : ℕ → ℂ, (∀ᶠ n in U, r n ∈ B n) →
        w U r=(s : UltraCurve.CU U)*z U r+c := by
      intro r hmem
      have hroot : g'.eval₂ (aeval (z U r)).toRingHom (w U r)=0 := by
        apply locus_root_descend U g D (fun n => (hg n).2) g' hgmap r
        filter_upwards [hgroots,hmem] with n hroots hmem
        exact hroots (r n) hmem
      exact (hline (z U r) (w U r)).mp hroot
    exact plane_line_six_four U hU t J ht hJ P A B E hsub hA hB he K e ell H
      L s c hs hplane hright
  · exact plane_curve_from_loci_of_grid rows cols general U hU t J ht hJ P A B E hsub hA hB he K e ell H
      hplane hcurveOriginal

/-- Actual curve-locus transfer from sequence-level `OnCurve` data. It
uses 4×3 for a shared affine graph line, 6×4 when the descended right-hand
locus is a line, and otherwise applies the given finite obstruction. The unit-circle exclusion is derived
from `Hypotheses.no_circle`, not assumed ultraproduct-level. -/
theorem curve_curve_line_or_grid (rows cols : ℕ) (general : GridRefinement.UniversalGridObstruction.{0} (rows+1) (cols+1))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (hAf : Lower (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hBf : Lower (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n) (H : Hypotheses U t J P E K e ell)
    (hcurveA : DenseLoci.OnCurve U A id star)
    (hcurveB : DenseLoci.OnCurve U B id star) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) :=
    UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨D,f,hf,hfroots⟩ := hcurveA
  obtain ⟨Dg,g,hg,hgroots⟩ := hcurveB
  let fu := UltraCurve.locus U f D
  let gu := UltraCurve.locus U g Dg
  let L := CountableCoefficients.field fu gu
  let f' : L[X][X] := CountableCoefficients.descend L fu
    (CountableCoefficients.coeff_mem_left fu gu)
  let g' : L[X][X] := CountableCoefficients.descend L gu
    (CountableCoefficients.coeff_mem_right fu gu)
  have hfmap : BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f'=fu :=
    CountableCoefficients.descend_map L fu (CountableCoefficients.coeff_mem_left fu gu)
  have hgmap : BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g'=gu :=
    CountableCoefficients.descend_map L gu (CountableCoefficients.coeff_mem_right fu gu)
  have hfI : Irreducible (BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f') := by
    rw [hfmap]; exact UltraCurve.locus_irreducible U f D hf
  have hgI : Irreducible (BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g') := by
    rw [hgmap]; exact UltraCurve.locus_irreducible U g Dg hg
  have hfdU := UltraCurve.locus_degrees U t ht A hAf f D hf hfroots
  have hgdU := UltraCurve.locus_degrees U t ht B hBf g Dg hg hgroots
  have hfd : f'.natDegree ≠ 0 ∧ (Bivariate.swap f').natDegree = f'.natDegree := by
    simpa only [← show BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f'=
      UltraCurve.locus U f D from hfmap,bimap_swap,bimap_natDegree] using hfdU
  have hgd : g'.natDegree ≠ 0 ∧ (Bivariate.swap g').natDegree = g'.natDegree := by
    simpa only [← show BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) g'=
      UltraCurve.locus U g Dg from hgmap,bimap_swap,bimap_natDegree] using hgdU
  have commonLineTransfer (s c : L) (hs : s ≠ 0)
      (hleftLine : ∀ z w : UltraCurve.CU U,
        f'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c)
      (hrightLine : ∀ z w : UltraCurve.CU U,
        g'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c) : False := by
    obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
      P A B E hsub hA hB he K e ell (fun _ => rfl) H
      (fun p : ℂ => fun _ : Fin 1 => p) (fun r : ℂ => fun _ : Fin 1 => r)
      (fun _ => rfl) (fun _ => rfl)
      (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (a : A n) => (a : ℂ))
        (fun _ => Subtype.val_injective))
      (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (b : B n) => (b : ℂ))
        (fun _ => Subtype.val_injective)) 3 2 L
    have hl (i) : f'.eval₂ (aeval (z U (p i))).toRingHom (w U (p i))=0 := by
      apply locus_root_descend U f D (fun n => (hf n).2) f' hfmap (p i)
      filter_upwards [hgrid,hfroots] with n hn hroots
      exact hroots _ (hn i 0).1
    have hlG (i) : f'.eval₂ (aeval (G.z i)).toRingHom (G.w i)=0 := by
      rw [hz,hw]
      exact hl i
    have hr (j) : g'.eval₂ (aeval (z U (r j))).toRingHom (w U (r j))=0 := by
      apply locus_root_descend U g Dg (fun n => (hg n).2) g' hgmap (r j)
      filter_upwards [hgrid,hgroots] with n hn hroots
      exact hroots _ (hn 0 j).2.1
    have hrG (j) : g'.eval₂ (aeval (G.a j)).toRingHom (G.b j)=0 := by
      rw [ha,hb]
      exact hr j
    have hj : AlgebraicIndependent L (Sum.elim (CurveParameters G.z) G.a) := by
      simp only [hz,ha]
      exact joint_single_anchors _ _ hjoint
    have hj' : AlgebraicIndependent L
        (Sum.elim (fun ij : Fin 4 × Fin 1 => G.z ij.1) G.a) := by
      simpa only [CurveParameters] using hj
    have hbline (j) : G.b j=(s : UltraCurve.CU U)*G.a j+c :=
      (hrightLine (G.a j) (G.b j)).mp (hrG j)
    have hwline (i) : G.w i=(s : UltraCurve.CU U)*G.z i+c :=
      (hleftLine (G.z i) (G.w i)).mp (hlG i)
    exact GridRefinement.four_three_common_line G L (mk U (fun _ => ℂ) (fun _ => Complex.I))
      (by rw [← map_pow,← map_one (mk U (fun _ => ℂ)),← map_neg]
          congr 1
          funext n
          exact Complex.I_sq) s c hs hbline hwline hj'
  have transfer (N j : ℕ)
      (obstruct : ∀ (G : LabelGrid (constants (K := K) hJ) (UltraCurve.CU U) (N+1) (j+1))
        (I : UltraCurve.CU U), I^2 = -1 →
        OnCurve L f' G.z G.w → OnCurve L g' G.a G.b →
        AlgebraicIndependent L (Sum.elim (CurveParameters G.z) G.a) →
        Function.Injective G.b →
        (g' ∣ f' → ∀ u v : L, ∃ z w : UltraCurve.CU U,
          f'.eval₂ (aeval z).toRingHom w = 0 ∧
          (z-(u : UltraCurve.CU U))*(w-(v : UltraCurve.CU U)) ≠ 1) → False) : False := by
    obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
      P A B E hsub hA hB he K e ell (fun _ => rfl) H
      (fun p : ℂ => fun _ : Fin 1 => p) (fun r : ℂ => fun _ : Fin 1 => r)
      (fun _ => rfl) (fun _ => rfl)
      (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (a : A n) => (a : ℂ))
        (fun _ => Subtype.val_injective))
      (LocusBlocks.curve_uniformBlocks (U : Filter ℕ) t ht (fun n (b : B n) => (b : ℂ))
        (fun _ => Subtype.val_injective)) N j L
    have hgP : ∀ᶠ n in U, ∀ i j, p i n ∈ P n ∧ r j n ∈ P n ∧ E n (p i n) (r j n) := by
      filter_upwards [hgrid] with n hn i j
      exact ⟨(hsub n).1 (hn i j).1,(hsub n).2 (hn i j).2.1,(hn i j).2.2⟩
    have hl (i) : f'.eval₂ (aeval (z U (p i))).toRingHom (w U (p i)) = 0 := by
      apply locus_root_descend U f D (fun n => (hf n).2) f' hfmap (p i)
      filter_upwards [hgrid,hfroots] with n hn hroots
      exact hroots _ (hn i 0).1
    have hlG (i) : f'.eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0 := by
      rw [hz,hw]
      exact hl i
    have hr (j) : g'.eval₂ (aeval (z U (r j))).toRingHom (w U (r j)) = 0 := by
      apply locus_root_descend U g Dg (fun n => (hg n).2) g' hgmap (r j)
      filter_upwards [hgrid,hgroots] with n hn hroots
      exact hroots _ (hn 0 j).2.1
    have hrG (j) : g'.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0 := by
      rw [ha,hb]
      exact hr j
    have hj : AlgebraicIndependent L (Sum.elim (CurveParameters G.z) G.a) := by
      simp only [hz,ha]
      exact joint_single_anchors _ _ hjoint
    have hleft : AlgebraicIndependent L G.z := by
      have hi : Function.Injective (fun i : Fin (N+1) => Sum.inl (i,0) :
          Fin (N+1) → (Fin (N+1) × Fin 1) ⊕ Fin (j+1)) := by
        intro i j h
        exact congrArg Prod.fst (Sum.inl.inj h)
      have hc := hj.comp (fun i : Fin (N+1) => Sum.inl (i,0)) hi
      change AlgebraicIndependent L (fun i : Fin (N+1) => G.z i) at hc
      exact hc
    have ha' : AlgebraicIndependent L G.a := hj.comp Sum.inr Sum.inr_injective
    have hb' : Function.Injective G.b := by
      rw [hb]
      apply star_anchor_injective
      rw [← ha]
      exact ha'.injective
    have hp : AlgebraicIndependent L (fun i : Fin (N+1) => z U (p i)) := by
      simpa only [hz] using hleft
    have hunitseq : g' ∣ f' → ∀ u v : L, ∃ i : Fin (N+1),
        (z U (p i)-algebraMap L (UltraCurve.CU U) u)*
          (w U (p i)-algebraMap L (UltraCurve.CU U) v) ≠ 1 := by
      intro hgf u v
      by_contra! hall
      obtain ⟨c,hc,heq⟩ := CirclePolynomial.eq_mul_const f'
        (irreducible_of_bimap (algebraMap L (UltraCurve.CU U)) hfI)
        hfd.1 (by rw [hfd.2]; exact hfd.1) u v (z U (p 0)) (w U (p 0))
        (hp.transcendental 0) (hl 0) (hall 0)
      have heqU : CirclePolynomial.circle (algebraMap L (UltraCurve.CU U) u)
          (algebraMap L (UltraCurve.CU U) v) = fu*C (C (algebraMap L (UltraCurve.CU U) c)) := by
        rw [← map_circle,heq,map_mul,hfmap]
        simp only [BivariateMaps.bimap,coe_mapRingHom,map_C]
      have hrf : f'.eval₂ (aeval (z U (r 0))).toRingHom (w U (r 0)) = 0 := by
        obtain ⟨q,hq⟩ := hgf
        rw [hq,eval₂_mul,hr 0,zero_mul]
      have hrc : (z U (r 0)-algebraMap L (UltraCurve.CU U) u)*
          (w U (r 0)-algebraMap L (UltraCurve.CU U) v)=1 := by
        have hh := congrArg (fun q : L[X][X] => q.eval₂
          (aeval (z U (r 0))).toRingHom (w U (r 0))) heq
        rw [CirclePolynomial.eval_circle,eval₂_mul,hrf,zero_mul] at hh
        exact sub_eq_zero.mp hh
      obtain ⟨us,hu⟩ := Ideal.Quotient.mk_surjective (algebraMap L (UltraCurve.CU U) u)
      obtain ⟨vs,hv⟩ := Ideal.Quotient.mk_surjective (algebraMap L (UltraCurve.CU U) v)
      obtain ⟨cs,hcs⟩ := Ideal.Quotient.mk_surjective (algebraMap L (UltraCurve.CU U) c)
      apply UltraCircle.forbidden U t ht A P (fun n => (hsub n).1) hAf f D
        (fun n => (hf n).2) hfroots (p 0) (r 0) us vs cs
      · simpa only [hu,hv,hcs] using heqU
      · simpa only [hu,hv] using hall 0
      · simpa only [hu,hv] using hrc
      · filter_upwards [hgP] with n hn
        exact H.no_circle n _ (hn 0 0).1 _ (hn 0 0).2.1 (hn 0 0).2.2
    have hunit : g' ∣ f' → ∀ u v : L,
        ∃ z w : UltraCurve.CU U, f'.eval₂ (aeval z).toRingHom w = 0 ∧
          (z-(u : UltraCurve.CU U))*(w-(v : UltraCurve.CU U)) ≠ 1 := by
      intro hgf u v
      obtain ⟨i,hi⟩ := hunitseq hgf u v
      refine ⟨G.z i,G.w i,hlG i,?_⟩
      rw [hz,hw]
      have hsc (q : L) : (q : UltraCurve.CU U) = algebraMap L (UltraCurve.CU U) q := rfl
      rw [hsc u,hsc v]
      exact hi
    refine obstruct G (mk U (fun _ => ℂ) (fun _ => Complex.I)) ?_ hlG hrG hj hb' hunit
    rw [← map_pow,← map_one (mk U (fun _ => ℂ)),← map_neg]
    congr 1
    funext n
    exact Complex.I_sq

  by_cases hcommon : ∃ s c : L, s ≠ 0 ∧
      (∀ z w : UltraCurve.CU U,
        f'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c) ∧
      (∀ z w : UltraCurve.CU U,
        g'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c)
  · obtain ⟨s,c,hs,hleftLine,hrightLine⟩ := hcommon
    exact commonLineTransfer s c hs hleftLine hrightLine
  · by_cases hline : ∃ s c : L, s ≠ 0 ∧ ∀ z w : UltraCurve.CU U,
        g'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c
    · obtain ⟨s,c,hs,hline⟩ := hline
      exact transfer 5 3 (fun G I hI left right joint distinct nonunit =>
        curve_curve_witness G L I hI f' g' hfI hgI hfd.1 hgd.1 hfd.2
          (by rw [hgd.2]; exact hgd.1) left right joint distinct
          (Or.inr ⟨rfl,s,c,hs,fun j => (hline _ _).mp (right j)⟩) nonunit)
    · exact transfer rows cols (fun G I hI left right joint distinct nonunit =>
        G.false_of_obstruction (general _ _) L I hI
          (.curveCurve f' g' hfI hgI hfd.1 hgd.1 hfd.2 (by rw [hgd.2]; exact hgd.1)
            left right joint distinct nonunit))

/-- The upstream dense-locus dichotomy dispatched on actual sequence-level
locus data. Plane/curve and curve/curve orientations reorient the edge data as
needed, detect affine graph-line anchor loci before extraction, and select 6×4;
remaining branches apply the given finite obstruction. -/
theorem no_rectangles_of_grid_succ (rows cols : ℕ) (general : GridRefinement.UniversalGridObstruction.{0} (rows+1) (cols+1))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (hJ : Tendsto J (U : Filter ℕ) atTop) (P : ℕ → Finset ℂ)
    (hP : Upper (U : Filter ℕ) t (fun n => (P n).card) 1)
    (E : ℕ → ℂ → ℂ → Prop)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : P n) (b : P n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    (H : Hypotheses U t J P E K e ell) : False := by
  classical
  have heP : Lower (U : Filter ℕ) t
      (fun n => mass (indicator (E n)) (P n) (P n)) 2 :=
    he.congr (Eventually.of_forall fun n => (mass_indicator (P n) (P n) (E n)).symm)
  have hn n p r : 0 ≤ indicator (E n) p r := by
    unfold indicator
    split_ifs <;> norm_num
  have hl n p r : indicator (E n) p r ≤ 1 := by
    unfold indicator
    split_ifs <;> norm_num
  obtain ⟨A,B,d,hsub,heAB,hd,hlA,hlB,hca,hcb⟩ := DenseLoci.controlled_subsets U t ht
    P P (fun n => indicator (E n)) id star id star
    (fun n p _ r _ => hn n p r) hP hP heP
  have hA := DenseLoci.upper_card_subset U t hP (fun n => (hsub n).1)
  have hB := DenseLoci.upper_card_subset U t hP (fun n => (hsub n).2)
  have hAf := DenseLoci.lower_card_of_dense U t ht A B (fun n => indicator (E n))
    (fun n p _ r _ => hl n p r) hB heAB
  have hBf := DenseLoci.lower_card_of_dense U t ht B A (fun n r p => indicator (E n) p r)
    (fun n r _ p _ => hl n p r) hA
    (heAB.congr (Eventually.of_forall fun n => by
      unfold mass
      exact Finset.sum_comm.symm))
  have heG : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2 :=
    heAB.congr (Eventually.of_forall fun n => mass_indicator (A n) (B n) (E n))
  rcases hca with hplaneA | hcurveA
  · rcases hcb with hplaneB | hcurveB
    · let L := CountableCoefficients.field (0 : (UltraCurve.CU U)[X][X]) 0
      exact plane_plane_of_grid rows cols general U hU t J ht hJ P A B E hsub hA hB heG K e ell H L
        hplaneA hplaneB
    · exact plane_curve_line_or_grid rows cols general U hU t J ht hJ P A B E hsub hA hB heG K e ell H
        hplaneA hcurveB
  · rcases hcb with hplaneB | hcurveB
    · have heGA : Lower (U : Filter ℕ) t
          (fun n => (GenericGrid.edges (fun n (b : B n) (a : A n) => E n a b) n).card) 2 :=
        heG.congr (Eventually.of_forall fun n => by
          change ((GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card : ℝ) =
            ((GenericGrid.edges (fun n (b : B n) (a : A n) => E n a b) n).card : ℝ)
          exact_mod_cast (transpose_edge_count A B E n).symm)
      exact plane_curve_line_or_grid rows cols general U hU t J ht hJ P B A
        (fun n b a => E n a b) (fun n => ⟨(hsub n).2,(hsub n).1⟩)
        hB hA heGA K e (fun n b a => ell n a b) H.transpose hplaneB hcurveA
    · have hcurveAOriginal := hcurveA
      have hcurveBOriginal := hcurveB
      let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) :=
        UltraHeightGrid.complexAlgebra U K hJ e
      obtain ⟨D,f,hf,hfroots⟩ := hcurveA
      obtain ⟨Dg,g,hg,hgroots⟩ := hcurveB
      let fu := UltraCurve.locus U f D
      let gu := UltraCurve.locus U g Dg
      let L := CountableCoefficients.field fu gu
      let f' : L[X][X] := CountableCoefficients.descend L fu
        (CountableCoefficients.coeff_mem_left fu gu)
      let g' : L[X][X] := CountableCoefficients.descend L gu
        (CountableCoefficients.coeff_mem_right fu gu)
      let hlineA : Prop := ∃ s c : L, s ≠ 0 ∧ ∀ z w : UltraCurve.CU U,
          f'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c
      let hlineB : Prop := ∃ s c : L, s ≠ 0 ∧ ∀ z w : UltraCurve.CU U,
          g'.eval₂ (aeval z).toRingHom w=0 ↔ w=(s : UltraCurve.CU U)*z+c
      by_cases hBline : hlineB
      · exact curve_curve_line_or_grid rows cols general U hU t J ht hJ P A B E hsub hA hB hAf hBf heG
          K e ell H hcurveAOriginal hcurveBOriginal
      · by_cases hAline : hlineA
        · have heGT : Lower (U : Filter ℕ) t
              (fun n => (GenericGrid.edges (fun n (b : B n) (a : A n) => E n a b) n).card) 2 :=
            heG.congr (Eventually.of_forall fun n => by
              change ((GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card : ℝ) =
                ((GenericGrid.edges (fun n (b : B n) (a : A n) => E n a b) n).card : ℝ)
              exact_mod_cast (transpose_edge_count A B E n).symm)
          exact curve_curve_line_or_grid rows cols general U hU t J ht hJ P B A
            (fun n b a => E n a b) (fun n => ⟨(hsub n).2,(hsub n).1⟩)
            hB hA hBf hAf heGT K e (fun n b a => ell n a b) H.transpose hcurveBOriginal hcurveAOriginal
        · exact curve_curve_line_or_grid rows cols general U hU t J ht hJ P A B E hsub hA hB hAf hBf heG
            K e ell H hcurveAOriginal hcurveBOriginal

/-- With the pinned upstream hypotheses, a finite obstruction of any positive
shape proves the sequence-level theorem. The line cases use their own transfers. -/
theorem no_rectangles_of_grid (rows cols : ℕ) [NeZero rows] [NeZero cols]
    (general : GridRefinement.UniversalGridObstruction.{0} rows cols) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (hJ : Tendsto J (U : Filter ℕ) atTop) (P : ℕ → Finset ℂ)
    (hP : Upper (U : Filter ℕ) t (fun n => (P n).card) 1)
    (E : ℕ → ℂ → ℂ → Prop)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : P n) (b : P n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    (H : Hypotheses U t J P E K e ell) : False := by
  cases rows with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ rows =>
    cases cols with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ cols =>
      exact no_rectangles_of_grid_succ rows cols general U hU t J ht hJ P hP E he K e ell H

theorem no_rectangles_eight_four (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (hJ : Tendsto J (U : Filter ℕ) atTop) (P : ℕ → Finset ℂ)
    (hP : Upper (U : Filter ℕ) t (fun n => (P n).card) 1)
    (E : ℕ → ℂ → ℂ → Prop)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : P n) (b : P n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    (H : Hypotheses U t J P E K e ell) : False :=
  no_rectangles_of_grid 8 4 (fun k F _ _ _ _ _ _ => grid_obstruction_eight_four (k := k) (F := F))
    U hU t J ht hJ P hP E he K e ell H

/-- Interpret a scored proof in the exact upstream sequence-level setting. -/
theorem no_rectangles_of_bound {score : ℕ} (h : Bound.{0} score) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (hJ : Tendsto J (U : Filter ℕ) atTop) (P : ℕ → Finset ℂ)
    (hP : Upper (U : Filter ℕ) t (fun n => (P n).card) 1)
    (E : ℕ → ℂ → ℂ → Prop)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : P n) (b : P n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    (H : Hypotheses U t J P E K e ell) : False := by
  obtain ⟨n,m,hn,hm,_,general⟩ := h
  exact no_rectangles_of_grid n m general U hU t J ht hJ P hP E he K e ell H

/-- The actual-input 8×4 final-step result. It retains the upstream source
hypotheses and records the selected-edge count explicitly; the line branches
are dispatched earlier at 24 and 12 edges. -/
theorem unit_distance_8x4_final_step (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop)
    (hJ : Tendsto J (U : Filter ℕ) atTop) (P : ℕ → Finset ℂ)
    (hP : Upper (U : Filter ℕ) t (fun n => (P n).card) 1)
    (E : ℕ → ℂ → ℂ → Prop)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : P n) (b : P n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    (H : Hypotheses U t J P E K e ell) :
    False ∧ Fintype.card (Fin 8 × Fin 4) = 32 := by
  exact ⟨no_rectangles_eight_four U hU t J ht hJ P hP E he K e ell H, by decide⟩

end OAI.PlanarUnitDistances.AlgebraicObstruction
