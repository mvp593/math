import Submission.HeightLabels
import Submission.JointExtraction
import Submission.GridObstruction

namespace OAI.PlanarUnitDistances.AlgebraicObstruction
open Filter Polynomial UnitDistances.UltraField
open UnitDistances.ExactSmallHeightField UnitDistances.ExactHeightObstruction
open PowerGrowth BivariateMaps
/-- The generic-grid and height-transfer interfaces compose for all three
sizes. In particular the left and anchor parameters come from the same
selected grid and remain jointly independent. -/
theorem exists_labeled_joint_grid (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (t J : ℕ → ℝ) (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
    (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
    (hsub : ∀ n, A n ⊆ P n ∧ B n ⊆ P n)
    (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
    (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
    (he : Lower (U : Filter ℕ) t
      (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
    (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
    [Algebra (constants (K := K) hJ) (UltraCurve.CU U)]
    (hcomm : ∀ r : constants (K := K) hJ,
      UltraHeightGrid.complexMap U K e r = algebraMap (constants (K := K) hJ) (UltraCurve.CU U) r)
    (H : Hypotheses U t J P E K e ell)
    {σ τ : Type} [Countable σ] [Countable τ]
    (x : ℂ → σ → ℂ) (y : ℂ → τ → ℂ) (hx0 : ∀ s, x 0 s = 0) (hy0 : ∀ s, y 0 s = 0)
    (hx : OAI.PlanarUnitDistances.GenericGrid.UniformBlocks (U : Filter ℕ) t (fun n (a : A n) => x a))
    (hy : OAI.PlanarUnitDistances.GenericGrid.UniformBlocks (U : Filter ℕ) t (fun n (b : B n) => y b))
    (N j : ℕ) (L : Subfield (UltraCurve.CU U)) [Countable L] :
    ∃ p : Fin (N+1) → ℕ → ℂ, ∃ r : Fin (j+1) → ℕ → ℂ,
      ∃ G : GridRefinement.LabelGrid (constants (K := K) hJ) (UltraCurve.CU U) (N+1) (j+1),
      (∀ᶠ n in U, ∀ i j, p i n ∈ A n ∧ r j n ∈ B n ∧ E n (p i n) (r j n)) ∧
      G.z = (fun i => z U (p i)) ∧ G.w = (fun i => w U (p i)) ∧
      G.a = (fun j => z U (r j)) ∧ G.b = (fun j => w U (r j)) ∧
      AlgebraicIndependent L (Sum.elim
        (fun iq : Fin (N+1) × σ => mk U (fun _ => ℂ) (fun n => x (p iq.1 n) iq.2))
        (fun iq : Fin (j+1) × τ => mk U (fun _ => ℂ) (fun n => y (r iq.1 n) iq.2))) := by
  obtain ⟨p,r,hgrid,hi⟩ := GenericGrid.exists_joint_real_grid U hU t ht A B E hA hB he
    x y hx0 hy0 hx hy N j L
  have hg : ∀ᶠ n in U,∀ i j,p i n∈P n ∧ r j n∈P n ∧ E n (p i n) (r j n) := by
    filter_upwards [hgrid] with n hn i j
    exact ⟨(hsub n).1 (hn i j).1,(hsub n).2 (hn i j).2.1,(hn i j).2.2⟩
  exact ⟨p,r,labelGridFin hJ hcomm H p r hg,hgrid,rfl,rfl,rfl,rfl,hi⟩

section CurvePlane
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ)≤atTop) (t J : ℕ → ℝ)
  (ht : Tendsto t (U : Filter ℕ) atTop) (hJ : Tendsto J (U : Filter ℕ) atTop)
  (P A B : ℕ → Finset ℂ) (E : ℕ → ℂ → ℂ → Prop)
  (hsub : ∀ n,A n⊆P n ∧ B n⊆P n)
  (hA : Upper (U : Filter ℕ) t (fun n => (A n).card) 1)
  (hB : Upper (U : Filter ℕ) t (fun n => (B n).card) 1)
  (hAf : Lower (U : Filter ℕ) t (fun n => (A n).card) 1)
  (he : Lower (U : Filter ℕ) t
    (fun n => (GenericGrid.edges (fun n (a : A n) (b : B n) => E n a b) n).card) 2)
  (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,NumberField (K n)] [∀ n,IsGalois ℚ (K n)]
  (e : ∀ n,K n →+* ℂ) (ell : ∀ n,ℂ → ℂ → K n)
  (H : Hypotheses U t J P E K e ell)

include hU ht hJ hsub hA hB hAf he H
lemma curve_plane_eight_four (hcurve : DenseLoci.OnCurve U A id star)
    (hplane : DenseLoci.Uniform U t B id star) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) :=
    UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨D,f,hf,hroots⟩ := hcurve
  let fu := UltraCurve.locus U f D
  let L := CountableCoefficients.field fu 0
  let f' : L[X][X] := CountableCoefficients.descend L fu
    (CountableCoefficients.coeff_mem_left fu 0)
  have hfmap : BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f'=fu :=
    CountableCoefficients.descend_map L fu (CountableCoefficients.coeff_mem_left fu 0)
  have hirr : Irreducible (BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f') :=
    by rw [hfmap]; exact UltraCurve.locus_irreducible U f D hf
  have hdU := UltraCurve.locus_degrees U t ht A hAf f D hf hroots
  have hd : f'.natDegree≠0 := by
    simpa only [← show BivariateMaps.bimap (algebraMap L (UltraCurve.CU U)) f'=
      UltraCurve.locus U f D from hfmap,bimap_natDegree] using hdU.1
  obtain ⟨p,r,hgrid,hjoint⟩ := GenericGrid.exists_joint_real_grid U hU t ht A B E hA hB he
    (fun p : ℂ => fun _ : Fin 1 => p) (fun p : ℂ => ![p,star p])
    (by intro s; rfl) (by intro s; fin_cases s <;> simp)
    (LocusBlocks.curve_uniformBlocks (σ := Fin 1) (U : Filter ℕ) t ht (fun n (a : A n) => (a:ℂ))
      (fun _ => Subtype.val_injective))
    (LocusBlocks.plane_uniformBlocks U t ht B id star hplane) 7 3 L
  have hg : ∀ᶠ n in U,∀ i j,p i n∈P n ∧ r j n∈P n ∧ E n (p i n) (r j n) := by
    filter_upwards [hgrid] with n hn i j
    exact ⟨(hsub n).1 (hn i j).1,(hsub n).2 (hn i j).2.1,(hn i j).2.2⟩
  have hp0 (i) : f'.eval₂ (aeval (z U (p i))).toRingHom (w U (p i))=0 := by
    apply locus_root_descend U f D (fun n => (hf n).2) f' hfmap (p i)
    filter_upwards [hgrid,hroots] with n hn hrn
    exact hrn _ (hn i 0).1
  let G := labelGridFin hJ (fun _ => rfl) H p r hg
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow, ← map_one (mk U (fun _ => ℂ)), ← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  apply GridRefinement.eight_four_curve_plane G L I hI f' hirr hd hp0
  convert hjoint using 1
  funext ij
  rcases ij with ij | ⟨i,j⟩
  · rfl
  · fin_cases j <;> rfl

end CurvePlane

section Line
open GridRefinement
variable {U : Ultrafilter ℕ} {L : Subfield (UltraCurve.CU U)}

/-- Remove the trivial coordinate from the anchor parameter index without
losing joint independence. -/
lemma joint_single_anchors {n m : ℕ} {σ : Type*} (x : Fin n × σ → UltraCurve.CU U)
    (a : Fin m → UltraCurve.CU U)
    (h : AlgebraicIndependent L (Sum.elim x (fun ij : Fin m × Fin 1 => a ij.1))) :
    AlgebraicIndependent L (Sum.elim x a) := by
  let ι : (Fin n × σ) ⊕ Fin m → (Fin n × σ) ⊕ (Fin m × Fin 1) :=
    Sum.map id (fun j => (j, 0))
  have hi : Function.Injective ι := Function.injective_id.sumMap (fun _ _ h => congrArg Prod.fst h)
  convert h.comp ι hi using 1
  funext j
  cases j <;> rfl

/-- Common-line transfer: eight-row extraction is never invoked here.
The line equations are the locus hypotheses for the two controlled subsets. -/
theorem common_line_four_three (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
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
    (hleft : ∀ p : ℕ → ℂ, (∀ᶠ n in U, p n ∈ A n) → w U p = (s : UltraCurve.CU U)*z U p+c)
    (hright : ∀ r : ℕ → ℂ, (∀ᶠ n in U, r n ∈ B n) → w U r = (s : UltraCurve.CU U)*z U r+c) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) := UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
    P A B E hsub hA hB he K e ell (fun _ => rfl) H
    (fun p : ℂ => fun _ : Fin 1 => p) (fun r : ℂ => fun _ : Fin 1 => r) (fun _ => rfl) (fun _ => rfl)
    (LocusBlocks.curve_uniformBlocks (σ := Fin 1) (U : Filter ℕ) t ht (fun n (a : A n) => (a:ℂ))
      (fun _ => Subtype.val_injective))
    (LocusBlocks.curve_uniformBlocks (σ := Fin 1) (U : Filter ℕ) t ht (fun n (b : B n) => (b:ℂ))
      (fun _ => Subtype.val_injective)) 3 2 L
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow, ← map_one (mk U (fun _ => ℂ)), ← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  apply four_three_common_line G L I hI s c hs
  · intro j
    rw [ha,hb]
    apply hright
    filter_upwards [hgrid] with n hn
    exact (hn 0 j).2.1
  · intro i
    rw [hz,hw]
    apply hleft
    filter_upwards [hgrid] with n hn
    exact (hn i 0).1
  · simp only [hz,ha]
    exact joint_single_anchors _ _ hjoint

end Line


open GridRefinement

theorem plane_plane_of_grid (rows cols : ℕ) (general : GridRefinement.UniversalGridObstruction.{0} (rows+1) (cols+1))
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
    (L : Subfield (UltraCurve.CU U)) [Countable L]
    (hpA : DenseLoci.Uniform U t A id star) (hpB : DenseLoci.Uniform U t B id star) : False := by
  let : Algebra (constants (K := K) hJ) (UltraCurve.CU U) := UltraHeightGrid.complexAlgebra U K hJ e
  obtain ⟨p,r,G,hgrid,hz,hw,ha,hb,hjoint⟩ := exists_labeled_joint_grid U hU t J ht hJ
    P A B E hsub hA hB he K e ell (fun _ => rfl) H
    (fun p : ℂ => ![p,star p]) (fun r : ℂ => ![r,star r])
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (LocusBlocks.plane_uniformBlocks U t ht A id star hpA)
    (LocusBlocks.plane_uniformBlocks U t ht B id star hpB) rows cols L
  obtain ⟨I,hI⟩ : ∃ I : UltraCurve.CU U, I^2 = -1 := by
    refine ⟨mk U (fun _ => ℂ) (fun _ => Complex.I), ?_⟩
    rw [← map_pow, ← map_one (mk U (fun _ => ℂ)), ← map_neg]
    congr 1
    funext n
    exact Complex.I_sq
  let x := PlaneParameters G.z G.w
  let y := PlaneParameters G.a G.b
  have hj : AlgebraicIndependent L (Sum.elim x y) := by
    simp only [x,y,hz,hw,ha,hb]
    convert hjoint using 1
    funext ij
    rcases ij with ⟨i,j⟩ | ⟨i,j⟩ <;> fin_cases j <;> rfl
  exact G.false_of_obstruction (general _ _) L I hI (.planePlane hj)

theorem plane_plane_eight_four (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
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
    (hpA : DenseLoci.Uniform U t A id star) (hpB : DenseLoci.Uniform U t B id star) : False :=
  plane_plane_of_grid 7 3 (fun k F _ _ _ _ _ _ => grid_obstruction_eight_four (k := k) (F := F))
    U hU t J ht hJ P A B E hsub hA hB he K e ell H L hpA hpB

end OAI.PlanarUnitDistances.AlgebraicObstruction
