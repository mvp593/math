import Submission.PlaneWitness
import Submission.CommonLineWitness

namespace GridRefinement
open UnitDistanceGrid Polynomial
open OAI.PlanarUnitDistances OAI.PlanarUnitDistances.BivariateMaps
open OAI.PlanarUnitDistances.Radicals

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

/-- Four plane anchors have both coordinates in the independent anchor
parameter family. Adjoining them does not cost any of the seven generators. -/
theorem eight_four_curve_plane (G : LabelGrid k F 8 4) (B : Subfield F)
    (I : F) (hI : I^2 = -1) (f : B[X][X])
    (hf : Irreducible (bimap (algebraMap B F) f)) (hd : f.natDegree ≠ 0)
    (hroot : ∀ i, f.eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0)
    (hjoint : AlgebraicIndependent B (Sum.elim
      (fun ij : Fin 8 × Fin 1 => G.z ij.1) (fun ij : Fin 4 × Fin 2 => ![G.a ij.1, G.b ij.1] ij.2))) : False := by
  let x : Fin 4 × Fin 2 → F := fun ij => ![G.a ij.1, G.b ij.1] ij.2
  let C := (PositionField B x).toSubfield
  have hx : AlgebraicIndependent B x := hjoint.comp Sum.inr Sum.inr_injective
  have hC : B ≤ C := fun _ hx => position_base_mem x hx
  have hIC : I ∈ C := position_imaginary_mem x I hI
  have hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C := fun j =>
    ⟨position_parameter_mem x (j,0),position_parameter_mem x (j,1)⟩
  have hneq (s : Fin 2) : x (1,s) ≠ x (0,s) := hx.injective.ne (by simp)
  have hv : dot (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0))
      (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0)) ≠ 0 := by
    rw [euclidean_sep_norm I hI]
    exact mul_ne_zero (sub_ne_zero.mpr (hneq 0)) (sub_ne_zero.mpr (hneq 1))
  obtain ⟨V,g,i,hp,hr',hR,hg,hi⟩ := prepare_eight_four G C I hI hr hIC hv _
    (independent_over_positions _ _ hjoint)
  let K := Coeff C g
  have hCK : C ≤ K.toSubfield := fun _ hx => generator_field_le C g (base_mem g hx)
  let : Algebra B K := (Subfield.inclusion (hC.trans hCK)).toAlgebra
  let : IsScalarTower B K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed (Generated C g)
  obtain ⟨r⟩ := exists_row_anchors G V i K.toSubfield I hI (hCK hIC)
    (fun j => ⟨hCK (hr j).1,hCK (hr j).2⟩) hp hr' hR hg
  let x' : Fin 4 × Fin 2 → K := fun ij => ![r.a ij.1,r.b ij.1] ij.2
  have hx'eq (ij) : (x' ij : F) = x ij := by
    rcases ij with ⟨j,q⟩
    fin_cases q
    · exact r.ha j
    · exact r.hb j
  have hx' : AlgebraicIndependent B x' :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B K F) (by
      change AlgebraicIndependent B (fun j => (x' j : F))
      simpa only [hx'eq] using hx)
  have hfK : Irreducible (bimap (algebraMap B K) f) := by
    apply irreducible_of_bimap (algebraMap K F)
    rw [bimap_comp, ← IsScalarTower.algebraMap_eq B K F]
    exact hf
  have hroot' : (bimap (algebraMap B K) f).eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0 := by
    rw [eval_bimap]
    exact hroot i
  apply curve_plane_normalized_obstruction I hI f hfK hd (G.z i) (G.w i) (hi.transcendental 0)
    hroot' x' hx' r.da r.db r.t (G.l i) r.H r.A (G.label_ne_zero i) ?_ r.eqn r.nz
  intro j
  change (G.z i - (x' (j,0) : F)) * (G.w i - (x' (j,1) : F)) =
    2 - G.l i j - (G.l i j)⁻¹
  simpa [hx'eq, x, Matrix.cons_val_zero, Matrix.cons_val_one] using G.dist i j

/-- Transfer any normalized curve-row contradiction through the two different
budgets. The affine-anchor hypothesis is only needed for the five-scalar
normalization. The row conclusion can be the private-sheet contradiction on
another curve, or the circle specialization. -/
theorem curve_anchor_witness {n : ℕ} [NeZero n] {δ : Type*} [Fintype δ]
    (G : LabelGrid k F n 4) (x : Fin n × δ → F)
    (B : Subfield F) (I : F) (hI : I^2 = -1)
    (f : B[X][X]) (hf : f ≠ 0)
    (hroot : ∀ j, f.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0)
    (hjoint : AlgebraicIndependent B (Sum.elim x G.a))
    (hb_inj : Function.Injective G.b)
    (hsize : n = 8 ∨ n = 6 ∧ ∃ e c : B, e ≠ 0 ∧ ∀ j, G.b j = (e : F)*G.a j+c)
    (contradiction : ∀ (K : Subfield F) (_hBK : B ≤ K) [IsAlgClosed K] (i : Fin n),
      AlgebraicIndependent K (fun j => x (i,j)) → RowAnchors G i K I → False) : False := by
  let C := (PositionField B G.a).toSubfield
  have hC : B ≤ C := fun _ hx => position_base_mem G.a hx
  have ha : AlgebraicIndependent B G.a := hjoint.comp Sum.inr Sum.inr_injective
  have hx := independent_over_positions _ _ hjoint
  have hIC : I ∈ C := position_imaginary_mem G.a I hI
  have hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C := fun j =>
    ⟨position_parameter_mem G.a j,position_second_mem G.a G.b f hf ha hroot j⟩
  have hsep : G.a 1 ≠ G.a 0 := ha.injective.ne (by decide)
  suffices ∃ q : ℕ, ∃ V : VelocityGrid F n 4, ∃ g : Fin q → F, ∃ i : Fin n,
      V.p = (fun i => euclidean I (G.z i) (G.w i)) ∧
      V.r = (fun j => euclidean I (G.a j) (G.b j)) ∧
      V.R = (fun i j => (G.l i j)⁻¹-G.l i j) ∧
      HoldsAnchorData V (Coeff C g).toSubfield ∧
      AlgebraicIndependent (Coeff C g) (fun j => x (i,j)) by
    obtain ⟨q,V,g,i,hp,hr',hR,hg,hi⟩ := this
    let K := Coeff C g
    have hCK : C ≤ K.toSubfield := fun _ hx => generator_field_le C g (base_mem g hx)
    let : IsAlgClosed K := IsAlgClosure.isAlgClosed (Generated C g)
    obtain ⟨r⟩ := exists_row_anchors G V i K.toSubfield I hI (hCK hIC)
      (fun j => ⟨hCK (hr j).1,hCK (hr j).2⟩) hp hr' hR hg
    exact contradiction K.toSubfield (hC.trans hCK) i hi r
  rcases hsize with h | ⟨h,e,c,he,hb⟩
  · subst n
    have hv : dot (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0))
        (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0)) ≠ 0 := by
      rw [euclidean_sep_norm I hI]
      exact mul_ne_zero (sub_ne_zero.mpr hsep) (sub_ne_zero.mpr (hb_inj.ne (by decide)))
    obtain ⟨V,g,i,hp,hr',hR,hg,hi⟩ := prepare_eight_four G C I hI hr hIC hv _ hx
    exact ⟨7,V,g,i,hp,hr',hR,hg,hi⟩
  · subst n
    have heF : (e : F) ≠ 0 := fun h => he (Subtype.ext h)
    obtain ⟨V,g,i,hp,hr',hR,hg,hi⟩ := prepare_line G C I hI hr hIC (e : F) (c : F)
      heF hb 0 1 hsep _ hx (show 5 < 6 by decide)
      (fun V v hv s hs hT h0 h1 => line_anchor_generators_four V v hv s hs hT h0 h1)
    exact ⟨5,V,g,i,hp,hr',hR,hg,hi⟩

/-- Core curve transfer when the common-line alternative has been excluded.
The six-row case has line anchors. -/
theorem curve_curve_witness_of_not_line {n : ℕ} [NeZero n] (G : LabelGrid k F n 4)
    (B : Subfield F) (I : F) (hI : I^2 = -1)
    (f g : B[X][X]) (hf : Irreducible (bimap (algebraMap B F) f))
    (hg : Irreducible (bimap (algebraMap B F) g))
    (hfd : f.natDegree ≠ 0) (hgd : g.natDegree ≠ 0)
    (hfs : (Bivariate.swap f).natDegree = f.natDegree)
    (hgs : (Bivariate.swap g).natDegree ≠ 0)
    (hleft : ∀ i, f.eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0)
    (hright : ∀ j, g.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0)
    (hjoint : AlgebraicIndependent B (Sum.elim (fun ij : Fin n × Fin 1 => G.z ij.1) G.a))
    (hb_inj : Function.Injective G.b)
    (hsize : n = 8 ∨ n = 6 ∧ ∃ e c : B, e ≠ 0 ∧ ∀ j, G.b j = (e : F)*G.a j+c)
    (hnotline : g ∣ f → ¬ ∃ e c : B, e ≠ 0 ∧
      ∀ z w : F, f.eval₂ (aeval z).toRingHom w = 0 ↔ w=(e : F)*z+c)
    (hunit : g ∣ f → ∀ u v : B, ∃ z w : F, f.eval₂ (aeval z).toRingHom w=0 ∧
      (z-(u : F))*(w-(v : F))≠1) : False := by
  apply curve_anchor_witness G (fun ij : Fin n × Fin 1 => G.z ij.1) B I hI g
    (irreducible_of_bimap _ hg).ne_zero hright hjoint hb_inj hsize
  intro K hBK hclosed i hi r
  let : Algebra B K := (Subfield.inclusion hBK).toAlgebra
  let : IsScalarTower B K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfK : Irreducible (bimap (algebraMap B K) f) := by
    apply irreducible_of_bimap (algebraMap K F)
    rw [bimap_comp, ← IsScalarTower.algebraMap_eq B K F]
    exact hf
  have hgK : Irreducible (bimap (algebraMap B K) g) := by
    apply irreducible_of_bimap (algebraMap K F)
    rw [bimap_comp, ← IsScalarTower.algebraMap_eq B K F]
    exact hg
  have ha : AlgebraicIndependent B G.a := hjoint.comp Sum.inr Sum.inr_injective
  have ha' : AlgebraicIndependent B r.a :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B K F) (by
      change AlgebraicIndependent B (fun j => (r.a j : F))
      simpa only [r.ha] using ha)
  have hb' (j) : g.eval₂ (aeval (r.a j)).toRingHom (r.b j) = 0 := by
    apply (algebraMap K F).injective
    rw [eval_transport, map_zero]
    have hco (q : K) : (algebraMap K F) q = (q : F) := rfl
    simpa only [hco, ← r.ha, ← r.hb] using hright j
  apply curve_locus_normalized_obstruction I hI f g hfK hfd hfs hgK hgd hgs hnotline hunit
    (G.z i) (G.w i) (hi.transcendental 0) (hleft i) r.a r.b r.da r.db r.t ha' hb' (G.l i) r.H r.A
    (G.label_ne_zero i) ?_ r.eqn r.nz
  intro j
  change (G.z i - (r.a j : F)) * (G.w i - (r.b j : F)) =
    2 - G.l i j - (G.l i j)⁻¹
  simpa only [← r.ha, ← r.hb] using G.dist i j

/-- If the two irreducible curves coincide, their common locus can itself be
an affine line. Restricting the selected grid to four rows and three anchors
then invokes the common-line argument; otherwise the non-line hypothesis is
constructed internally. -/
theorem curve_curve_witness {n : ℕ} [NeZero n] (G : LabelGrid k F n 4)
    (B : Subfield F) (I : F) (hI : I^2 = -1)
    (f g : B[X][X]) (hf : Irreducible (bimap (algebraMap B F) f))
    (hg : Irreducible (bimap (algebraMap B F) g))
    (hfd : f.natDegree ≠ 0) (hgd : g.natDegree ≠ 0)
    (hfs : (Bivariate.swap f).natDegree = f.natDegree)
    (hgs : (Bivariate.swap g).natDegree ≠ 0)
    (hleft : ∀ i, f.eval₂ (aeval (G.z i)).toRingHom (G.w i) = 0)
    (hright : ∀ j, g.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0)
    (hjoint : AlgebraicIndependent B (Sum.elim (fun ij : Fin n × Fin 1 => G.z ij.1) G.a))
    (hb_inj : Function.Injective G.b)
    (hsize : n = 8 ∨ n = 6 ∧ ∃ e c : B, e ≠ 0 ∧ ∀ j, G.b j = (e : F)*G.a j+c)
    (hunit : g ∣ f → ∀ u v : B, ∃ z w : F, f.eval₂ (aeval z).toRingHom w=0 ∧
      (z-(u : F))*(w-(v : F))≠1) : False := by
  by_cases hgf : g ∣ f
  · by_cases hline : ∃ e c : B, e ≠ 0 ∧
      ∀ z w : F, f.eval₂ (aeval z).toRingHom w=0 ↔ w=(e : F)*z+c
    · obtain ⟨e,c,he,hline⟩ := hline
      have hl (i : Fin n) : G.w i=(e : F)*G.z i+c :=
        (hline (G.z i) (G.w i)).mp (hleft i)
      have hr (j : Fin 4) : G.b j=(e : F)*G.a j+c := by
        apply (hline (G.a j) (G.b j)).mp
        obtain ⟨q,hq⟩ := hgf
        rw [hq,eval₂_mul,hright j,zero_mul]
      have hn : 4 ≤ n := by
        rcases hsize with h | ⟨h, _, _, _, _⟩
        · rw [h]; decide
        · rw [h]; decide
      let ri : Fin 4 → Fin n := Fin.castLE hn
      let sj : Fin 3 → Fin 4 := Fin.castLE (by decide)
      let H : LabelGrid k F 4 3 := {
        z := fun i => G.z (ri i)
        w := fun i => G.w (ri i)
        a := fun j => G.a (sj j)
        b := fun j => G.b (sj j)
        l := fun i j => G.l (ri i) (sj j)
        trans := fun i j => G.trans (ri i) (sj j)
        rect := fun i j => G.rect (ri i) (sj j)
        dist := fun i j => G.dist (ri i) (sj j) }
      let ι : (Fin 4 × Fin 1) ⊕ Fin 3 → (Fin n × Fin 1) ⊕ Fin 4 :=
        Sum.map (fun ij => (ri ij.1,ij.2)) sj
      have hlefti : Function.Injective (fun ij : Fin 4 × Fin 1 => (ri ij.1,ij.2)) := by
        intro x y h
        rcases x with ⟨x₁,x₂⟩
        rcases y with ⟨y₁,y₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castLE_injective hn h.1) h.2
      have hi : Function.Injective ι := hlefti.sumMap (Fin.castLE_injective (by decide))
      have hj : AlgebraicIndependent B
          (Sum.elim (fun ij : Fin 4 × Fin 1 => H.z ij.1) H.a) := by
        have hc := hjoint.comp ι hi
        convert hc using 1
        funext x
        cases x <;> rfl
      have hla (i : Fin 4) : H.w i=(e : F)*H.z i+c := hl (ri i)
      have hra (j : Fin 3) : H.b j=(e : F)*H.a j+c := hr (sj j)
      exact four_three_common_line H B I hI e c he hra hla hj
    · have hnl : g ∣ f → ¬ ∃ e c : B, e ≠ 0 ∧
          ∀ z w : F, f.eval₂ (aeval z).toRingHom w=0 ↔ w=(e : F)*z+c := by
        intro _ h; exact hline h
      exact curve_curve_witness_of_not_line G B I hI f g hf hg hfd hgd hfs hgs
        hleft hright hjoint hb_inj hsize hnl hunit
  · have hnl : g ∣ f → ¬ ∃ e c : B, e ≠ 0 ∧
        ∀ z w : F, f.eval₂ (aeval z).toRingHom w=0 ↔ w=(e : F)*z+c := by
      intro hdiv; exact False.elim (hgf hdiv)
    exact curve_curve_witness_of_not_line G B I hI f g hf hg hfd hgd hfs hgs
      hleft hright hjoint hb_inj hsize hnl hunit

/-- Plane left locus and a curve or line of anchors. Both coordinates of the
left point survive, so the plane private valuations apply. -/
theorem plane_curve_witness {n : ℕ} [NeZero n] (G : LabelGrid k F n 4)
    (B : Subfield F) (I : F) (hI : I^2 = -1)
    (g : B[X][X]) (hg : g ≠ 0)
    (hright : ∀ j, g.eval₂ (aeval (G.a j)).toRingHom (G.b j) = 0)
    (hjoint : AlgebraicIndependent B (Sum.elim
      (fun ij : Fin n × Fin 2 => ![G.z ij.1, G.w ij.1] ij.2) G.a))
    (hb_inj : Function.Injective G.b)
    (hsize : n = 8 ∨ n = 6 ∧ ∃ e c : B, e ≠ 0 ∧ ∀ j, G.b j = (e : F)*G.a j+c) : False := by
  apply curve_anchor_witness G _ B I hI g hg hright hjoint hb_inj hsize
  intro K hBK hclosed i hi r
  have ha : AlgebraicIndependent B G.a := hjoint.comp Sum.inr Sum.inr_injective
  have hab : Function.Injective (fun j => (r.a j, r.b j)) := by
    intro j j' h
    apply ha.injective
    simpa only [r.ha] using congrArg (fun p : K × K => (p.1 : F)) h
  apply plane_normalized_obstruction I hI ![G.z i,G.w i] hi r.a r.b r.da r.db r.t hab
    (G.l i) r.H r.A (G.label_ne_zero i) ?_ r.eqn r.nz
  intro j
  change (![G.z i,G.w i] 0 - (r.a j : F)) * (![G.z i,G.w i] 1 - (r.b j : F)) =
    2 - G.l i j - (G.l i j)⁻¹
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, ← r.ha, ← r.hb] using G.dist i j

end GridRefinement
