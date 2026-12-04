import ArtinPrimitiveRoots.Theta.CoverTopology

set_option autoImplicit false

open NumberField IsDedekindDomain
open Filter Topology
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

theorem adelicCoverAux_muThree_cover_one (D : FieldData F) : muThree D (1 : rootsOfUnity 6 F) = 1 := by
  apply rootsOfUnity.coe_injective
  simp [muThree]

theorem adelicCoverAux_muThree_cover_mul (D : FieldData F) (ζ ξ : rootsOfUnity 6 F) :
    muThree D (ζ * ξ) = muThree D ζ * muThree D ξ := by
  apply rootsOfUnity.coe_injective
  simp [muThree, map_mul, mul_pow]

variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F} {A : AddCharData F}

/-- The effective exterior coefficient agrees with the actual local torus product. -/
theorem adelicCoverAux_cover_local_effectiveLaw (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (L : FinLocalCover D H v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (x y : (v.adicCompletion F)ˣ) :
    ∃ ζ : rootsOfUnity 3 ℂ, ((ζ : ℂˣ) : ℂ) = extCocycle D v x y ∧
      L.a x * L.a y = L.z ζ * L.a (x * y) := by
  exact ⟨muThree D (H.hilb v x y),
    ArtinPrimitiveRoots.Proofs.th_cover_sol.muThree_hilb_eq_extCocycle D H v hv x y,
    L.a_mul x y⟩

/-- Local factors chosen before constructing their adelic quotient. -/
structure adelicCoverAux_CoverLocalFamily (D : FieldData F) (S : SData F CE condη)
    (H : HilbertData F) where
  loc : ∀ v : FinPlace F, FinLocalCover D H v
  tame : ∀ v : FinPlace F, v ∉ S.Sf → TameSplitting (loc v)

def adelicCoverAux_coverFamilyReference (C : adelicCoverAux_CoverLocalFamily D S H) (v : FinPlace F) :
    Subgroup (C.loc v).L :=
  if hv : v ∉ S.Sf then (C.tame v hv).Kmax else ⊤

theorem adelicCoverAux_coverFamilyReference_open (C : adelicCoverAux_CoverLocalFamily D S H) (v : FinPlace F) :
    IsOpen (adelicCoverAux_coverFamilyReference C v : Set (C.loc v).L) := by
  by_cases hv : v ∉ S.Sf
  · simpa [adelicCoverAux_coverFamilyReference, hv] using (C.tame v hv).open_
  · simp [adelicCoverAux_coverFamilyReference, hv]

/-- The canonical tuple and quotient foundation for the global producer. -/
structure adelicCoverAux_CoverQuotientBase (D : FieldData F) (S : SData F CE condη)
    (H : HilbertData F) where
  family : adelicCoverAux_CoverLocalFamily D S H
  quotient : ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.CentralQuotient
    (H := fun _ : InfinitePlace F => PGL2 ℂ) (adelicCoverAux_coverFamilyReference family)
    (fun v => (family.loc v).z)

theorem adelicCoverAux_exists_coverQuotientBase (D : FieldData F) (S : SData F CE condη)
    (H : HilbertData F) (hSt : ∀ v, SteinbergAt H v) :
    Nonempty (adelicCoverAux_CoverQuotientBase D S H) := by
  classical
  choose loc hloc using fun v => exists_finLocalCover D H v (hSt v)
  let C : adelicCoverAux_CoverLocalFamily D S H := {
    loc := loc
    tame := fun v hv => Classical.choice (hloc v (fun h => hv (S.over6 v h)))
  }
  obtain ⟨Q⟩ :=
    ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.exists_centralQuotient
      (H := fun _ : InfinitePlace F => PGL2 ℂ)
      (adelicCoverAux_coverFamilyReference C) (adelicCoverAux_coverFamilyReference_open C)
      (fun v => (C.loc v).z) (fun v => (C.loc v).z_inj)
      (fun v => (C.loc v).z_central)
  exact ⟨{ family := C, quotient := Q }⟩

/-- Global reciprocity removes the central discrepancy of rational section tuples. -/
theorem adelicCoverAux_global_kpCocycle_product (D : FieldData F) (H : HilbertData F)
    (g h : GL (Fin 2) F) :
    (Function.mulSupport fun v : FinPlace F => kpCocycle D H v
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h)).Finite ∧
    (∏ᶠ v : FinPlace F, kpCocycle D H v
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h)) = 1 := by
  classical
  let X := ArtinPrimitiveRoots.Proofs.th_cover_sol.secondRowUnit (K := F)
  have hx (v : FinPlace F) (k : GL (Fin 2) F) :
      xU v (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) k) =
        toLoc v (X k) := by
    change ArtinPrimitiveRoots.Proofs.th_cover_sol.secondRowUnit
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) k) =
        Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom (X k)
    exact (ArtinPrimitiveRoots.Proofs.th_cover_sol.map_secondRowUnit _ k).symm
  have hd (v : FinPlace F) (k : GL (Fin 2) F) :
      detU v (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) k) =
        toLoc v (Matrix.GeneralLinearGroup.det k) := by
    exact Matrix.GeneralLinearGroup.map_det _ k
  let p : rootsOfUnity 6 F →* rootsOfUnity 3 ℂ := {
    toFun := muThree D
    map_one' := adelicCoverAux_muThree_cover_one D
    map_mul' := adelicCoverAux_muThree_cover_mul D
  }
  let a : Fˣ := X (g * h) / (X h * Matrix.GeneralLinearGroup.det g)
  let b : Fˣ := X (g * h) / X g
  let r : FinPlace F → rootsOfUnity 6 F := fun v => H.hilb v (toLoc v a) (toLoc v b)
  let s : FinPlace F → rootsOfUnity 6 F := fun v =>
    H.hilb v (toLoc v (Matrix.GeneralLinearGroup.det g))
      (toLoc v (Matrix.GeneralLinearGroup.det h))
  obtain ⟨hr, hrprod⟩ := H.product_formula a b
  obtain ⟨hs, hsprod⟩ := H.product_formula
    (Matrix.GeneralLinearGroup.det g) (Matrix.GeneralLinearGroup.det h)
  have hpr : Function.HasFiniteMulSupport (fun v => p (r v)) :=
    Function.HasFiniteMulSupport.fun_comp hr p.map_one
  have hps : Function.HasFiniteMulSupport (fun v => p (s v)) :=
    Function.HasFiniteMulSupport.fun_comp hs p.map_one
  have hformula :
      (fun v : FinPlace F => kpCocycle D H v
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h)) =
      (fun v => p (r v) * p (s v)) := by
    funext v
    simp only [kpCocycle, ← Matrix.GeneralLinearGroup.map_mul, hx, hd]
    dsimp [p, r, s, a, b]
    simp only [map_div, map_mul]
  rw [hformula]
  refine ⟨Function.HasFiniteMulSupport.mul hpr hps, ?_⟩
  calc
    (∏ᶠ v, p (r v) * p (s v)) = (∏ᶠ v, p (r v)) * (∏ᶠ v, p (s v)) :=
      finprod_mul_distrib hpr hps
    _ = p (∏ᶠ v, r v) * p (∏ᶠ v, s v) := by
      rw [p.map_finprod hr, p.map_finprod hs]
    _ = 1 := by rw [hrprod, hsprod, p.map_one, mul_one]

theorem adelicCoverAux_cover_global_factorization (k : GL (Fin 2) F) :
    (∃ c : Fˣ, ∃ y : Fˣ, ∃ t : F,
      k = Matrix.GeneralLinearGroup.scalar (Fin 2) c *
        diagM F y * upperM F t) ∨
    (∃ c : Fˣ, ∃ t : F, ∃ y : Fˣ,
      ∃ u : F,
      k = Matrix.GeneralLinearGroup.scalar (Fin 2) c * upperM F t *
        diagM F y * weylM F *
          upperM F u) := by
  classical
  let M : Matrix (Fin 2) (Fin 2) F := k
  let a := M 0 0
  let b := M 0 1
  let c₀ := M 1 0
  let d := M 1 1
  by_cases hc : c₀ = 0
  · have hdet : M.det ≠ 0 := by simpa [M] using k.det_ne_zero
    have ha : a ≠ 0 := by
      intro ha
      apply hdet
      rw [Matrix.det_fin_two]
      simp [a, c₀, d, hc, ha, M]
    have hd : d ≠ 0 := by
      intro hd
      apply hdet
      rw [Matrix.det_fin_two]
      simp [a, c₀, d, hc, hd, M]
    let cU : Fˣ := Units.mk0 d hd
    let y : Fˣ := Units.mk0 (a / d) (div_ne_zero ha hd)
    let t : F := b / a
    have heq : k = Matrix.GeneralLinearGroup.scalar (Fin 2) cU *
        diagM F y * upperM F t := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [M, a, b, c₀, d, cU, y, t, hc,
          Matrix.GeneralLinearGroup.scalar, diagM, upperM, Matrix.mul_apply,
          Fin.sum_univ_two] <;>
        field_simp [ha, hd, M, a, b, c₀, d] <;> ring
    exact Or.inl ⟨cU, y, t, heq⟩
  · have hcne : c₀ ≠ 0 := hc
    have hdet : M.det ≠ 0 := by simpa [M] using k.det_ne_zero
    let cU : Fˣ := Units.mk0 c₀ hcne
    have hy : -M.det / c₀ ^ 2 ≠ 0 := by
      apply div_ne_zero
      · exact neg_ne_zero.mpr hdet
      · exact pow_ne_zero 2 hcne
    let y : Fˣ := Units.mk0 (-M.det / c₀ ^ 2) hy
    let t : F := a / c₀
    let u : F := d / c₀
    have heq : k = Matrix.GeneralLinearGroup.scalar (Fin 2) cU *
        upperM F t * diagM F y *
          weylM F * upperM F u := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [M, a, b, c₀, d, cU, y, t, u, hcne,
          Matrix.GeneralLinearGroup.scalar, upperM, diagM, weylM,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;>
        field_simp [hcne, M, a, b, c₀, d] <;> ring
    exact Or.inr ⟨cU, t, y, u, heq⟩


end ArtinPrimitiveRoots.A1.Theta
