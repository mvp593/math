import ArtinPrimitiveRoots.Theta.EisPart002

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

theorem eisAux_scalarOf_z_invariance_at (P : CoverPackage D S H A)
    (G : GlobalDatum P) {s : ℂ} (Fs : GlobalSection P G s)
    (v : FinPlace F) (ζ : rootsOfUnity 3 ℂ) (g : P.tc.G) :
    scalarOf P G Fs.f Fs.fC (P.tc.z ζ * g) =
      ((ζ : ℂˣ) : ℂ) * scalarOf P G Fs.f Fs.fC g := by
  classical
  let r : P.RP := P.incl v ((P.loc v).z ζ)
  obtain ⟨y, hqy⟩ := P.q_surj g
  have hqr : P.q r = P.tc.z ζ := by
    dsimp [r]
    rw [P.q_incl, P.emb_z]
  have hqmul : P.q (r * y) = P.tc.z ζ * g := by
    rw [(P.q).map_mul, hqr, hqy]
  let α : FinPlace F → ℂ := fun u => G.lam u (Fs.f u (P.compF u y))
  let β : FinPlace F → ℂ := fun u => G.lam u (Fs.f u (P.compF u (r * y)))
  let χ : FinPlace F → ℂ := fun u => if u = v then ((ζ : ℂˣ) : ℂ) else 1
  have hβα : ∀ u, β u = χ u * α u := by
    intro u
    change G.lam u (Fs.f u (P.compF u (r * y))) = χ u * α u
    rw [(P.compF u).map_mul]
    by_cases huv : u = v
    · subst u
      rw [P.incl_compF]
      have hs := (Fs.f_sec v).2.1 ζ (P.compF v y)
      rw [hs]
      simp [χ, α, map_smul]
    · rw [P.incl_compF_other v u (Ne.symm huv)]
      simp [χ, α, huv]
  have hχfinite : Function.HasFiniteMulSupport χ := by
    change (Function.mulSupport χ).Finite
    apply Set.Finite.subset (Set.finite_singleton v)
    intro u hu
    by_contra huv
    have hneq : u ≠ v := by simpa [Finset.mem_singleton] using huv
    have hχ : χ u = 1 := by simp [χ, hneq]
    exact (Function.mem_mulSupport.mp hu) hχ
  have hαfinite : Function.HasFiniteMulSupport α := (scalarOf_q P G Fs y).1
  have hβfinite : Function.HasFiniteMulSupport β := (scalarOf_q P G Fs (r * y)).1
  have hβprod : (∏ᶠ u, β u) = (∏ᶠ u, χ u) * ∏ᶠ u, α u := by
    have hfun : β = fun u => χ u * α u := funext hβα
    rw [hfun]
    exact finprod_mul_distrib hχfinite hαfinite
  have hχprod : (∏ᶠ u, χ u) = ((ζ : ℂˣ) : ℂ) := by
    have hout : ∀ u, u ∉ ({v} : Finset (FinPlace F)) → χ u = 1 := by
      intro u hu
      have hneq : u ≠ v := by simpa [Finset.mem_singleton] using hu
      simp [χ, hneq]
    rw [finprod_eq_prod_of_mulSupport_subset χ (Function.mulSupport_subset_iff'.2 hout)]
    simp [χ]
  have hC : ∀ w, Fs.fC w (P.compC w (r * y)) = Fs.fC w (P.compC w y) := by
    intro w
    rw [(P.compC w).map_mul, P.incl_compC]
    have hs := (Fs.fC_sec w).1 0 1 (P.compC w y)
    simpa using hs
  have harch : (∏ w, Fs.fC w (P.compC w (r * y))) =
      ∏ w, Fs.fC w (P.compC w y) := by
    apply Finset.prod_congr rfl
    intro w hw
    exact hC w
  rw [← hqmul, ← hqy, (scalarOf_q P G Fs (r * y)).2, (scalarOf_q P G Fs y).2]
  rw [hβprod, hχprod, harch]
  ring

theorem eisAux_scalar_nonempty_finPlace : Nonempty (FinPlace F) := by
  letI : IsDedekindDomain (𝓞 F) := inferInstance
  have hnot : ¬ IsField (𝓞 F) := NumberField.RingOfIntegers.not_isField F
  rcases (Ring.not_isField_iff_exists_prime (R := 𝓞 F)).mp hnot with ⟨I, hI0, hI⟩
  exact ⟨⟨I, hI, hI0⟩⟩

theorem eisAux_complexOfReal_cpow_finset_prod {ι : Type} [DecidableEq ι]
    (t : Finset ι) (a : ι → ℝ) (p : ℂ) (ha : ∀ i ∈ t, 0 ≤ a i) :
    ((∏ i ∈ t, a i : ℝ) : ℂ) ^ p = ∏ i ∈ t, ((a i : ℝ) : ℂ) ^ p := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    have hprod : 0 ≤ ∏ j ∈ t, a j :=
      Finset.prod_nonneg (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hit, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (ha i (by simp)) hprod p]
    rw [ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))]
    simp [Finset.prod_insert, hit]

theorem eisAux_scalar_abs_product_formula (D : FieldData F) (δ : Fˣ) :
    (∏ᶠ v : FinPlace F, absFin v (toLoc v δ)) *
      ∏ w : InfinitePlace F, Complex.normSq (w.embedding (δ : F)) = 1 := by
  letI : IsTotallyComplex F := D.isTotallyComplex
  have hfinite : (∏ᶠ v : FinPlace F, absFin v (toLoc v δ)) =
      ∏ᶠ v : FinitePlace F, v (δ : F) := by
    calc
      ∏ᶠ v : FinPlace F, absFin v (toLoc v δ) =
          ∏ᶠ v : FinPlace F, ‖FinitePlace.embedding v (δ : F)‖ := by
        apply finprod_congr
        intro v
        simpa [toLoc] using absFin_algebraMap v (δ : F)
      _ = ∏ᶠ v : FinitePlace F, v (δ : F) := by
        rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
        apply finprod_congr
        intro v
        simp [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have harch : (∏ w : InfinitePlace F, Complex.normSq (w.embedding (δ : F))) =
      ∏ w : InfinitePlace F, w (δ : F) ^ w.mult := by
    apply Finset.prod_congr rfl
    intro w hw
    exact normSq_embedding_eq w (δ : F)
  have hprod := prod_abs_eq_one (Units.ne_zero δ)
  calc
    (∏ᶠ v : FinPlace F, absFin v (toLoc v δ)) *
        ∏ w : InfinitePlace F, Complex.normSq (w.embedding (δ : F)) =
      (∏ᶠ v : FinitePlace F, v (δ : F)) *
        ∏ w : InfinitePlace F, w (δ : F) ^ w.mult := by rw [hfinite, harch]
    _ = (∏ w : InfinitePlace F, w (δ : F) ^ w.mult) *
        ∏ᶠ v : FinitePlace F, v (δ : F) := by ac_rfl
    _ = 1 := hprod

theorem eisAux_scalar_abs_cpow_product (D : FieldData F) (δ : Fˣ) (p : ℂ) :
    (∏ᶠ v : FinPlace F, ((absFin v (toLoc v δ) : ℝ) : ℂ) ^ p) *
      ∏ w : InfinitePlace F,
        ((Complex.normSq (w.embedding (δ : F)) : ℝ) : ℂ) ^ p = 1 := by
  classical
  let A : FinPlace F → ℝ := fun v => absFin v (toLoc v δ)
  let B : InfinitePlace F → ℝ := fun w => Complex.normSq (w.embedding (δ : F))
  have hnorm : Function.HasFiniteMulSupport
      (fun v : FinPlace F => ‖FinitePlace.embedding v (δ : F)‖) := by
    simpa using finitePlace_mk_hasFiniteMulSupport (Units.ne_zero δ)
  have hAeq (v : FinPlace F) : A v = ‖FinitePlace.embedding v (δ : F)‖ := by
    simpa [A, toLoc] using absFin_algebraMap v (δ : F)
  have hAfinite : Function.HasFiniteMulSupport A := by
    change (Function.mulSupport A).Finite
    rw [show A = fun v : FinPlace F => ‖FinitePlace.embedding v (δ : F)‖ from funext hAeq]
    exact hnorm
  have hA_nonneg (v : FinPlace F) : 0 ≤ A v := by
    dsimp [A, absFin]
    split_ifs <;> positivity
  have hB_nonneg (w : InfinitePlace F) : 0 ≤ B w := by
    exact Complex.normSq_nonneg _
  let α : FinPlace F → ℂ := fun v => ((A v : ℝ) : ℂ) ^ p
  let t := hAfinite.toFinset
  have hAout : ∀ v, v ∉ t → A v = 1 := by
    intro v hv
    apply Function.notMem_mulSupport.mp
    intro h
    apply hv
    simpa [t] using hAfinite.mem_toFinset.mpr h
  have hαout : ∀ v, v ∉ t → α v = 1 := by
    intro v hv
    simp [α, hAout v hv]
  have hfinite_cpow : (∏ᶠ v : FinPlace F, α v) =
      ((∏ᶠ v : FinPlace F, A v : ℝ) : ℂ) ^ p := by
    rw [finprod_eq_prod_of_mulSupport_subset α (Function.mulSupport_subset_iff'.2 hαout),
      finprod_eq_prod_of_mulSupport_subset A (Function.mulSupport_subset_iff'.2 hAout)]
    exact (eisAux_complexOfReal_cpow_finset_prod t A p (fun v hv => hA_nonneg v)).symm
  have harch_cpow : (∏ w : InfinitePlace F, ((B w : ℝ) : ℂ) ^ p) =
      ((∏ w : InfinitePlace F, B w : ℝ) : ℂ) ^ p := by
    exact (eisAux_complexOfReal_cpow_finset_prod Finset.univ B p (fun w hw => hB_nonneg w)).symm
  have hbase := eisAux_scalar_abs_product_formula D δ
  rw [show ∏ᶠ v : FinPlace F, α v =
        (∏ᶠ v : FinPlace F, ((absFin v (toLoc v δ) : ℝ) : ℂ) ^ p) from by
          apply finprod_congr; intro v; rfl] at hfinite_cpow
  rw [show ∏ w : InfinitePlace F, ((B w : ℝ) : ℂ) ^ p =
        ∏ w : InfinitePlace F,
          ((Complex.normSq (w.embedding (δ : F)) : ℝ) : ℂ) ^ p from by
          apply Finset.prod_congr rfl; intro w hw; rfl] at harch_cpow
  rw [hfinite_cpow, harch_cpow]
  have hfinbase_nonneg : 0 ≤ ∏ᶠ v : FinPlace F, A v := by
    rw [show (∏ᶠ v : FinPlace F, A v) = ∏ v ∈ t, A v from
      finprod_eq_prod_of_mulSupport_subset A (Function.mulSupport_subset_iff'.2 hAout)]
    exact Finset.prod_nonneg (fun v hv => hA_nonneg v)
  have harchbase_nonneg : 0 ≤ ∏ w : InfinitePlace F, B w :=
    Finset.prod_nonneg (fun w hw => hB_nonneg w)
  rw [← Complex.mul_cpow_ofReal_nonneg hfinbase_nonneg harchbase_nonneg p,
    ← Complex.ofReal_mul, hbase]
  simp

theorem eisAux_scalar_glMap_diagGL {K : Type} [Field K] (φ : F →+* K) (δ : Fˣ) :
    Matrix.GeneralLinearGroup.map φ (diagGL δ) =
      diagM K (Units.map φ.toMonoidHom δ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGL, diagM]


end Eis

end ArtinPrimitiveRoots.A1.Theta
