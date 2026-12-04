import ArtinPrimitiveRoots.Theta.EisPart030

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

/-- Genuineness follows by inserting the center into one local component. -/
theorem whit_center (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (ζ : rootsOfUnity 3 ℂ) (g : P.tc.G) :
    whittakerE P G μ Fs (P.tc.z ζ * g) = ((ζ : ℂˣ) : ℂ) * whittakerE P G μ Fs g := by
  classical
  obtain ⟨I, hI, hImax⟩ :=
    Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField F)
  let v : FinPlace F := ⟨I, hImax.isPrime, hI⟩
  obtain ⟨x, hx⟩ := P.q_surj g
  let y : P.RP := P.incl v ((P.loc v).z ζ)
  let cf : FinPlace F → ℂ := fun w => if w = v then ((ζ : ℂˣ) : ℂ) else 1
  have hcf : (Function.mulSupport cf).Finite := by
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    change w = v
    by_contra hwv
    exact hw (by simp only [cf, if_neg hwv])
  have hprod : (∏ᶠ w, cf w) = ((ζ : ℂˣ) : ℂ) := by
    calc
      (∏ᶠ w, cf w) = cf v := finprod_eq_single cf v (by
        intro w hw
        simp only [cf, if_neg hw])
      _ = ((ζ : ℂˣ) : ℂ) := by simp only [cf, if_pos rfl]
  have hlocal (w : FinPlace F) :
      jacquet (P.loc w) A (μ w)
        (rtr (P.compF w y) (rtr (P.compF w x) (Fs.f w))) =
      cf w • jacquet (P.loc w) A (μ w) (rtr (P.compF w x) (Fs.f w)) := by
    by_cases hw : w = v
    · subst w
      dsimp only [y]
      rw [P.incl_compF]
      simpa only [cf, if_pos rfl] using
        (jacquet_equiv (P.loc v) (G.T v) A (μ v) s
          (rtr (P.compF v x) (Fs.f v)) ((Fs.f_sec v).rtr (P.compF v x))).2 ζ
    · have hother : P.compF w y = 1 :=
        P.incl_compF_other v w (Ne.symm hw) ((P.loc v).z ζ)
      rw [hother]
      simp only [cf, if_neg hw, one_smul]
      apply congrArg (jacquet (P.loc w) A (μ w))
      funext h
      simp only [rtr, mul_one]
  have hcomplex (w : InfinitePlace F) :
      jacquetC (rtr (P.compC w y) (rtr (P.compC w x) (Fs.fC w))) =
      (1 : ℂ) * jacquetC (rtr (P.compC w x) (Fs.fC w)) := by
    have hcomp : P.compC w y = 1 := P.incl_compC v ((P.loc v).z ζ) w
    rw [hcomp, one_mul]
    apply congrArg jacquetC
    funext h
    simp only [rtr, mul_one]
  have hW := whit_translate_scalar P G μ hs Fs y x cf hcf (fun _ => 1) hlocal hcomplex
  have hy : P.q y = P.tc.z ζ := (P.q_incl v ((P.loc v).z ζ)).trans (P.emb_z v ζ)
  have hqx : P.q (y * x) = P.tc.z ζ * g := by rw [map_mul, hy, hx]
  rw [hqx, hprod, hx] at hW
  simpa only [Finset.prod_const_one, mul_one] using hW

theorem whit_unipotentS (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (u : S.FS) (g : P.tc.G) :
    whittakerE P G μ Fs (P.tc.nS (Multiplicative.ofAdd u) * g) =
      S.e A u * whittakerE P G μ Fs g := by
  classical
  obtain ⟨x, hx⟩ := P.q_surj g
  obtain ⟨y, hy, hFy, hCy⟩ := P.nS_components u
  let cf : FinPlace F → ℂ := fun v =>
    if hv : v ∈ S.Sf then A.ψ v (u.1 ⟨v, hv⟩) else 1
  have hsupport : Function.mulSupport cf ⊆ (S.Sf : Set (FinPlace F)) := by
    intro v hv
    change v ∈ S.Sf
    by_contra hvS
    exact hv (by simp only [cf, dif_neg hvS])
  have hcf : (Function.mulSupport cf).Finite := S.Sf.finite_toSet.subset hsupport
  have hprod : (∏ᶠ v, cf v) = ∏ v : S.Sf, A.ψ v.1 (u.1 v) := by
    rw [finprod_eq_prod_of_mulSupport_subset cf hsupport,
      ← Finset.prod_coe_sort S.Sf cf]
    apply Finset.prod_congr rfl
    intro v _
    simp only [cf, dif_pos v.property]
  have hlocal (v : FinPlace F) :
      jacquet (P.loc v) A (μ v)
        (rtr (P.compF v y) (rtr (P.compF v x) (Fs.f v))) =
      cf v • jacquet (P.loc v) A (μ v) (rtr (P.compF v x) (Fs.f v)) := by
    by_cases hv : v ∈ S.Sf
    · rw [hFy v, dif_pos hv]
      simpa only [cf, dif_pos hv] using
        (jacquet_equiv (P.loc v) (G.T v) A (μ v) s
          (rtr (P.compF v x) (Fs.f v)) ((Fs.f_sec v).rtr (P.compF v x))).1
            (u.1 ⟨v, hv⟩)
    · rw [hFy v, dif_neg hv]
      simp only [cf, dif_neg hv, one_smul]
      apply congrArg (jacquet (P.loc v) A (μ v))
      funext h
      simp only [rtr, mul_one]
  have hs0 : 0 < s.re := by linarith only [hs]
  have hcomplex (w : InfinitePlace F) :
      jacquetC (rtr (P.compC w y) (rtr (P.compC w x) (Fs.fC w))) =
      psiC (u.2 w) * jacquetC (rtr (P.compC w x) (Fs.fC w)) := by
    have hf : IsSectionC s (rtr (P.compC w x) (Fs.fC w)) := by
      intro t a h
      simpa only [rtr, mul_assoc] using (Fs.fC_sec w).1 t a (h * P.compC w x)
    have hcont : Continuous (rtr (P.compC w x) (Fs.fC w)) := by
      change Continuous (fun h : PGL2 ℂ => Fs.fC w (h * P.compC w x))
      exact (Fs.fC_sec w).2.comp (continuous_id.mul continuous_const)
    rw [hCy w]
    change jacquetC (rtr (nC (u.2 w)) (rtr (P.compC w x) (Fs.fC w))) = _
    exact jacquetC_equiv s hs0 (rtr (P.compC w x) (Fs.fC w)) hf hcont (u.2 w)
  have hW := whit_translate_scalar P G μ hs Fs y x cf hcf
    (fun w => psiC (u.2 w)) hlocal hcomplex
  have hqx : P.q (y * x) = P.tc.nS (Multiplicative.ofAdd u) * g := by
    rw [map_mul, hy, hx]
  rw [hqx, hprod, hx] at hW
  simpa only [SData.e] using hW

theorem whit_unipotentExterior (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 1 / 2 < s.re)
    (Fs : GlobalSection P G s) (v : FinPlace F) (hv : v ∉ S.Sf)
    (u : v.adicCompletion F) (g : P.tc.G) :
    whittakerE P G μ Fs (P.tc.n v (Multiplicative.ofAdd u) * g) =
      A.ψ v u * whittakerE P G μ Fs g := by
  classical
  obtain ⟨x, hx⟩ := P.q_surj g
  let y : P.RP := P.incl v ((P.loc v).n (Multiplicative.ofAdd u))
  let cf : FinPlace F → ℂ := fun w => if w = v then A.ψ v u else 1
  have hcf : (Function.mulSupport cf).Finite := by
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    change w = v
    by_contra hwv
    exact hw (by simp only [cf, if_neg hwv])
  have hprod : (∏ᶠ w, cf w) = A.ψ v u := by
    calc
      (∏ᶠ w, cf w) = cf v := finprod_eq_single cf v (by
        intro w hw
        simp only [cf, if_neg hw])
      _ = A.ψ v u := by simp only [cf, if_pos rfl]
  have hlocal (w : FinPlace F) :
      jacquet (P.loc w) A (μ w)
        (rtr (P.compF w y) (rtr (P.compF w x) (Fs.f w))) =
      cf w • jacquet (P.loc w) A (μ w) (rtr (P.compF w x) (Fs.f w)) := by
    by_cases hw : w = v
    · subst w
      dsimp only [y]
      rw [P.incl_compF]
      simpa only [cf, if_pos rfl] using
        (jacquet_equiv (P.loc v) (G.T v) A (μ v) s
          (rtr (P.compF v x) (Fs.f v)) ((Fs.f_sec v).rtr (P.compF v x))).1 u
    · have hother : P.compF w y = 1 :=
        P.incl_compF_other v w (Ne.symm hw) ((P.loc v).n (Multiplicative.ofAdd u))
      rw [hother]
      simp only [cf, if_neg hw, one_smul]
      apply congrArg (jacquet (P.loc w) A (μ w))
      funext h
      simp only [rtr, mul_one]
  have hcomplex (w : InfinitePlace F) :
      jacquetC (rtr (P.compC w y) (rtr (P.compC w x) (Fs.fC w))) =
      (1 : ℂ) * jacquetC (rtr (P.compC w x) (Fs.fC w)) := by
    have hcomp : P.compC w y = 1 :=
      P.incl_compC v ((P.loc v).n (Multiplicative.ofAdd u)) w
    rw [hcomp, one_mul]
    apply congrArg jacquetC
    funext h
    simp only [rtr, mul_one]
  have hW := whit_translate_scalar P G μ hs Fs y x cf hcf (fun _ => 1) hlocal hcomplex
  have hy : P.q y = P.tc.n v (Multiplicative.ofAdd u) :=
    (P.q_incl v ((P.loc v).n (Multiplicative.ofAdd u))).trans
      (P.emb_n v hv (Multiplicative.ofAdd u))
  have hqx : P.q (y * x) = P.tc.n v (Multiplicative.ofAdd u) * g := by
    rw [map_mul, hy, hx]
  rw [hqx, hprod, hx] at hW
  simpa only [Finset.prod_const_one, mul_one] using hW

/-- The rational finite unipotent has trivial complex components. -/
theorem whit_nFin_lift (P : CoverPackage D S H A) (ξ : F) :
    ∃ y : P.RP, P.q y = nFin P ξ ∧
      (∀ v : FinPlace F, P.compF v y =
        (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ))) ∧
      ∀ w, P.compC w y = 1 := by
  classical
  have upper_map {K : Type} [Field K] (f : F →+* K) :
      Matrix.GeneralLinearGroup.map f (upperGL ξ) = upperM K (f ξ) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map_apply, upperGL, upperM]
  obtain ⟨z, hzq, hzF, hzC⟩ := P.nS_components
    ((0 : ∀ v : S.Sf, v.1.adicCompletion F), -(infEmbA ξ))
  refine ⟨P.ratRP (upperGL ξ) * z, ?_, ?_, ?_⟩
  · rw [map_mul, P.q_ratRP, hzq]
    rfl
  · intro v
    rw [map_mul, P.compF_ratRP, upper_map, hzF v]
    have hz : (if hv : v ∈ S.Sf then
        (P.loc v).n (Multiplicative.ofAdd
          ((0 : ∀ u : S.Sf, u.1.adicCompletion F) ⟨v, hv⟩)) else 1) = 1 := by
      split_ifs <;> simp
    rw [hz, mul_one, ← (P.loc v).sec_n]
  · intro w
    rw [map_mul, P.compC_ratRP, upper_map, hzC w]
    have hupper : upperM ℂ (w.embedding ξ) * upperM ℂ (-w.embedding ξ) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [upperM, Matrix.mul_apply, Fin.sum_univ_two]
    change QuotientGroup.mk (upperM ℂ (w.embedding ξ)) *
      QuotientGroup.mk (upperM ℂ (-w.embedding ξ)) = (1 : PGL2 ℂ)
    rw [← QuotientGroup.mk_mul, hupper, QuotientGroup.mk_one]


end Eis

end ArtinPrimitiveRoots.A1.Theta
