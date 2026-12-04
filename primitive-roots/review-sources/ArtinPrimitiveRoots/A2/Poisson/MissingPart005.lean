import ArtinPrimitiveRoots.A2.Poisson.MissingPart004

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
theorem poissonAux_po_finite_diagR_inter_compact (D : FieldData F) (K : Set S.FS)
    (hK : IsCompact K) :
    (K ∩ S.diagR).Finite := by
  let Hring : Subring S.FS := (S.diag.comp S.R.val.toRingHom).range
  let H : AddSubgroup S.FS := Hring.toAddSubgroup
  have hH : (H : Set S.FS) = S.diagR := by
    change Set.range (fun x : S.R => S.diag (x : F)) = _
    rfl
  have hdiscrete : IsDiscrete (H : Set S.FS) := by
    simpa only [hH] using (S.diagR_discrete_cocompact D).1
  have hclosed : IsClosed (H : Set S.FS) := H.isClosed_of_isDiscrete hdiscrete
  have hcompact : IsCompact (K ∩ (H : Set S.FS)) := hK.inter_right hclosed
  have hdiscrete' : IsDiscrete (K ∩ (H : Set S.FS)) :=
    hdiscrete.mono Set.inter_subset_right
  have hfinite := hcompact.finite hdiscrete'
  simpa only [hH] using hfinite

theorem poissonAux_po_probe_row_support_finite (X : ℝ) (t : S.FSˣ) (s : S.ExtIdeal) :
    (Function.support (fun m : S.R =>
      W.W0 (S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val))).Finite := by
  classical
  let a : S.FSˣ := t * R.sheets.ellU (qI s.1 * X)
  let K : Set S.FS := (fun y : S.FS => y * (a : S.FS)) '' tsupport W.W0
  have hWcompact : IsCompact (tsupport W.W0) := W.W0_compact
  have hK : IsCompact K := by
    change IsCompact ((fun y : S.FS => y * (a : S.FS)) '' tsupport W.W0)
    exact hWcompact.image (continuous_id.mul continuous_const)
  have hfinite := poissonAux_po_finite_diagR_inter_compact D K hK
  have hdiag : Function.Injective (fun m : S.R => S.diag (m : F)) := by
    intro m n hmn
    apply Subtype.ext
    apply v0.embedding.injective
    change (S.diag (m : F)).2 v0 = (S.diag (n : F)).2 v0
    exact congrArg (fun y : S.FS => y.2 v0) hmn
  apply Set.Finite.of_injOn (f := fun m : S.R => S.diag (m : F))
    (s := Function.support (fun m : S.R =>
      W.W0 (S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val)))
    (t := K ∩ S.diagR) ?_ ?_ hfinite
  · intro m hm
    have hts : S.diag (m : F) * (a⁻¹ : S.FS) ∈ tsupport W.W0 := by
      apply subset_closure
      have hne : W.W0 (S.diag (m : F) * (a⁻¹ : S.FS)) ≠ 0 := by
        simpa [a] using Function.mem_support.mp hm
      exact Function.mem_support.mpr hne
    constructor
    · refine ⟨S.diag (m : F) * (a⁻¹ : S.FS), hts, ?_⟩
      change (S.diag (m : F) * (a⁻¹ : S.FS)) * (a : S.FS) = S.diag (m : F)
      calc
        _ = S.diag (m : F) * ((a⁻¹ : S.FS) * (a : S.FS)) := by ac_rfl
        _ = S.diag (m : F) := by simp
    · exact ⟨m, rfl⟩
  · intro m hm n hn hmn
    exact hdiag hmn

theorem poissonAux_po_probe_row_support_uniform (X : ℝ) (s : S.ExtIdeal) :
    {m : S.R | ∃ t : S.FSˣ, (t : S.FS) ∈ omegaAt R 1 ∧
      W.W0 (S.diag (m : F) * ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) ≠ 0}.Finite := by
  classical
  obtain ⟨K, hK, hOmega⟩ := R.sheets.omega_bounded
  let a0 : S.FSˣ := R.sheets.ellU 1
  let a1 : S.FSˣ := R.sheets.ellU (qI s.1 * X)
  let Kunit : Set S.FS := (fun x : S.FS => (a0 : S.FS) * x * (a1 : S.FS)) '' K
  have hWcompact : IsCompact (tsupport W.W0) := W.W0_compact
  have hKunit : IsCompact Kunit := by
    change IsCompact ((fun x : S.FS => (a0 : S.FS) * x * (a1 : S.FS)) '' K)
    exact hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  let Ktotal : Set S.FS :=
    (fun p : S.FS × S.FS => p.1 * p.2) '' (tsupport W.W0 ×ˢ Kunit)
  have hKtotal : IsCompact Ktotal := by
    change IsCompact ((fun p : S.FS × S.FS => p.1 * p.2) ''
      (tsupport W.W0 ×ˢ Kunit))
    exact (hWcompact.prod hKunit).image (continuous_fst.mul continuous_snd)
  have hfinite := poissonAux_po_finite_diagR_inter_compact D Ktotal hKtotal
  have hdiag : Function.Injective (fun m : S.R => S.diag (m : F)) := by
    intro m n hmn
    apply Subtype.ext
    apply v0.embedding.injective
    change (S.diag (m : F)).2 v0 = (S.diag (n : F)).2 v0
    exact congrArg (fun y : S.FS => y.2 v0) hmn
  apply Set.Finite.of_injOn (f := fun m : S.R => S.diag (m : F))
    (s := {m : S.R | ∃ t : S.FSˣ, (t : S.FS) ∈ omegaAt R 1 ∧
      W.W0 (S.diag (m : F) * ((t * a1)⁻¹ : S.FSˣ).val) ≠ 0})
    (t := Ktotal ∩ S.diagR) ?_ ?_ hfinite
  · intro m hm
    obtain ⟨t, ht, hW⟩ := hm
    let y : S.FS :=
      S.diag (m : F) * ((t * a1)⁻¹ : S.FSˣ).val
    have hy : y ∈ tsupport W.W0 := by
      apply subset_closure
      exact Function.mem_support.mpr hW
    rcases ht with ⟨x, hx, htx⟩
    have hta : (t : S.FS) * (a1 : S.FS) ∈ Kunit := by
      refine ⟨x, hOmega hx, ?_⟩
      dsimp [Kunit]
      rw [htx]
    constructor
    · refine ⟨(y, (t : S.FS) * (a1 : S.FS)), ⟨hy, hta⟩, ?_⟩
      dsimp [y]
      simp [mul_assoc]
    · exact ⟨m, rfl⟩
  · intro m hm n hn hmn
    exact hdiag hmn

theorem poissonAux_po_probe_rows_on_compact (X : ℝ) (s : S.ExtIdeal)
    (K : Set S.FS) (hK : IsCompact K) :
    {m : S.R | ∃ t : S.FSˣ, (t : S.FS) ∈ K ∧
      W.W0 (S.diag (m : F) *
        ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) ≠ 0}.Finite := by
  classical
  let ell : S.FSˣ := R.sheets.ellU (qI s.1 * X)
  let Kunit : Set S.FS := (fun y : S.FS => y * (ell : S.FS)) '' K
  have hWcompact : IsCompact (tsupport W.W0) := W.W0_compact
  have hKunit : IsCompact Kunit := by
    change IsCompact ((fun y : S.FS => y * (ell : S.FS)) '' K)
    exact hK.image (continuous_id.mul continuous_const)
  let Ktotal : Set S.FS :=
    (fun p : S.FS × S.FS => p.1 * p.2) '' (tsupport W.W0 ×ˢ Kunit)
  have hKtotal : IsCompact Ktotal := by
    change IsCompact ((fun p : S.FS × S.FS => p.1 * p.2) ''
      (tsupport W.W0 ×ˢ Kunit))
    exact (hWcompact.prod hKunit).image (continuous_fst.mul continuous_snd)
  have hfinite := poissonAux_po_finite_diagR_inter_compact D Ktotal hKtotal
  have hdiag : Function.Injective (fun m : S.R => S.diag (m : F)) := by
    intro m n hmn
    apply Subtype.ext
    apply v0.embedding.injective
    change (S.diag (m : F)).2 v0 = (S.diag (n : F)).2 v0
    exact congrArg (fun y : S.FS => y.2 v0) hmn
  apply Set.Finite.of_injOn (f := fun m : S.R => S.diag (m : F))
    (s := {m : S.R | ∃ t : S.FSˣ, (t : S.FS) ∈ K ∧
      W.W0 (S.diag (m : F) * ((t * ell)⁻¹ : S.FSˣ).val) ≠ 0})
    (t := Ktotal ∩ S.diagR) ?_ ?_ hfinite
  · intro m hm
    obtain ⟨t, ht, hW⟩ := hm
    have hts : S.diag (m : F) * ((t * ell)⁻¹ : S.FSˣ).val ∈ tsupport W.W0 := by
      apply subset_closure
      exact Function.mem_support.mpr hW
    have harg : S.diag (m : F) * ((t * ell)⁻¹ : S.FSˣ).val * (t * ell : S.FS) =
        S.diag (m : F) := by simp [mul_assoc]
    constructor
    · refine ⟨(S.diag (m : F) * ((t * ell)⁻¹ : S.FSˣ).val, (t : S.FS) * ell),
        ⟨hts, ⟨(t : S.FS), ht, rfl⟩⟩, ?_⟩
      simpa [mul_assoc] using harg
    · exact ⟨m, rfl⟩
  · intro m hm n hn hmn
    exact hdiag hmn

lemma poissonAux_po_count_spanSingleton_div (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

lemma poissonAux_po_count_spanSingleton_eq_neg_log_valuation (v : FinPlace F)
    (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z =
      v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    poissonAux_po_count_spanSingleton_div v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe F v (by
      simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hn),
    ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe F v (by
      simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hd),
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : 𝓞 F) hd),
    v.intValuation_if_neg hn, v.intValuation_if_neg hd,
    WithZero.log_exp, WithZero.log_exp]
  ring


end Poisson

end ArtinPrimitiveRoots.A2
