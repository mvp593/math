import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.LocalNormGuards
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.GoodRationalError
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.BadSupport
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.BadSeriesDeviation
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.NormalizeBad
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.LocalAnalytic
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.DeviationSummable
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.ProductCompact
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.ProductAnalytic
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.ProductGrowth
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.DeletedIdentity
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.PrincipalNonzero
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.LocalParameterNorms
import ArtinPrimitiveRoots.A2.Poisson.MissingPart034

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

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
theorem poissonAux_euler_good_closed_of_summable (hE : EulerHypotheses R η)
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf) (ξ w z : ℂ)
    (hξ : 2 / 3 < ξ.re) (hw : 0 < w.re) (hz : 0 < z.re)
    (hfreq : frequencyValuation η U u v = 0)
    (hs : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖localEulerTerm R η U u v hv ξ w z i‖)) :
    localEuler R η U u v hv ξ w z = eulerGoodClosed (qI v.asIdeal)
      (localV v z) (localWvar η U u v w) (localDvar η U u v ξ)
      (localEvar (ϑ := ϑ) v ξ z) := by
  obtain ⟨hV, hW, hE1⟩ := local_norm_guards η U u v hv ξ w z
    (poissonAux_euler_hecke_prime_norm_le R v) hξ hw hz
  have hm := poissonAux_euler_good_term_model R η U hE u v hv ξ w z hfreq
  have hmodel : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      eulerGoodTermModel (qI v.asIdeal) (localV v z) (localWvar η U u v w)
        (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z)
        i.1.1 i.2.1 i.2.2.1 i.2.2.2) := hs.of_norm.congr hm
  unfold localEuler
  simp_rw [hm]
  exact poissonAux_euler_good_model_tsum _ _ _ _ _ hV hW hE1 hmodel

theorem poissonAux_euler_absolute_local_bounds (hE : EulerHypotheses R η) :
    HasPoHLocalBounds R η U 128 ((2 : ℝ) ^ (2000 : ℕ)) := by
  refine ⟨by norm_num, by exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by decide : (2000 : ℕ) ≠ 0), ?_⟩
  intro u v hv p hQ hp
  have margins := poissonAux_po_H_absolute_region_margins p hp
  have hs := poissonAux_po_H_absolute_local_summable R η U u v hv (p 0) (p 1) (p 2)
    margins.1 margins.2.1 margins.2.2.1
  refine ⟨hs, ?_⟩
  by_cases hfreq : frequencyValuation η U u v = 0
  · rw [if_pos hfreq]
    have hclosed := poissonAux_euler_good_closed_of_summable R η U hE u v hv (p 0) (p 1) (p 2)
      margins.1 margins.2.1 margins.2.2.1 hfreq hs
    obtain ⟨hV, hW, hD, hE1⟩ := local_parameter_norms R η U hE u v hv (p 0) (p 1) (p 2)
    have hvec : (![p 0, p 1, p 2] : Triple) = p := by ext i; fin_cases i <;> rfl
    have hbound := good_rational_error (qI v.asIdeal) (p 0) (p 1) (p 2)
      (localV v (p 2)) (localWvar η U u v (p 1)) (localDvar η U u v (p 0))
      (localEvar (ϑ := ϑ) v (p 0) (p 2)) hQ (by simpa [hvec] using hp) hV hW hD hE1
    simpa [normalizedLocal, hclosed] using hbound
  · rw [if_neg hfreq]
    have hC0 : ∀ k J, localC R v hv 0 k J = if k = 0 then 1 else if J = 0 then 1 else 0 := by
      intro k J
      by_cases hk : k = 0
      · simpa [hk] using (po_C_local_values R v hv J).1
      · simpa [hk] using (po_C_local_values R v hv J).2.1 k (Nat.pos_of_ne_zero hk)
    have hC1 : ∀ J, 0 < J → localC R v hv 1 0 J = 0 := by
      intro J hJ
      have h := ((po_C_local_values R v hv J).2.2 1 (by omega)).1
      have hT := poissonAux_euler_localT_primeGen_pow R v hv 1 J
      simpa [Nat.ne_of_gt hJ] using h.trans (by simpa [Nat.ne_of_gt hJ] using hT)
    obtain ⟨hbase, ht0, ht1⟩ := bad_support R η U u v hv (p 0) (p 1) (p 2) hfreq hC0 hC1
    have hVtail : ∀ m, localEulerTerm R η U u v hv (p 0) (p 1) (p 2) (0, 0, 0, m) =
        localV v (p 2) ^ m := by
      intro m
      have hC := (po_C_local_values R v hv (frequencyValuation η U u v + 6 * m)).1
      have hpow : localV v (p 2) ^ m =
          (qI v.asIdeal : ℂ) ^ (-(6 : ℂ) * (m : ℂ) * p 2) := by
        dsimp [localV]
        rw [← Complex.cpow_mul_nat]
        congr 1
        ring
      simpa [localEulerTerm, hC] using hpow.symm
    have hk2 : ∀ i : Fin 2 × ℕ × ℕ × ℕ, 0 < i.1.1 + 3 * i.2.1 → 2 ≤ i.2.2.1 →
        localEulerTerm R η U u v hv (p 0) (p 1) (p 2) i = 0 := by
      intro i ht hk
      have hC := (((po_C_local_values R v hv (frequencyValuation η U u v + 6 * i.2.2.2)).2.2
        (i.1.1 + 3 * i.2.1) ht).2.2.1) i.2.2.1 hk
      simp [localEulerTerm, hC]
    have hdev := bad_series_deviation R η U u v hv p hp hQ hs hVtail
      (poissonAux_po_H_absolute_positive_term_norm_le R η U u v hv (p 0) (p 1) (p 2)) hbase ht0 ht1 hk2
    exact normalize_bad R η U u v hv p hE hp hQ hdev

/-- po:euler-good-closed, 05:596-659. The zero-valuation local series is the frozen closed factor. -/
theorem po_euler_good_closed : EulerHypotheses R η → ∀ u v hv ξ w z, initialRegion ξ w z → frequencyValuation η U u v = 0 →
  localEuler R η U u v hv ξ w z = eulerGoodClosed (qI v.asIdeal) (localV v z)
    (localWvar η U u v w) (localDvar η U u v ξ) (localEvar (ϑ := ϑ) v ξ z) := by
  intro hE u v hv ξ w z hreg hfreq
  exact poissonAux_euler_good_closed_of_summable R η U hE u v hv ξ w z
    (by linarith [hreg.1]) (by linarith [hreg.2.1]) (by linarith [hreg.2.2])
    hfreq (poissonAux_euler_localEuler_summable R η U u v hv ξ w z hreg)
/-- Corrected by `sol-gate-a2b`: the constants are outputs of the local estimate, not arbitrary
inputs (`po:H-local-bounds`, 05:660–729). -/
theorem po_H_local_bounds :
  EulerHypotheses R η → ∃ C Q0 : ℝ, 0 < C ∧ 1 < Q0 ∧ HasPoHLocalBounds R η U C Q0 := by
  intro hE
  exact ⟨128, (2 : ℝ) ^ (2000 : ℕ), by norm_num, by exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by decide : (2000 : ℕ) ≠ 0),
    poissonAux_euler_absolute_local_bounds R η U hE⟩
variable (HC : EulerCorrection R η U)

/-- po:H-product, 05:731–755: normal convergence and holomorphy in three complex variables. -/
theorem po_H_product : EulerHypotheses R η → HasPoHProduct R η U HC := by
  intro hE
  obtain ⟨C, Q0, _, _, hb⟩ := po_H_local_bounds R η U hE
  have hs := deviation_summable R η U C Q0 hb
  have hl : ∀ u v hv, DifferentiableOn ℂ (fun p : Triple =>
      normalizedLocal R η U u v hv (p 0) (p 1) (p 2)) {p | eulerNeighborhood p} := by
    intro u v hv
    apply local_analytic R η U u v hv hE
    intro p hp
    have hm := poissonAux_po_H_absolute_region_margins p hp
    exact poissonAux_po_H_absolute_local_summable R η U u v hv (p 0) (p 1) (p 2) hm.1 hm.2.1 hm.2.2.1
  have hcompact := product_compact R η U HC C Q0 hE hb hl
  refine ⟨?_, product_analytic R η U HC hl hcompact, hcompact,
    product_growth R η U HC C Q0 hE hb hs⟩
  intro u p hp
  rw [HC.H_eq]
  have hm := multipliable_one_add_of_summable (hs u p hp)
  have heq (a : ℂ) : 1 + (a - 1) = a := by ring
  simpa only [heq] using hm.hasProd
variable (HA : HeckeAnalysis F)
/-- prop:euler-product, 05:407–433: analytic continuations, masked exterior values retained. -/
theorem prop_euler_product : EulerHypotheses R η →
  HasPoHProduct R η U HC ∧ (∀ u ξ w z, initialRegion ξ w z →
    calF R η U u ξ w z = HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ,w,z] /
      HA.LS S (η * (U.kummer u)⁻¹) ξ) ∧
  ((∀ v hv p, eulerNeighborhood p →
    ‖normalizedLocal R η U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2) →
      ∀ p, eulerNeighborhood p → HC.H U.one p ≠ 0) := by
  intro hE
  have hH := po_H_product R η U HC hE
  refine ⟨hH, deleted_identity R η U HC HA hE
    (fun u ξ w z hr => (po_euler_local_factorization R η U u ξ w z hr).2.2) hH.1, ?_⟩
  intro hsmall
  obtain ⟨C, Q0, _, _, hb⟩ := po_H_local_bounds R η U hE
  exact principal_nonzero R η U HC (deviation_summable R η U C Q0 hb U.one) hsmall
/-- def:po-H-eta, 05:757–765: the larger open half-plane includes the closed .998 boundary. -/
lemma poissonAux_euler_frequency_valuation_one_eq_zero (v : FinPlace F) (hv : v ∉ S.Sf)
    (hcount : 0 ≤ FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (U.repr U.one : F))) :
    frequencyValuation η U U.one v = 0 := by
  classical
  let x : S.R := U.repr U.one
  have hx : (x : F) ≠ 0 := U.repr_nonzero U.one
  have hxnorm : S.absS (S.diag (x : F)) = 1 := by
    rw [← U.q_eq_absS U.one, U.q_one]
  letI : IsTotallyComplex F := D.isTotallyComplex
  have hprod := prod_abs_eq_one hx
  have hf_supp : (Function.mulSupport fun w => ‖FinitePlace.embedding w (x : F)‖).Finite :=
    finitePlace_mk_hasFiniteMulSupport hx
  have h_split : (∏ᶠ w : HeightOneSpectrum (𝓞 F),
      ‖FinitePlace.embedding w (x : F)‖) =
      (∏ w ∈ S.Sf, ‖FinitePlace.embedding w (x : F)‖) *
        ∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖ := by
    have h_union := finprod_mem_union' (hst := disjoint_compl_right)
      (hs := S.Sf.finite_toSet.inter_of_left _)
      (ht := Set.Finite.subset hf_supp Set.inter_subset_right)
      (f := fun w => ‖FinitePlace.embedding w (x : F)‖)
    rw [Set.union_compl_self, finprod_mem_univ] at h_union
    rw [finprod_mem_coe_finset] at h_union
    exact h_union
  have h_prod_decomp : (∏ᶠ w : FinitePlace F, w (x : F)) =
      (∏ w ∈ S.Sf, ‖FinitePlace.embedding w (x : F)‖) *
        ∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖ := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    change (∏ᶠ w : HeightOneSpectrum (𝓞 F),
      ‖FinitePlace.embedding w (x : F)‖) = _
    exact h_split
  rw [h_prod_decomp] at hprod
  have h_absS : S.absS (S.diag (x : F)) =
      (∏ w ∈ S.Sf, ‖FinitePlace.embedding w (x : F)‖) *
        ∏ w : InfinitePlace F, w (x : F) ^ w.mult := absS_diag_eq S (x : F)
  have h_prod_absS : S.absS (S.diag (x : F)) *
      (∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖) = 1 := by
    rw [h_absS]
    calc
      ((∏ w ∈ S.Sf, ‖FinitePlace.embedding w (x : F)‖) *
          ∏ w : InfinitePlace F, w (x : F) ^ w.mult) *
          (∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖)
        = (∏ w : InfinitePlace F, w (x : F) ^ w.mult) *
            ((∏ w ∈ S.Sf, ‖FinitePlace.embedding w (x : F)‖) *
              ∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖) := by ring
      _ = 1 := hprod
  have hext : ∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖ = 1 := by
    simpa [hxnorm] using h_prod_absS
  have h_eq : (∏ᶠ w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖) =
      ∏ w ∈ hf_supp.toFinset with w ∉ S.Sf, ‖FinitePlace.embedding w (x : F)‖ :=
    finprod_mem_eq_prod_filter (fun w => ‖FinitePlace.embedding w (x : F)‖)
      ((S.Sf : Set (HeightOneSpectrum (𝓞 F)))ᶜ) hf_supp
  have hprod_fin : (∏ w ∈ hf_supp.toFinset with w ∉ S.Sf,
      ‖FinitePlace.embedding w (x : F)‖) = 1 := by
    rw [← h_eq]
    exact hext
  have hle : ∀ w ∈ hf_supp.toFinset.filter (fun w => w ∉ S.Sf),
      ‖FinitePlace.embedding w (x : F)‖₊ ≤ 1 := by
    intro w hw
    have hws := Finset.mem_filter.mp hw
    exact_mod_cast norm_embedding_le_one_of_valuation_le_one w (x : F)
      (x.property w hws.2)
  have hprod_fin_nn : (∏ w ∈ hf_supp.toFinset with w ∉ S.Sf,
      ‖FinitePlace.embedding w (x : F)‖₊) = 1 := by
    apply NNReal.coe_injective
    simpa using hprod_fin
  have hterms := (Finset.prod_eq_one_iff_of_le_one hle).mp hprod_fin_nn
  have hnorm_v : ‖FinitePlace.embedding v (x : F)‖ = 1 := by
    by_cases hmem : v ∈ hf_supp.toFinset
    · have hterm := hterms v (Finset.mem_filter.mpr ⟨hmem, hv⟩)
      have htermR : (‖FinitePlace.embedding v (x : F)‖₊ : ℝ) = 1 := by
        exact_mod_cast hterm
      simpa using htermR
    · have hnot : v ∉ Function.mulSupport
          (fun w => ‖FinitePlace.embedding w (x : F)‖) := by
        intro h
        apply hmem
        simpa using h
      have hnot' : ¬ ‖FinitePlace.embedding v (x : F)‖ ≠ 1 := by
        intro hne
        exact hnot ((Function.mem_mulSupport).2 hne)
      exact not_not.mp hnot'
  have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^
      (-FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F))) = 1 := by
    rw [← norm_embedding_eq_absNorm_zpow v (x : F) hx, hnorm_v]
  have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have htoNat : (FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F))).toNat = 0 := by
    by_contra hn
    let n := (FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F))).toNat
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hncast : (n : ℤ) = FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) :=
      Int.toNat_of_nonneg hcount
    have hpow' : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [hncast]
      exact hpow
    have hgt : 1 < (Ideal.absNorm v.asIdeal : ℝ) ^
        n :=
      one_lt_pow₀ hq hnpos.ne'
    have hlt : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(n : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact (inv_lt_one₀ (pow_pos (by positivity) _)).2 hgt
    linarith
  simpa [frequencyValuation, x] using htoNat



end PoissonSupplementary

end ArtinPrimitiveRoots.A2
