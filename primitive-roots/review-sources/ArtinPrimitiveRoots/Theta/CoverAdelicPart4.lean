import ArtinPrimitiveRoots.Theta.CoverAdelicPart3

set_option autoImplicit false

open NumberField IsDedekindDomain
open Filter Topology
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F} {A : AddCharData F}

/-- Valuation balls of positive radius are neighborhoods of zero. -/
theorem adelicCoverAux_cover_ball_mem_nhds_zero (v : FinPlace F) (m : ℤ) :
    ball v m ∈ nhds (0 : v.adicCompletion F) := by
  let K := v.adicCompletion F
  let V : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-m))
  have hπv : V π ≠ 0 := by rw [hπ]; exact WithZero.exp_ne_zero
  have hπne : π ≠ 0 := V.ne_zero_iff.mp hπv
  have hγne : V.restrict π ≠ 0 := V.restrict.ne_zero_iff.mpr hπne
  have hopen : IsOpen (ball v m) := by
    have h := Valued.isOpen_closedBall K (Γ₀ := WithZero (Multiplicative ℤ))
      (r := V.restrict π) hγne
    convert h using 1
    ext x
    change V x ≤ WithZero.exp (-m) ↔ V.restrict x ≤ V.restrict π
    rw [V.restrict_le_iff, hπ]
  exact hopen.mem_nhds (by simp [ball])

/-- The small splitting neighborhoods force continuity of the distinguished local maps. -/
theorem adelicCoverAux_finLocalCover_maps_continuous {D : FieldData F} {H : HilbertData F}
    (v : FinPlace F) (L : FinLocalCover D H v) :
    Continuous L.n ∧ Continuous L.nbar ∧ Continuous L.a := by
  let K := v.adicCompletion F
  have root_cont (f : Multiplicative K →* L.L)
      (hf : ∀ m, L.m0 ≤ m → ∀ x ∈ ball v m,
        f (Multiplicative.ofAdd x) ∈ L.Kc m) : Continuous f := by
    apply continuous_of_tendsto_nhds_one f
    intro U hU
    obtain ⟨m, hm, hsub⟩ := L.Kc_nhds U hU
    change f ⁻¹' U ∈ nhds (1 : Multiplicative K)
    have hsmall : ∀ᶠ x : Multiplicative K in nhds 1, x.toAdd ∈ ball v m :=
      continuous_toAdd.continuousAt (adelicCoverAux_cover_ball_mem_nhds_zero v m)
    filter_upwards [hsmall] with x hx
    exact hsub (hf m hm x.toAdd hx)
  have hunitSubtract : Tendsto (fun u : Kˣ => (u : K) - 1)
      (nhds 1) (nhds 0) := by
    have hc : Continuous (fun u : Kˣ => (u : K) - 1) :=
      Units.continuous_val.sub continuous_const
    simpa only [Units.val_one, sub_self] using hc.tendsto (1 : Kˣ)
  have ha1 : Tendsto L.a (nhds (1 : Kˣ)) (nhds (1 : L.L)) := by
    intro U hU
    obtain ⟨m, hm, hsub⟩ := L.Kc_nhds U hU
    change L.a ⁻¹' U ∈ nhds (1 : Kˣ)
    have hsmall := hunitSubtract.eventually (adelicCoverAux_cover_ball_mem_nhds_zero v m)
    filter_upwards [hsmall] with u hu
    exact hsub (L.a_Kc m hm u hu)
  refine ⟨root_cont L.n L.n_Kc, root_cont L.nbar L.nbar_Kc, ?_⟩
  apply continuous_iff_continuousAt.2
  intro u
  change Tendsto L.a (nhds u) (nhds (L.a u))
  let δ : Kˣ → Kˣ := fun x => u⁻¹ * x
  have hδ : Tendsto δ (nhds u) (nhds 1) := by
    have hc : Continuous δ := continuous_const.mul continuous_id
    simpa [δ] using hc.tendsto u
  obtain ⟨m0, _, hpowers⟩ :=
    ArtinPrimitiveRoots.Proofs.th_cover_sol.exists_sixthPowerNeighborhood v
  have hsmall : ∀ᶠ x in nhds u, ((δ x : K) - 1) ∈ ball v (m0 : ℤ) :=
    (hunitSubtract.comp hδ).eventually (adelicCoverAux_cover_ball_mem_nhds_zero v (m0 : ℤ))
  have htranslate : (fun x => L.a u * L.a (δ x)) =ᶠ[nhds u] L.a := by
    filter_upwards [hsmall] with x hx
    have hhilb' : H.hilb v (δ x) u = 1 := H.sixth_power v (δ x) u (hpowers _ hx)
    have hhilb : H.hilb v u (δ x) = 1 := by
      have h := H.skew v u (δ x)
      rwa [hhilb', mul_one] at h
    rw [L.a_mul, hhilb, adelicCoverAux_muThree_cover_one D, map_one, one_mul]
    simp [δ]
  have hcont : Tendsto (fun x => L.a u * L.a (δ x)) (nhds u)
      (nhds (L.a u * 1)) := tendsto_const_nhds.mul (ha1.comp hδ)
  simpa only [mul_one] using hcont.congr' htranslate

/-- A finite tuple of central phases becomes their product in the common center. -/
theorem adelicCoverAux_coverEmbedding_phaseProduct (B : adelicCoverAux_CoverQuotientBase D S H)
    (E : adelicCoverAux_CoverEmbeddingBase B) (x : adelicCoverAux_CoverRP B.family)
    (ζ : FinPlace F → rootsOfUnity 3 ℂ)
    (hζ : (Function.mulSupport ζ).Finite)
    (hx : ∀ v, x (.inl v) = (B.family.loc v).z (ζ v))
    (hxC : ∀ w, x (.inr w) = 1) :
    B.quotient.q x = E.z (∏ᶠ v, ζ v) := by
  classical
  obtain ⟨p, hpNe, hpMax⟩ := Ring.exists_maximal_of_not_isField
    (NumberField.RingOfIntegers.not_isField F)
  let v0 : FinPlace F := ⟨p, hpMax.isPrime, hpNe⟩
  let τ := ∏ᶠ v, ζ v
  let ψ : FinPlace F → rootsOfUnity 3 ℂ := fun v => if v = v0 then τ else 1
  have hψ : (Function.mulSupport ψ).Finite := by
    apply (Set.finite_singleton v0).subset
    intro v hv
    change v = v0
    by_contra hne
    change ψ v ≠ 1 at hv
    exact hv (by simp [ψ, hne])
  have hprodψ : (∏ᶠ v, ψ v) = τ := by
    have h := finprod_eq_single ψ v0 (fun v hv => by simp [ψ, hv])
    simpa [ψ] using h
  have hq : B.quotient.q x = B.quotient.q (E.incl v0 ((B.family.loc v0).z τ)) := by
    apply (B.quotient.q_eq _ _).mpr
    refine ⟨fun v => ζ v / ψ v, Function.HasFiniteMulSupport.div hζ hψ, ?_, ?_, ?_⟩
    · rw [finprod_div_distrib hζ hψ, hprodψ]
      simp [τ]
    · intro v
      rw [hx v]
      by_cases hv : v = v0
      · subst v
        rw [E.incl_compF, ← map_mul]
        simp [ψ]
      · rw [E.incl_compF_other v0 v (Ne.symm hv)]
        simp [ψ, hv]
    · intro w
      rw [hxC w, E.incl_compC]
  calc
    B.quotient.q x = B.quotient.q (E.incl v0 ((B.family.loc v0).z τ)) := hq
    _ = E.z τ := (E.q_incl v0 _).trans (E.emb_z v0 τ)


end ArtinPrimitiveRoots.A1.Theta
