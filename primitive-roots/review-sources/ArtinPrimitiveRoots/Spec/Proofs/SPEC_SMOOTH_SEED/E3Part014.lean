import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part013

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_eisSeed_local_sum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (τ : ℝ → ℝ) (hτ : ArtinPrimitiveRoots.A1.Spec.IsCuspCutoff A τ)
    (hA : 0 < A) (s : ℂ)
    (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) :
    ∃ T : Finset (ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ),
      ∃ U : Set (ArtinPrimitiveRoots.A1.Spec.Coord F), IsOpen U ∧ p ∈ U ∧
        U ⊆ ArtinPrimitiveRoots.A1.Spec.posSet F ∧
        (∀ q, A ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F
          (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F p)) → q ∈ T) ∧
        ∀ x ∈ U,
          ArtinPrimitiveRoots.A1.Spec.eisSeed F Γ σ τ s
              (ArtinPrimitiveRoots.A1.Spec.ptX F x) =
            ∑ q ∈ T, ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
              (ArtinPrimitiveRoots.A1.Spec.ptX F x) q := by
  classical
  obtain ⟨Q, hQ, hQcenter, U, hU, hpU, hUpos, hzero⟩ :=
    seedAux_seedHighCosets_finite Γ σ A hA p hp
  let T := hQ.toFinset
  refine ⟨T, ⟨U, ?_⟩⟩
  have hTcenter : ∀ q, A ≤ ArtinPrimitiveRoots.A1.Spec.normHeight F
      (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ArtinPrimitiveRoots.A1.Spec.ptX F p)) → q ∈ T := by
    intro q hhigh
    have hqQ : q ∈ Q := hQcenter q hhigh
    simpa [T] using hqQ
  have hlocal : ∀ x ∈ U,
      ArtinPrimitiveRoots.A1.Spec.eisSeed F Γ σ τ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) =
        ∑ q ∈ T, ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q := by
    intro x hx
    have hzero' : ∀ q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
        q ∉ T → ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q = 0 := by
      intro q hq
      have hqQ : q ∉ Q := by simpa [T] using hq
      dsimp [ArtinPrimitiveRoots.A1.Spec.seedTerm]
      have hh := hzero x hx q hqQ
      rw [hτ.2.2.1 _ hh]
      simp
    change (∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
        ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) =
      ∑ q ∈ T, ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q
    exact tsum_eq_sum (s := T) hzero'
  exact ⟨hU, ⟨hpU, ⟨hUpos, ⟨hTcenter, hlocal⟩⟩⟩⟩

theorem seedAux_eisSeed_isSmooth
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ)
    (hτ : ArtinPrimitiveRoots.A1.Spec.IsCuspCutoff A τ) (s : ℂ) :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (ArtinPrimitiveRoots.A1.Spec.eisSeed F Γ σ τ s) := by
  change ContDiffOn ℝ ∞
    (fun p => ArtinPrimitiveRoots.A1.Spec.eisSeed F Γ σ τ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F p)) (ArtinPrimitiveRoots.A1.Spec.posSet F)
  intro p hp
  obtain ⟨T, hT⟩ := seedAux_eisSeed_local_sum Γ σ A τ hτ hA s p hp
  obtain ⟨U, hconj⟩ := hT
  rcases hconj with ⟨hU, hconj⟩
  rcases hconj with ⟨hpU, hconj⟩
  rcases hconj with ⟨hUpos, hconj⟩
  rcases hconj with ⟨_, hlocal⟩
  have hterm (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
      ContDiffAt ℝ ∞ (fun x => ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) p := by
    have h := seedAux_seedTerm_smooth_action Γ σ 1 τ hτ.1 s q
    change ContDiffOn ℝ ∞
      (fun x => ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
        (1 • ArtinPrimitiveRoots.A1.Spec.ptX F x) q)
      (ArtinPrimitiveRoots.A1.Spec.posSet F) at h
    have h' : ContDiffOn ℝ ∞
        (fun x => ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q)
        (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
      simpa using h
    exact (h' p hp).contDiffAt
      (ArtinPrimitiveRoots.Proofs.spec_seed_p.seedAux_posSet_isOpen.mem_nhds hp)
  have hsum : ContDiffAt ℝ ∞
      (fun x => ∑ q ∈ T, ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) p := by
    apply ContDiffAt.sum
    intro q hq
    exact hterm q
  have hEq : (fun x => ArtinPrimitiveRoots.A1.Spec.eisSeed F Γ σ τ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F x)) =ᶠ[𝓝 p]
      (fun x => ∑ q ∈ T, ArtinPrimitiveRoots.A1.Spec.seedTerm F Γ σ τ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    exact hlocal x hx
  exact hsum.congr_of_eventuallyEq hEq |>.contDiffWithinAt

open ArtinPrimitiveRoots.A1.Spec
open Submodule

lemma seedAux_seed_cusp_height_rightRel (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (γ γ' : Γ)
    (h : QuotientGroup.rightRel (cuspStab F Γ σ) γ γ') (z : X F) :
    normHeight F (σ⁻¹ • ((γ' : Γ) • z)) =
      normHeight F (σ⁻¹ • ((γ : Γ) • z)) := by
  have hstab : γ' * γ⁻¹ ∈ cuspStab F Γ σ := QuotientGroup.rightRel_apply.mp h
  have htri := hstab
  simp only [cuspStab, Subgroup.mem_comap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at htri
  let δ : Γ := γ' * γ⁻¹
  have hγ' : (γ' : Γ) • z = toSLF F ((γ' : Γ) : SL(2,𝓞 F)) • z := rfl
  have hγ : (γ : Γ) • z = toSLF F ((γ : Γ) : SL(2,𝓞 F)) • z := rfl
  have hgroup : γ' = δ * γ := by
    dsimp [δ]
    group
  have hcoerce : ((δ * γ : Γ) : SL(2,𝓞 F)) =
      (δ : SL(2,𝓞 F)) * (γ : SL(2,𝓞 F)) := rfl
  have hoperator :
      σ⁻¹ * toSLF F ((γ' : Γ) : SL(2,𝓞 F)) =
        (σ⁻¹ * toSLF F (δ : SL(2,𝓞 F)) * σ) *
          (σ⁻¹ * toSLF F ((γ : Γ) : SL(2,𝓞 F))) := by
    calc
      σ⁻¹ * toSLF F ((γ' : Γ) : SL(2,𝓞 F)) =
          σ⁻¹ * toSLF F ((δ * γ : Γ) : SL(2,𝓞 F)) :=
        congrArg (fun x : Γ => σ⁻¹ * toSLF F (x : SL(2,𝓞 F))) hgroup
      _ = σ⁻¹ * toSLF F ((δ : SL(2,𝓞 F)) * (γ : SL(2,𝓞 F))) := by rw [hcoerce]
      _ = σ⁻¹ * (toSLF F (δ : SL(2,𝓞 F)) *
          toSLF F ((γ : Γ) : SL(2,𝓞 F))) := by rw [map_mul]
      _ = (σ⁻¹ * toSLF F (δ : SL(2,𝓞 F)) * σ) *
          (σ⁻¹ * toSLF F ((γ : Γ) : SL(2,𝓞 F))) := by group
  have hmove :
      σ⁻¹ • ((γ' : Γ) • z) =
        (σ⁻¹ * toSLF F ((γ' * γ⁻¹ : Γ) : SL(2,𝓞 F)) * σ) •
          (σ⁻¹ • ((γ : Γ) • z)) := by
    rw [hγ', hγ]
    simp only [smul_smul]
    exact congrArg (fun g : SL(2,F) => g • z) hoperator
  rw [hmove]
  exact (G2_x_action (F := F)).2.2.1 ((δ : Γ) : SL(2,𝓞 F)) σ htri |>.2 _

lemma seedAux_seed_rightRel_mul_right (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (δ : Γ) {x y : Γ} (h : QuotientGroup.rightRel (cuspStab F Γ σ) x y) :
    QuotientGroup.rightRel (cuspStab F Γ σ) (x * δ) (y * δ) := by
  apply QuotientGroup.rightRel_apply.mpr
  have h' := QuotientGroup.rightRel_apply.mp h
  simpa [_root_.mul_inv_rev, mul_assoc] using h'

def seedAux_seed_rightMulEquiv (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (δ : Γ) :
    CuspCosets F Γ σ ≃ CuspCosets F Γ σ where
  toFun := Quotient.map (fun x : Γ => x * δ)
    (fun {_ _} h => seedAux_seed_rightRel_mul_right Γ σ δ h)
  invFun := Quotient.map (fun x : Γ => x * δ⁻¹)
    (fun {_ _} h => seedAux_seed_rightRel_mul_right Γ σ δ⁻¹ h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [mul_assoc]
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [mul_assoc]

theorem seedAux_eisSeed_isGammaInvariant
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (τ : ℝ → ℝ) (s : ℂ) :
    IsGammaInvariant F Γ (eisSeed F Γ σ τ s) := by
  intro γ hγ z
  let δ : Γ := ⟨γ, hγ⟩
  let e : CuspCosets F Γ σ ≃ CuspCosets F Γ σ := seedAux_seed_rightMulEquiv Γ σ δ
  have hmap (q : CuspCosets F Γ σ) :
      e q = Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ))
        ((q.out : Γ) * δ) := by
    calc
      e q = e (Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) q.out) :=
        congrArg e (Quotient.out_eq q).symm
      _ = Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) (q.out * δ) := by
        change Quotient.map (fun x : Γ => x * δ)
          (fun {_ _} h => seedAux_seed_rightRel_mul_right Γ σ δ h)
          (Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) q.out) = _
        rw [Quotient.map_mk]
  have hrepRel (q : CuspCosets F Γ σ) :
      QuotientGroup.rightRel (cuspStab F Γ σ) (e q).out ((q.out : Γ) * δ) := by
    have hout : (e q).out =
        (Quotient.mk (QuotientGroup.rightRel (cuspStab F Γ σ)) ((q.out : Γ) * δ)).out :=
      congrArg Quotient.out (hmap q)
    rw [hout]
    exact Quotient.mk_out ((q.out : Γ) * δ)
  have hterm (q : CuspCosets F Γ σ) :
      seedTerm F Γ σ τ s (δ • z) q = seedTerm F Γ σ τ s z (e q) := by
    have hheight :
        normHeight F (σ⁻¹ • ((q.out : Γ) • (δ • z))) =
          normHeight F (σ⁻¹ • ((e q).out • z)) := by
      calc
        normHeight F (σ⁻¹ • ((q.out : Γ) • (δ • z))) =
            normHeight F (σ⁻¹ • (((q.out : Γ) * δ) • z)) := by
              congr 2
              exact smul_smul (q.out : Γ) δ z
        _ = normHeight F (σ⁻¹ • ((e q).out • z)) :=
          seedAux_seed_cusp_height_rightRel Γ σ (e q).out ((q.out : Γ) * δ) (hrepRel q) z
    dsimp [seedTerm]
    exact congrArg (fun t : ℝ => (τ t : ℂ) * (t : ℂ) ^ (1 + 2 * s)) hheight
  unfold eisSeed
  calc
    (∑' q : CuspCosets F Γ σ, seedTerm F Γ σ τ s (δ • z) q) =
        ∑' q : CuspCosets F Γ σ, seedTerm F Γ σ τ s z (e q) := tsum_congr hterm
    _ = ∑' q : CuspCosets F Γ σ, seedTerm F Γ σ τ s z q :=
      e.tsum_eq (fun q => seedTerm F Γ σ τ s z q)



end ArtinPrimitiveRoots.Proofs.spec_seed_p
