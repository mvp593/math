import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part014

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_eisSeedDefect_isGammaInvariant
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (τ : ℝ → ℝ) (s : ℂ)
    (hsm : IsSmoothX F (eisSeed F Γ σ τ s))
    (hinv : IsGammaInvariant F Γ (eisSeed F Γ σ τ s)) :
    IsGammaInvariant F Γ (eisSeedDefect F Γ σ τ s) := by
  intro γ hγ z
  let g : InfinitePlace F → SL(2,ℂ) := toInf F (toSLF F γ)
  have hAct (x : X F) : actAtPlaces F g x = (γ : SL(2,𝓞 F)) • x := by
    funext w
    rfl
  have hLap (w : InfinitePlace F) :
      partialLap F w (eisSeed F Γ σ τ s) ((γ : SL(2,𝓞 F)) • z) =
        partialLap F w (eisSeed F Γ σ τ s) z := by
    have hcomm := g5PartialLap_action_pointwise g
      (eisSeed F Γ σ τ s) hsm w z
    have hfun : (fun x => eisSeed F Γ σ τ s (actAtPlaces F g x)) =
        eisSeed F Γ σ τ s := by
      funext x
      rw [hAct, hinv γ hγ x]
    calc
      _ = partialLap F w (eisSeed F Γ σ τ s) (actAtPlaces F g z) := by
        rw [hAct]
      _ = partialLap F w (fun x => eisSeed F Γ σ τ s (actAtPlaces F g x)) z := hcomm.symm
      _ = partialLap F w (eisSeed F Γ σ τ s) z := by rw [hfun]
  have htotal : totalLap F (eisSeed F Γ σ τ s)
      ((γ : SL(2,𝓞 F)) • z) = totalLap F (eisSeed F Γ σ τ s) z := by
    unfold totalLap
    apply Finset.sum_congr rfl
    intro w hw
    exact hLap w
  simp [eisSeedDefect, htotal, hinv γ hγ z]

def seedAux_seedProfile (τ : ℝ → ℝ) (a : ℂ) (δ t : ℝ) : ℂ :=
  (τ t : ℂ) * seedAux_complexPowerProfile a δ t

theorem seedAux_seedProfile_contDiff (τ : ℝ → ℝ) (a : ℂ) (δ : ℝ)
    (hτ : ContDiff ℝ ∞ τ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (seedAux_seedProfile τ a δ) := by
  have hτc : ContDiff ℝ ∞ (fun t : ℝ => (τ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hτ
  exact hτc.mul (seedAux_complexPowerProfile_smooth a δ hδ)

theorem seedAux_complexPowerProfile_deriv_all (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) (ht : δ < t) :
    deriv (seedAux_complexPowerProfile a δ) t = a * (t : ℂ) ^ (a - 1) := by
  by_cases ha : a = 0
  · subst a
    have heq : seedAux_complexPowerProfile 0 δ =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℂ) := by
      filter_upwards [seedAux_complexPowerProfile_eq_eventually_cpow 0 δ hδ t ht] with y hy
      simp [hy]
    rw [heq.deriv_eq]
    simp
  · exact seedAux_complexPowerProfile_deriv a δ hδ t ht ha

theorem seedAux_complexPowerProfile_deriv2_all (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) (ht : δ < t) :
    deriv (deriv (seedAux_complexPowerProfile a δ)) t =
      a * (a - 1) * (t : ℂ) ^ (a - 2) := by
  by_cases ha0 : a = 0
  · subst a
    have heq : seedAux_complexPowerProfile 0 δ =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℂ) := by
      filter_upwards [seedAux_complexPowerProfile_eq_eventually_cpow 0 δ hδ t ht] with y hy
      simp [hy]
    have heq' := heq.deriv
    rw [heq'.deriv_eq]
    simp
  · by_cases ha1 : a = 1
    · subst a
      have heq : seedAux_complexPowerProfile 1 δ =ᶠ[𝓝 t] fun y : ℝ => (y : ℂ) := by
        filter_upwards [seedAux_complexPowerProfile_eq_eventually_cpow 1 δ hδ t ht] with y hy
        simp [hy]
      have heq' : deriv (seedAux_complexPowerProfile 1 δ) =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
        rw [seedAux_complexPowerProfile_deriv_all 1 δ hδ y hy]
        simp
      rw [heq'.deriv_eq]
      simp
    · have ha1' : a - 1 ≠ 0 := by
        intro h
        have h' : a = 1 := by
          have hh := congrArg (fun x : ℂ => x + 1) h
          simpa using hh
        exact ha1 h'
      exact seedAux_complexPowerProfile_deriv2 a δ hδ t ht ha0 ha1'

theorem seedAux_seedProfile_derivatives (τ : ℝ → ℝ) (a : ℂ) (δ : ℝ)
    (hτ : ContDiff ℝ ∞ τ) (hδ : 0 < δ) (t : ℝ) (ht : δ < t) :
    deriv (seedAux_seedProfile τ a δ) t =
        deriv (fun y : ℝ => (τ y : ℂ)) t * (t : ℂ) ^ a +
          (τ t : ℂ) * (a * (t : ℂ) ^ (a - 1)) ∧
    deriv (deriv (seedAux_seedProfile τ a δ)) t =
        deriv (deriv (fun y : ℝ => (τ y : ℂ))) t * (t : ℂ) ^ a +
          2 * deriv (fun y : ℝ => (τ y : ℂ)) t * (a * (t : ℂ) ^ (a - 1)) +
          (τ t : ℂ) * (a * (a - 1) * (t : ℂ) ^ (a - 2)) := by
  let τc : ℝ → ℂ := fun y => (τ y : ℂ)
  let P : ℝ → ℂ := seedAux_complexPowerProfile a δ
  have hτc : ContDiff ℝ ∞ τc := by
    exact Complex.ofRealCLM.contDiff.comp hτ
  have hP : ContDiff ℝ ∞ P := seedAux_complexPowerProfile_smooth a δ hδ
  have hτc' : ContDiff ℝ ∞ (deriv τc) := hτc.deriv'
  have hP' : ContDiff ℝ ∞ (deriv P) := hP.deriv'
  have hfirst : deriv (seedAux_seedProfile τ a δ) = fun y => deriv τc y * P y + τc y * deriv P y := by
    funext y
    dsimp [seedAux_seedProfile, τc, P]
    exact deriv_mul (hτc.differentiable (by simp) y) (hP.differentiable (by simp) y)
  have hsecond : deriv (deriv (seedAux_seedProfile τ a δ)) = fun y =>
      deriv (deriv τc) y * P y + deriv τc y * deriv P y +
        (deriv τc y * deriv P y + τc y * deriv (deriv P) y) := by
    rw [hfirst]
    funext y
    have hleft : DifferentiableAt ℝ (fun v => deriv τc v * P v) y :=
      (hτc'.differentiable (by simp) y).mul (hP.differentiable (by simp) y)
    have hright : DifferentiableAt ℝ (fun v => τc v * deriv P v) y :=
      (hτc.differentiable (by simp) y).mul (hP'.differentiable (by simp) y)
    change deriv (fun v => deriv τc v * P v + τc v * deriv P v) y = _
    rw [deriv_fun_add hleft hright,
      deriv_fun_mul (hτc'.differentiable (by simp) y) (hP.differentiable (by simp) y),
      deriv_fun_mul (hτc.differentiable (by simp) y) (hP'.differentiable (by simp) y)]
  constructor
  · rw [hfirst]
    dsimp [τc, P]
    rw [seedAux_complexPowerProfile_eq_cpow a δ hδ t (le_of_lt ht),
      seedAux_complexPowerProfile_deriv_all a δ hδ t ht]
  · rw [hsecond]
    dsimp [τc, P]
    rw [seedAux_complexPowerProfile_eq_cpow a δ hδ t (le_of_lt ht),
      seedAux_complexPowerProfile_deriv_all a δ hδ t ht,
      seedAux_complexPowerProfile_deriv2_all a δ hδ t ht]
    ring

theorem seedAux_seedTerm_partialLap_action
    (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ ∞ τ) (s : ℂ)
    (q : CuspCosets F Γ σ) (z : X F) (w : InfinitePlace F) :
    let b : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
    let a : ℂ := 1 + 2 * s
    let N : ℝ := normHeight F (b • z)
    let δ : ℝ := N / 2
    let ψ : ℝ → ℂ := seedAux_seedProfile τ a δ
    partialLap F w (fun x => seedTerm F Γ σ τ s x q) z =
      ((N : ℝ) : ℂ) * deriv ψ N - ((N : ℝ) : ℂ) ^ 2 * deriv (deriv ψ) N := by
  let b : SL(2,F) := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))
  let a : ℂ := 1 + 2 * s
  let N : ℝ := normHeight F (b • z)
  let δ : ℝ := N / 2
  let ψ : ℝ → ℂ := seedAux_seedProfile τ a δ
  have hN : 0 < N := by
    dsimp [N]
    exact seedAux_seedNormHeight_pos _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ < N := by dsimp [δ]; linarith
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro v
    change 0 < height (z v)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z v)
  have hpt : ptX F p = z := by
    rcases G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
    exact hpt z
  have hbAct (x : X F) :
      b • x = σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • x) := by
    calc
      b • x = (σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F))) • x := rfl
      _ = σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • x) := by
        rw [mul_smul]
        rfl
  let H : Coord F → ℝ := fun p' => normHeight F (b • ptX F p')
  have hH : ContDiffOn ℝ ∞ H (posSet F) := seedAux_seedHeight_action_smooth b
  have hHp : H p = N := by
    dsimp [H, N]
    rw [hpt]
  have hHcont : ContinuousAt H p :=
    hH.continuousOn.continuousAt (seedAux_posSet_isOpen.mem_nhds hp)
  have hHabove : ∀ᶠ p' in 𝓝 p, δ < H p' := by
    exact hHcont.eventually (isOpen_Ioi.mem_nhds (hHp ▸ hδN))
  have hcoordEq :
      (fun p' => seedTerm F Γ σ τ s (ptX F p') q) =ᶠ[𝓝 p]
        (fun p' => ψ (H p')) := by
    filter_upwards [hHabove] with p' hp'
    have hheight : normHeight F
        (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p')) = H p' := by
      dsimp [H]
      rw [← hbAct]
    dsimp [seedTerm, ψ, seedAux_seedProfile]
    calc
      (τ (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p'))) : ℂ) *
          (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p')) : ℂ) ^ a =
        (τ (H p') : ℂ) * (H p' : ℂ) ^ a := congrArg
          (fun t : ℝ => (τ t : ℂ) * (t : ℂ) ^ a) hheight
      _ = (τ (H p') : ℂ) * seedAux_complexPowerProfile a δ (H p') := by
        rw [seedAux_complexPowerProfile_eq_cpow a δ hδ (H p') (le_of_lt hp')]
  have hprofile : ContDiffOn ℝ ∞ (fun p' => ψ (H p')) (posSet F) :=
    (seedAux_seedProfile_contDiff τ a δ hτ hδ).comp_contDiffOn hH
  have hpartial := seedAux_partialLap_from_chart
    (fun x => seedTerm F Γ σ τ s x q) (fun p' => ψ (H p')) p hp w hcoordEq
  have hother := seedAux_partialLap_from_chart
    (fun x => ψ (normHeight F (b • x))) (fun p' => ψ (H p')) p hp w
    (Filter.Eventually.of_forall fun _ => rfl)
  have hbase : IsSmoothX F (fun x => ψ (normHeight F x)) := by
    change ContDiffOn ℝ ∞
      (fun p' => ψ (normHeight F (ptX F p'))) (posSet F)
    exact (seedAux_seedProfile_contDiff τ a δ hτ hδ).comp_contDiffOn seedAux_normHeight_real_smooth
  have hAct (x : X F) : actAtPlaces F (toInf F b) x = b • x := by
    funext v
    rfl
  have hcov := g5PartialLap_action_pointwise (toInf F b)
    (fun x => ψ (normHeight F x)) hbase w z
  have hcov' : partialLap F w (fun x => ψ (normHeight F (b • x))) z =
      partialLap F w (fun x => ψ (normHeight F x)) (b • z) := by
    simpa only [hAct] using hcov
  have hrad := seedAux_partialLap_normHeight_complexProfile_at ψ
    (seedAux_seedProfile_contDiff τ a δ hτ hδ) (b • z) w
  calc
    partialLap F w (fun x => seedTerm F Γ σ τ s x q) z =
        partialLap F w (fun x => seedTerm F Γ σ τ s x q) (ptX F p) := by rw [hpt]
    _ = seedAux_coordinateLap (fun p' => ψ (H p')) p w := hpartial
    _ = partialLap F w (fun x => ψ (normHeight F (b • x))) (ptX F p) := hother.symm
    _ = partialLap F w (fun x => ψ (normHeight F (b • x))) z := by rw [hpt]
    _ = partialLap F w (fun x => ψ (normHeight F x)) (b • z) := hcov'
    _ = ((N : ℝ) : ℂ) * deriv ψ N - ((N : ℝ) : ℂ) ^ 2 * deriv (deriv ψ) N := by
      simpa [ψ, N] using hrad



end ArtinPrimitiveRoots.Proofs.spec_seed_p
