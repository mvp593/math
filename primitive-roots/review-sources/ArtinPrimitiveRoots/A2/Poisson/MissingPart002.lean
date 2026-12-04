import ArtinPrimitiveRoots.A2.Poisson.MissingPart001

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
theorem poissonAux_po_W1_isQSWeight (W : PoissonWeights (S := S)) :
    ArtinPrimitiveRoots.A2.IsQSWeight W.W1 ∧ W.W1 0 = 0 := by
  let K : Set ℝ := tsupport W.W1
  have hKcompact : IsCompact K := W.W1_compact
  have hKnonempty : K.Nonempty := by
    obtain ⟨t, ht⟩ := W.W1_nonzero
    exact ⟨t, subset_closure (Function.mem_support.mpr ht)⟩
  obtain ⟨tM, htM, hmax⟩ := hKcompact.exists_isMaxOn hKnonempty continuous_abs.continuousOn
  let B : ℝ := |tM| + 1
  have htail : ∀ t : ℝ, B ≤ t → W.W1 t = 0 := by
    intro t ht
    have htK : t ∉ K := by
      intro htk
      have habs : |t| ≤ |tM| := hmax htk
      have htpos : 0 ≤ t := by
        dsimp [B] at ht
        linarith [abs_nonneg tM]
      rw [abs_of_nonneg htpos] at habs
      dsimp [B] at ht
      linarith
    by_contra hne
    have htmem : t ∈ K := subset_closure (Function.mem_support.mpr hne)
    exact htK htmem
  have hzero : W.W1 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ K := subset_closure (Function.mem_support.mpr hne)
    have hpos := W.W1_positive_support hmem
    simpa using hpos
  have hzeroNotK : (0 : ℝ) ∉ K := by
    intro h
    have hpos := W.W1_positive_support h
    simpa using hpos
  have hopen : IsOpen Kᶜ := (isClosed_tsupport W.W1).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzeroNotK)
  have hnear : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), W.W1 t = 0 := by
    intro t ht
    have htball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by linarith [hδ])
    have htNotK : t ∉ K := by
      intro htk
      exact (hball htball) htk
    by_contra hne
    have htmem : t ∈ K := subset_closure (Function.mem_support.mpr hne)
    exact htNotK htmem
  constructor
  · refine ⟨W.W1_smooth, ⟨B, htail⟩, ⟨δ / 2, by linarith, ?_⟩⟩
    intro t ht
    rw [hnear t ht, hzero]
  · exact hzero

theorem poissonAux_po_weightW1hat_eq_mellin (W : PoissonWeights (S := S)) (s : ℂ) :
    weightW1hat W s = mellin W.W1 s := by
  unfold weightW1hat
  rw [mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [smul_eq_mul]
  rw [Complex.cpow_sub s 1 htne, Complex.cpow_one]
  ring

theorem poissonAux_po_weightW1hat_differentiable (W : PoissonWeights (S := S)) :
    Differentiable ℂ (weightW1hat W) := by
  have hEq : weightW1hat W = mellin W.W1 := by
    funext s
    exact poissonAux_po_weightW1hat_eq_mellin W s
  rw [hEq]
  intro s
  obtain ⟨hQS, hzero⟩ := poissonAux_po_W1_isQSWeight W
  rcases hQS with ⟨hsm, ⟨B, htail⟩, ⟨δ, hδ, hnear⟩⟩
  let a : ℝ := s.re + 1
  let b : ℝ := s.re - 1
  have hloc : LocallyIntegrableOn W.W1 (Set.Ioi (0 : ℝ)) :=
    hsm.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : W.W1 =O[atTop] (fun x : ℝ => x ^ (-a)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (max B 1)] with x hx
    have hxB : B ≤ x := (le_max_left B 1).trans hx
    rw [htail x hxB]
    simp
  have hbot : W.W1 =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hxEq := hnear x ⟨le_of_lt hx.1, hx.2.le⟩
    rw [hxEq, hzero]
    simp
  exact mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by dsimp [a]; linarith) hbot (by dsimp [b]; linarith)

theorem poissonAux_po_weightW1hat_verticalDecay (W : PoissonWeights (S := S))
    (l r A0 : ℝ) (hlr : l ≤ r) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
      ‖weightW1hat W (σ + τ * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-A0) := by
  classical
  obtain ⟨hQS, hzero⟩ := poissonAux_po_W1_isQSWeight W
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * A0)
  let N : ℕ := n
  have hN2 : 2 * A0 < (N : ℝ) := by exact_mod_cast hn
  have hlarge : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ σ ∈ Set.Icc l r, ∀ τ : ℝ,
      2 * Real.pi ≤ |τ| →
      ‖mellin W.W1 ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C0 / |τ| ^ N := by
    po_w1_qs_uniform_decay
  rcases hlarge with ⟨C0, hC0, hlarge⟩
  let Kstrip : Set (ℝ × ℝ) := Set.Icc l r ×ˢ Set.Icc (-(2 * Real.pi)) (2 * Real.pi)
  have hKstrip : IsCompact Kstrip := isCompact_Icc.prod isCompact_Icc
  have hKne : Kstrip.Nonempty := by
    refine ⟨(l, 0), ?_⟩
    simp [Kstrip, hlr, Real.pi_pos.le]
  let fstrip : ℝ × ℝ → ℝ := fun p => ‖weightW1hat W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖
  have hfstrip : ContinuousOn fstrip Kstrip := by
    have hmap : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      fun_prop
    exact (((poissonAux_po_weightW1hat_differentiable W).continuous).norm.comp hmap).continuousOn
  obtain ⟨pmax, hpmax, hmax⟩ := hKstrip.exists_isMaxOn hKne hfstrip
  let Csmall : ℝ := max (fstrip pmax) 0
  have hCsmall : 0 ≤ Csmall := le_max_right _ _
  have hsmall : ∀ σ τ : ℝ, l ≤ σ → σ ≤ r → |τ| ≤ 2 * Real.pi →
      ‖weightW1hat W ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ Csmall := by
    intro σ τ hσl hσr hτ
    have hp : (σ, τ) ∈ Kstrip := by
      simp only [Kstrip, Set.mem_prod, Set.mem_Icc]
      constructor
      · exact ⟨hσl, hσr⟩
      · have habs := abs_le.mp hτ
        exact ⟨by linarith, habs.2⟩
    have h := hmax hp
    dsimp [fstrip, Csmall] at h ⊢
    exact h.trans (le_max_left _ _)
  let C : ℝ := (C0 + Csmall + 1) * (1 + 2 * Real.pi) ^ A0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro σ τ hσl hσr
  have hsEq : ((σ : ℂ) + (τ : ℂ) * Complex.I) = σ + τ * Complex.I := by simp
  by_cases hτ : |τ| ≤ 2 * Real.pi
  · have hbase := hsmall σ τ hσl hσr hτ
    have hdec : 0 < (1 + |τ|) ^ (-A0) := Real.rpow_pos_of_pos (by positivity) _
    have hle : (1 + |τ|) ^ (-A0) ≥ (1 + 2 * Real.pi) ^ (-A0) := by
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by linarith)
    have hscale : Csmall ≤ C * (1 + 2 * Real.pi) ^ (-A0) := by
      let a : ℝ := 1 + 2 * Real.pi
      let x : ℝ := C0 + Csmall + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have hpow : a ^ A0 * a ^ (-A0) = 1 := by
        rw [← Real.rpow_add ha]
        simp
      have hcore : Csmall ≤ (x * a ^ A0 + 1) * a ^ (-A0) := by
        calc
          Csmall ≤ x := by dsimp [x]; linarith [hC0]
          _ ≤ x + a ^ (-A0) := le_add_of_nonneg_right
            (Real.rpow_nonneg ha.le _)
          _ = (x * a ^ A0 + 1) * a ^ (-A0) := by
            rw [add_mul, mul_assoc, hpow]
            simp
      simpa [C, a, x] using hcore
    exact hbase.trans (hscale.trans
      (mul_le_mul_of_nonneg_left hle hC.le))
  · have hτlarge : 2 * Real.pi ≤ |τ| := le_of_not_ge hτ
    have hlarge' := hlarge σ ⟨hσl, hσr⟩ τ hτlarge
    have hτone : 1 ≤ |τ| := by nlinarith [Real.pi_gt_three]
    have hpow : |τ| ^ (-N : ℝ) ≤ (1 + |τ|) ^ (-A0) := by
      have hbase : 1 + |τ| ≤ |τ| ^ 2 := by
        nlinarith [Real.pi_gt_three, sq_nonneg (|τ| - 2)]
      have hposPow : (1 + |τ|) ^ A0 ≤ |τ| ^ (2 * A0) :=
        by
          have h := Real.rpow_le_rpow (by positivity) hbase hA0.le
          simpa only [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg τ), Nat.cast_ofNat] using h
      have hpowN : |τ| ^ (2 * A0) ≤ |τ| ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hτone (by linarith [hN2])
      rw [Real.rpow_neg (by positivity) (N : ℝ),
        Real.rpow_neg (by positivity) A0]
      simpa only [one_div] using one_div_le_one_div_of_le
        (Real.rpow_pos_of_pos (by positivity) A0) (hposPow.trans hpowN)
    have hlarge'' : ‖mellin W.W1
        ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C0 * (1 + |τ|) ^ (-A0) := by
      calc
        _ ≤ C0 * |τ| ^ (-N : ℝ) := by
          calc
            _ ≤ C0 / |τ| ^ N := hlarge'
            _ = C0 * |τ| ^ (-N : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast,
                ← Real.rpow_neg (by positivity : 0 ≤ |τ|)]
        _ ≤ C0 * (1 + |τ|) ^ (-A0) := mul_le_mul_of_nonneg_left hpow hC0
    rw [poissonAux_po_weightW1hat_eq_mellin W (σ + τ * Complex.I)]
    have hC0C : C0 ≤ C := by
      have hp : 1 ≤ (1 + 2 * Real.pi) ^ A0 :=
        Real.one_le_rpow (by linarith [Real.pi_pos]) hA0.le
      have hx : 0 ≤ C0 + Csmall + 1 := by positivity
      calc
        C0 ≤ C0 + Csmall + 1 := by linarith
        _ ≤ (C0 + Csmall + 1) * (1 + 2 * Real.pi) ^ A0 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hx
        _ ≤ C := by dsimp [C]; linarith
    have hcoef := mul_le_mul_of_nonneg_right hC0C
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |τ|) (-A0))
    simpa [hsEq] using hlarge''.trans hcoef


end Poisson

end ArtinPrimitiveRoots.A2
