import ArtinPrimitiveRoots.A2.Poisson.MissingMellinMajorant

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
variable (HC : EulerCorrection R η U)
variable (HA : HeckeAnalysis F)
theorem poissonAux_po_mellin_triple_integrable (hdecay : WeightDecay R sd W)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (fun t : ℝ × ℝ × ℝ =>
      mellinWeight R sd W X Y Z (4 + t.1 * Complex.I)
        (4 + t.2.1 * Complex.I) (2 + t.2.2 * Complex.I) *
        ∑' u : U.U, (U.q u : ℂ) ^ (-(2 + t.2.2 * Complex.I)) *
          calF R η U u (4 + t.1 * Complex.I) (4 + t.2.1 * Complex.I)
            (2 + t.2.2 * Complex.I)) volume := by
  classical
  let ξ : ℝ × ℝ × ℝ → ℂ := fun t => 4 + t.1 * Complex.I
  let w : ℝ × ℝ × ℝ → ℂ := fun t => 4 + t.2.1 * Complex.I
  let z : ℝ × ℝ × ℝ → ℂ := fun t => 2 + t.2.2 * Complex.I
  rcases hdecay with ⟨hDM, hDW, hMDecay, hWDecay, _⟩
  obtain ⟨CM, hCM, hMbound⟩ := hMDecay 2 2 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨CW, hCW, hWbound⟩ := hWDecay 4 4 2 le_rfl (by norm_num)
  let B : ℝ :=
    (∑' p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal,
      qI p.1.1 ^ (-3 : ℝ) * qI p.2.1.1 ^ (-10 : ℝ) *
        qI p.2.2.1.1 ^ (-3 : ℝ) * qI p.2.2.2.1 ^ (-12 : ℝ)) *
      ∑' u : U.U, U.q u ^ (-2 : ℝ)
  have hB0 : 0 ≤ B := by
    apply mul_nonneg
    · apply tsum_nonneg
      intro p
      have hC : 0 ≤ qI p.1.1 ^ (-3 : ℝ) :=
        Real.rpow_nonneg (poissonAux_po_ideal_norm_pos p.1.1 p.1.2.1.1).le _
      have hN : 0 ≤ qI p.2.1.1 ^ (-10 : ℝ) :=
        Real.rpow_nonneg (poissonAux_po_ideal_norm_pos p.2.1.1 p.2.1.2.1).le _
      have hS : 0 ≤ qI p.2.2.1.1 ^ (-3 : ℝ) :=
        Real.rpow_nonneg (poissonAux_po_ideal_norm_pos p.2.2.1.1 p.2.2.1.2.1).le _
      have hR : 0 ≤ qI p.2.2.2.1 ^ (-12 : ℝ) :=
        Real.rpow_nonneg (poissonAux_po_ideal_norm_pos p.2.2.2.1 p.2.2.2.2.1).le _
      exact mul_nonneg (mul_nonneg (mul_nonneg hC hN) hS) hR
    · apply tsum_nonneg
      intro u
      exact Real.rpow_nonneg (U.q_pos u).le _
  have hξre (t : ℝ × ℝ × ℝ) : (ξ t).re = 4 := by simp [ξ]
  have hwre (t : ℝ × ℝ × ℝ) : (w t).re = 4 := by simp [w]
  have hzre (t : ℝ × ℝ × ℝ) : (z t).re = 2 := by simp [z]
  have hMline : Continuous (fun t : ℝ × ℝ × ℝ => weightM R sd W (z t)) := by
    apply continuousOn_univ.mp
    apply hDM.continuousOn.comp
    · fun_prop
    · intro t ht
      simp [z]
  have hWline : Continuous (fun t : ℝ × ℝ × ℝ => weightW1hat W (w t)) := by
    exact hDW.continuous.comp (by fun_prop)
  letI : Countable (Ideal (𝓞 F)) := poissonAux_po_ideal_countable
  letI : Countable S.ExtIdeal :=
    Function.Injective.countable (f := fun I : S.ExtIdeal => I.1)
      Subtype.val_injective
  letI : Countable S.SqfExtIdeal :=
    Function.Injective.countable (f := fun I : S.SqfExtIdeal => I.1)
      Subtype.val_injective
  have hWeightMeas : Measurable (fun t : ℝ × ℝ × ℝ =>
      mellinWeight R sd W X Y Z (ξ t) (w t) (z t)) := by
    have hXpart : Measurable (fun t : ℝ × ℝ × ℝ => (X : ℂ) ^ ((1 / 2 : ℂ) - z t)) := by
      fun_prop (disch := positivity)
    have hZpart : Measurable (fun t : ℝ × ℝ × ℝ => (Z : ℂ) ^ (ξ t + z t - 1)) := by
      fun_prop (disch := positivity)
    have hYpart : Measurable (fun t : ℝ × ℝ × ℝ => (Y : ℂ) ^ (w t - 1)) := by
      fun_prop (disch := positivity)
    have hExppart : Measurable (fun t : ℝ × ℝ × ℝ =>
        Complex.exp ((ξ t + z t - 1) ^ 2)) := by fun_prop
    unfold mellinWeight
    exact (((((hXpart.mul hZpart).mul hYpart).mul hExppart).mul hMline.measurable).mul
      hWline.measurable)
  letI : Countable (Ideal (𝓞 F)) := poissonAux_po_ideal_countable
  letI : Countable (S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal) := inferInstance
  letI : Countable U.U := poissonAux_po_frequency_type_countable η U
  have hcalFTermMeas (u : U.U) (p : S.SqfExtIdeal × S.ExtIdeal × S.ExtIdeal × S.ExtIdeal) :
      Measurable (fun t : ℝ × ℝ × ℝ => calFTerm R η U u (ξ t) (w t) (z t) p) := by
    dsimp [calFTerm]
    fun_prop (disch := positivity)
  have hcalFMeas (u : U.U) :
      Measurable (fun t : ℝ × ℝ × ℝ => calF R η U u (ξ t) (w t) (z t)) := by
    unfold calF
    apply Measurable.tsum
    intro p
    exact hcalFTermMeas u p
  have hqPowMeas (u : U.U) :
      Measurable (fun t : ℝ × ℝ × ℝ => (U.q u : ℂ) ^ (-z t)) := by
    fun_prop (disch := positivity)
  have hseriesMeas : Measurable (fun t : ℝ × ℝ × ℝ =>
      ∑' u : U.U, (U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)) := by
    apply Measurable.tsum
    intro u
    exact (hqPowMeas u).mul (hcalFMeas u)
  have hMpow (t : ℝ × ℝ × ℝ) :
      ‖(X : ℂ) ^ ((1 / 2 : ℂ) - z t)‖ = X ^ (-(3 / 2 : ℝ)) := by
    have hre : ((1 / 2 : ℂ) - z t).re = -(3 / 2 : ℝ) := by
      simp [z]
      norm_num
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hre]
  have hZpow (t : ℝ × ℝ × ℝ) :
      ‖(Z : ℂ) ^ (ξ t + z t - 1)‖ = Z ^ (5 : ℝ) := by
    have hre : (ξ t + z t - 1).re = 5 := by
      simp [ξ, z]
      norm_num
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ, hre]
  have hYpow (t : ℝ × ℝ × ℝ) :
      ‖(Y : ℂ) ^ (w t - 1)‖ = Y ^ (3 : ℝ) := by
    have hre : (w t - 1).re = 3 := by
      simp [w]
      norm_num
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
  have hExp (t : ℝ × ℝ × ℝ) :
      ‖Complex.exp ((ξ t + z t - 1) ^ 2)‖ =
        Real.exp (25 - (t.1 + t.2.2) ^ 2) := by
    rw [Complex.norm_exp]
    have harg : ξ t + z t - 1 = (5 : ℂ) + ((t.1 + t.2.2 : ℝ) : ℂ) * Complex.I := by
      simp [ξ, z]
      ring
    rw [harg]
    have hsq : ((5 : ℂ) + ((t.1 + t.2.2 : ℝ) : ℂ) * Complex.I) ^ 2 =
        ((25 - (t.1 + t.2.2) ^ 2 : ℝ) : ℂ) +
          ((10 * (t.1 + t.2.2) : ℝ) : ℂ) * Complex.I := by
      calc
        _ = 25 + 10 * ((t.1 + t.2.2 : ℝ) : ℂ) * Complex.I +
            (((t.1 + t.2.2 : ℝ) : ℂ) * Complex.I) ^ 2 := by ring
        _ = 25 + 10 * ((t.1 + t.2.2 : ℝ) : ℂ) * Complex.I +
            ((t.1 + t.2.2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by rw [mul_pow]
        _ = _ := by rw [Complex.I_sq]; push_cast; ring
    rw [hsq]
    simp
    norm_cast
  have hMdecay (t : ℝ × ℝ × ℝ) :
      ‖weightM R sd W (z t)‖ ≤ CM * (1 + |t.2.2|) ^ (-2 : ℝ) := by
    simpa [z] using hMbound 2 t.2.2 (by norm_num) (by norm_num)
  have hWdecay (t : ℝ × ℝ × ℝ) :
      ‖weightW1hat W (w t)‖ ≤ CW * (1 + |t.2.1|) ^ (-2 : ℝ) := by
    simpa [w] using hWbound 4 t.2.1 (by norm_num) (by norm_num)
  let A0 : ℝ := X ^ (-(3 / 2 : ℝ)) * Z ^ (5 : ℝ) * Y ^ (3 : ℝ) *
    Real.exp 25 * CM * CW
  have hA0 : 0 ≤ A0 := by positivity
  have hWeightBound (t : ℝ × ℝ × ℝ) :
      ‖mellinWeight R sd W X Y Z (ξ t) (w t) (z t)‖ ≤
        A0 * Real.exp (-(t.1 + t.2.2) ^ 2) *
          (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ) := by
    have hexp : Real.exp (25 - (t.1 + t.2.2) ^ 2) =
        Real.exp 25 * Real.exp (-(t.1 + t.2.2) ^ 2) := by
      rw [show 25 - (t.1 + t.2.2) ^ 2 = 25 + (-(t.1 + t.2.2) ^ 2) by ring,
        Real.exp_add]
    simp only [mellinWeight, norm_mul, hMpow t, hZpow t, hYpow t, hExp t]
    calc
      _ ≤ X ^ (-(3 / 2 : ℝ)) * Z ^ (5 : ℝ) * Y ^ (3 : ℝ) *
          (Real.exp 25 * Real.exp (-(t.1 + t.2.2) ^ 2)) *
            (CM * (1 + |t.2.2|) ^ (-2 : ℝ)) * (CW * (1 + |t.2.1|) ^ (-2 : ℝ)) := by
        rw [hexp]
        gcongr
        exact hMdecay t
        exact hWdecay t
      _ = A0 * Real.exp (-(t.1 + t.2.2) ^ 2) *
            (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ) := by
        dsimp [A0]
        ring
  let C0 : ℝ := A0 * B
  have hC00 : 0 ≤ C0 := mul_nonneg hA0 hB0
  have hbound (t : ℝ × ℝ × ℝ) :
      ‖mellinWeight R sd W X Y Z (ξ t) (w t) (z t) *
          ∑' u : U.U, (U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)‖ ≤
        C0 * Real.exp (-(t.1 + t.2.2) ^ 2) *
          (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ) := by
    have hsum := poissonAux_po_calF_frequency_summable R η U (ξ t) (w t) (z t)
      (hξre t) (hwre t) (hzre t)
    have hseries : Summable (fun u : U.U =>
        (U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)) := hsum.1.of_norm
    have hseriesNorm : ‖∑' u : U.U,
        (U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)‖ ≤ B := by
      calc
        _ ≤ ∑' u : U.U, ‖(U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)‖ :=
          norm_tsum_le_tsum_norm hsum.1
        _ ≤ B := by simpa [B] using hsum.2
    rw [norm_mul]
    have hmajorNonneg : 0 ≤ A0 * Real.exp (-(t.1 + t.2.2) ^ 2) *
        (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ) := by positivity
    calc
      _ ≤ (A0 * Real.exp (-(t.1 + t.2.2) ^ 2) *
          (1 + |t.2.2|) ^ (-2 : ℝ) * (1 + |t.2.1|) ^ (-2 : ℝ)) * B :=
        mul_le_mul (hWeightBound t) hseriesNorm (norm_nonneg _) hmajorNonneg
      _ = _ := by dsimp [C0]; ring
  have hmajor := poissonAux_po_gaussian_shear_majorant_integrable C0
  have htargetMeas : Measurable (fun t : ℝ × ℝ × ℝ =>
      mellinWeight R sd W X Y Z (ξ t) (w t) (z t) *
        ∑' u : U.U, (U.q u : ℂ) ^ (-z t) * calF R η U u (ξ t) (w t) (z t)) :=
    hWeightMeas.mul hseriesMeas
  apply Integrable.mono' hmajor htargetMeas.aestronglyMeasurable
  filter_upwards with t
  simpa [C0, ξ, w, z] using hbound t


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
