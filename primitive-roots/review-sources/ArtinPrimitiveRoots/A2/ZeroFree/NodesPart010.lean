import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart009

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

theorem zeroFreeNodeAux_detector_divisor_scaled_mellin
    (U β γ c : ℝ) (hU : 0 < U) (hc : 0 < c)
    (f : Ideal (𝓞 F) → ℂ) (D : Ideal (𝓞 F))
    (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
    verticalMellinIntegral
      (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
        ((β : ℂ) + γ * Complex.I + v) J * Complex.Gamma v *
        (U : ℂ) ^ (10 * v)) c =
      if D ∣ J.1 then
        (idealMoebius D : ℂ) * f J.1 *
          ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-((β : ℂ) + γ * Complex.I)) *
            Complex.exp (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ))
      else 0 := by
  classical
  by_cases hdiv : D ∣ J.1
  · rw [if_pos hdiv]
    let N : ℕ := Ideal.absNorm J.1
    let a : ℂ := (idealMoebius D : ℂ) * f J.1
    have hN : 0 < N := by
      dsimp [N]
      exact Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨J.1, mem_nonZeroDivisors_iff_ne_zero.mpr J.2⟩
    have hpoint (t : ℝ) :
        zeroFreeNodeAux_detectorLineDivisorWeight f D
            ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) =
          a * (((N : ℕ) : ℂ) ^
              (-((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I))) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
              (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := by
      simp [zeroFreeNodeAux_detectorLineDivisorWeight, hdiv, a, N]
      ring
    have hint :
        (∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D
            ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) =
        a * (∫ t : ℝ, ((N : ℕ) : ℂ) ^
              (-((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I))) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
              (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := by
      calc
        _ = ∫ t : ℝ, a * (((N : ℕ) : ℂ) ^
              (-((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I))) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
              (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
        _ = _ := by rw [integral_const_mul]
    unfold verticalMellinIntegral
    calc
      _ = a * verticalMellinIntegral
          (fun v => ((N : ℕ) : ℂ) ^
            (-((β : ℂ) + γ * Complex.I + v)) * Complex.Gamma v *
              (U : ℂ) ^ (10 * v)) c := by
        simp only [verticalMellinIntegral]
        rw [hint]
        ring
      _ = a * (((N : ℕ) : ℂ) ^ (-((β : ℂ) + γ * Complex.I)) *
            Complex.exp (-(((N : ℝ) / U ^ 10 : ℝ) : ℂ))) := by
        rw [zeroFreeNodeAux_detector_scaled_mellin_term N hN U β γ c hU hc]
      _ = (idealMoebius D : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-((β : ℂ) + γ * Complex.I)) *
              Complex.exp (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ)) := by
        simp [a, N]
        ring
  · rw [if_neg hdiv]
    unfold verticalMellinIntegral
    simp [zeroFreeNodeAux_detectorLineDivisorWeight, hdiv]

theorem zeroFreeNodeAux_detector_original_line_identity
    (U β γ c : ℝ) (hU : 1 ≤ U) (hUpos : 0 < U) (hc : 0 < c)
    (hσ : 1 < β + c) (ω : ArtinPrimitiveRoots.A1.HeckeChar F)
    (hω : IsOfFinOrder ω) (L : HeckeLContinuation ω) :
    detectorSmoothedSum U β γ ω =
      verticalMellinIntegral
        (fun v => L.value (β + γ * Complex.I + v) *
          mollifier U ω.idealValue (β + γ * Complex.I + v) *
          Complex.Gamma v * (U : ℂ) ^ (10 * v)) c := by
  classical
  let f : Ideal (𝓞 F) → ℂ := zeroFreeNodeAux_detectorZeroExtend ω
  let S : Finset (Ideal (𝓞 F)) :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊U ^ 2⌋₊).toFinset
  let s (t : ℝ) : ℂ := β + γ * Complex.I + ((c : ℂ) + t * Complex.I)
  let v (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  have hfbound : ∀ I, ‖f I‖ ≤ 1 := by
    intro I
    by_cases hI : I = ⊥
    · simp [f, zeroFreeNodeAux_detectorZeroExtend, hI]
    · simp only [f, zeroFreeNodeAux_detectorZeroExtend, if_neg hI]
      exact ArtinPrimitiveRoots.A2.Proofs.A2ZeroDetect.idealValue_norm_le_one_of_finOrder
        ω hω I
  have hexp (t : ℝ) :
      L.value (s t) * mollifier U ω.idealValue (s t) =
        ∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D (s t) J := by
    have h := zeroFreeNodeAux_detector_line_convolution_expansion U hU ω hω L.value L.agrees
      β γ c hσ t
    calc
      _ = ∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
            if D ∣ J.1 then (idealMoebius D : ℂ) *
              zeroFreeNodeAux_detectorZeroExtend ω J.1 *
                ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(s t)) else 0 := by
        simpa [S, s] using h
      _ = _ := by
        apply Finset.sum_congr rfl
        intro D hD
        apply tsum_congr
        intro J
        by_cases hdiv : D ∣ J.1 <;>
          simp [zeroFreeNodeAux_detectorLineDivisorWeight, f, zeroFreeNodeAux_detectorZeroExtend, s, hdiv, J.2]
  have hexpGamma (t : ℝ) :
      L.value (s t) * mollifier U ω.idealValue (s t) *
          Complex.Gamma (v t) * (U : ℂ) ^ (10 * v t) =
        ∑ D ∈ S, (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D (s t) J) *
            Complex.Gamma (v t) * (U : ℂ) ^ (10 * v t) := by
    calc
      _ = (L.value (s t) * mollifier U ω.idealValue (s t)) *
            (Complex.Gamma (v t) * (U : ℂ) ^ (10 * v t)) := by ring
      _ = (∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
            zeroFreeNodeAux_detectorLineDivisorWeight f D (s t) J) *
            (Complex.Gamma (v t) * (U : ℂ) ^ (10 * v t)) := by rw [hexp t]
      _ = ∑ D ∈ S, (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
            zeroFreeNodeAux_detectorLineDivisorWeight f D (s t) J) *
            (Complex.Gamma (v t) * (U : ℂ) ^ (10 * v t)) := Finset.sum_mul ..
      _ = _ := by apply Finset.sum_congr rfl; intro D hD; ring
  have hlineD (D : Ideal (𝓞 F)) :=
    zeroFreeNodeAux_detector_divisor_line_verticalMellin U β γ c hUpos hc hσ f hfbound D
  have hlineDint (D : Ideal (𝓞 F)) :
      Integrable (fun t : ℝ =>
        (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D
            ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := (hlineD D).2
  have hline :
      verticalMellinIntegral
          (fun v => L.value (β + γ * Complex.I + v) *
            mollifier U ω.idealValue (β + γ * Complex.I + v) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) c =
        ∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          verticalMellinIntegral
            (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
              (β + γ * Complex.I + v) J * Complex.Gamma v *
                (U : ℂ) ^ (10 * v)) c := by
    unfold verticalMellinIntegral
    calc
      _ = (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, ∑ D ∈ S,
              (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
                zeroFreeNodeAux_detectorLineDivisorWeight f D
                  ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J) *
                Complex.Gamma ((c : ℂ) + t * Complex.I) *
                  (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          simpa [s, v, mul_assoc] using hexpGamma t
      _ = (1 / (2 * Real.pi) : ℂ) *
            ∑ D ∈ S, ∫ t : ℝ,
              (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
                zeroFreeNodeAux_detectorLineDivisorWeight f D
                  ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J) *
                Complex.Gamma ((c : ℂ) + t * Complex.I) *
                  (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) := by
          congr 1
          rw [integral_finsetSum S (fun D hD => hlineDint D)]
      _ = ∑ D ∈ S, verticalMellinIntegral
            (fun v => (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
              zeroFreeNodeAux_detectorLineDivisorWeight f D (β + γ * Complex.I + v) J) *
              Complex.Gamma v * (U : ℂ) ^ (10 * v)) c := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          rfl
      _ = _ := by
          apply Finset.sum_congr rfl
          intro D hD
          exact (hlineD D).1.2
  have hcomm :
      (∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        verticalMellinIntegral
          (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
            (β + γ * Complex.I + v) J * Complex.Gamma v *
              (U : ℂ) ^ (10 * v)) c) =
      ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        ∑ D ∈ S, verticalMellinIntegral
          (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
            (β + γ * Complex.I + v) J * Complex.Gamma v *
              (U : ℂ) ^ (10 * v)) c := by
    exact (Summable.tsum_finsetSum (s := S) fun D hD => (hlineD D).1.1).symm
  have hcoeff (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      (∑ D ∈ S, verticalMellinIntegral
        (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
          (β + γ * Complex.I + v) J * Complex.Gamma v *
            (U : ℂ) ^ (10 * v)) c) =
        (detectorCoeff U J.1 : ℂ) * f J.1 *
          ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
            Complex.exp (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ)) := by
    let z : ℂ := f J.1 * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
      Complex.exp (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ))
    calc
      _ = ∑ D ∈ S, (if D ∣ J.1 then (idealMoebius D : ℂ) * z else 0) := by
        apply Finset.sum_congr rfl
        intro D hD
        rw [zeroFreeNodeAux_detector_divisor_scaled_mellin U β γ c hUpos hc f D J]
        by_cases hdiv : D ∣ J.1 <;> simp [z, hdiv, mul_assoc]
      _ = _ := by
        simpa [S, z, mul_assoc] using
          (zeroFreeNodeAux_detectorCoeff_complex_divisor_sum U hU J.1 J.2 z).symm
  have hsumcoeff : detectorSmoothedSum U β γ ω =
      ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        ∑ D ∈ S, verticalMellinIntegral
          (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
            (β + γ * Complex.I + v) J * Complex.Gamma v *
              (U : ℂ) ^ (10 * v)) c := by
    unfold detectorSmoothedSum
    apply tsum_congr
    intro J
    have hExp : Complex.exp
        (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ)) =
        Complex.exp (-((Ideal.absNorm J.1 : ℕ) : ℂ) / (U : ℂ) ^ 10) := by
      apply congrArg Complex.exp
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    calc
      _ = (detectorCoeff U J.1 : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
              Complex.exp (-((Ideal.absNorm J.1 : ℕ) : ℂ) / (U : ℂ) ^ 10) := by
        simp only [f, zeroFreeNodeAux_detectorZeroExtend, if_neg J.2]
      _ = (detectorCoeff U J.1 : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
              Complex.exp (-(((Ideal.absNorm J.1 : ℝ) / U ^ 10 : ℝ) : ℂ)) := by
        rw [← hExp]
      _ = _ := (hcoeff J).symm
  calc
    detectorSmoothedSum U β γ ω =
        ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          ∑ D ∈ S, verticalMellinIntegral
            (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
              (β + γ * Complex.I + v) J * Complex.Gamma v *
                (U : ℂ) ^ (10 * v)) c := hsumcoeff
    _ = _ := by rw [← hcomm, ← hline]



end ArtinPrimitiveRoots.A2
