import ArtinPrimitiveRoots.A2.Interface
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_LOCAL.Classification
import ArtinPrimitiveRoots.A2.Proofs.«A2-BRIDGES».All
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ArtinPrimitiveRoots.Proofs.th_factor_b.Analytic
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.FiniteMass
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.MaskTau
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.DigitMass
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.PrimeGauss
import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart003
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.SquarefreeGauss
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.ThetaMeasurable
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.IdealMass
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.ThetaSeries
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.CharacterValue
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.IntegralSeries
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.KernelSeries
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.FrequencyIndex
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.ExteriorGenerator
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.CubeIndex
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.FiniteFourier
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.OrbitSeries
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.FiniteFactor
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.UnitCompact
import ArtinPrimitiveRoots.A2.Proofs.A2_RF_FORWARD.ExteriorFactors
import Mathlib.Analysis.Asymptotics.Basic

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

/-- T6 presentation, chosen once for each row character. -/
structure RotatedPresentation (S : SData F CE condη) (δ : ℝ) where
  J : ℕ
  ff : Fin J → (v : S.Sf) → v.1.adicCompletion F → ℂ
  fc : Fin J → InfinitePlace F → ℂ → ℂ
  finite_bound : ∀ ℓ v, SheetHypFin v.1 δ (ff ℓ v)
  complex_bound : ∀ ℓ w, SheetHypCInfinity δ (fc ℓ w)

/-- Fixed reflection data. No reflection conclusion is included among these fields. -/
structure ReflectionSetup (D : FieldData F) (S : SData F CE condη)
    (H : HilbertData F) (Bd : BData S H) (A : AddCharData F)
    (ϑ : HeckeChar F) (bc : BalancedChoices D S H Bd)
    (μ : ∀ v : FinPlace F, Theta.LocHaar v) (v0 : InfinitePlace F) where
  vartheta_unitary : ∀ x, ‖((ϑ x : ℂˣ) : ℂ)‖ = 1
  vartheta_unramified : ∀ v, v ∉ S.Sf → ϑ.UnramifiedAt v
  /-- Angular admissibility needed by the corrected `reflectionCharacters_exists` producer;
  included with the setup producer from `sol-gate-a2b` (02:606-625; 04:51-65). -/
  vartheta_angular : HeckeChar.HasAngularType D ϑ
  vartheta_generator : ∀ I : S.ExtIdeal, ϑ.idealValue I.1 = S.LS ϑ (S.diagU (bc.gen I))
  exterior : ExteriorArithmetic D S H Bd bc
  sheets : SheetGeometry D S μ v0
  chars : ReflectionCharacters D S H Bd bc ϑ
  pairing : ClassPairing D S H
  C : ThetaCover D S H A
  family : Finset (SChar S)
  T : ThetaFamily C family
  mem_family : ∀ u, chars.L u ∈ family
  rotated : UnitSix S → RotatedPresentation S T.δ
  rotated_eq : ∀ u y, T.WS (chars.L u) (C.aS y * C.wS) =
    Theta.sumProd S (rotated u).J (rotated u).ff (rotated u).fc (y : S.FS)
  K : ℝ → ℂ
  K_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K (Set.Ioi 0)
  K_moments : ∀ β : ℝ, IntegrableOn (fun t => ‖K t‖ * t ^ β / t) (Set.Ioi 0)
  K_bounds : ∀ N : ℝ, ∀ j : ℕ, ∃ C : ℝ, ∀ t, 0 < t →
    ‖Theta.normDerivR j K t‖ ≤ C * min (t ^ N) (t ^ (-N))
  K_gaussian : ∀ u, 0 < u →
    ∫ t in Set.Ioi (0 : ℝ), K t * Theta.thetaV S μ v0 T.U T.cS (u * t) / (t : ℂ) = (PG u : ℂ)

theorem reflectionAux_heckeChar_unitary_of_finOrder (χ : HeckeChar F) (hχ : IsOfFinOrder χ) :
    ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one.mp hχ)
  intro x
  have hxpow : (χ x : ℂˣ) ^ n = 1 := by
    have hx := congrArg (fun f : HeckeChar F => f x) hpow
    simpa using hx
  have hxpowC : (((χ x : ℂˣ) : ℂ) ^ n) = 1 := by
    simpa using congrArg (fun z : ℂˣ => (z : ℂ)) hxpow
  exact ((isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hxpowC⟩).norm_eq_one)

theorem reflectionAux_reflection_kernel_moments (K : ℝ → ℂ)
    (hK : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K (Set.Ioi 0))
    (hbounds : ∀ N : ℝ, ∀ j : ℕ, ∃ C : ℝ, ∀ t, 0 < t →
      ‖Theta.normDerivR j K t‖ ≤ C * min (t ^ N) (t ^ (-N))) :
    ∀ β : ℝ, IntegrableOn (fun t => ‖K t‖ * t ^ β / t) (Set.Ioi 0) := by
  classical
  intro β
  let N : ℝ := |β| + 2
  have hβlo : -N < β := by dsimp [N]; have := neg_le_abs β; linarith
  have hβhi : β < N := by dsimp [N]; have := le_abs_self β; linarith
  obtain ⟨C, hC⟩ := hbounds N 0
  have hC_nonneg : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have h' : ‖K 1‖ ≤ C := by simpa [Theta.normDerivR, N] using h
    exact (norm_nonneg (K 1)).trans h'
  have hnorm (t : ℝ) (ht : 0 < t) : ‖Theta.normDerivR 0 K t‖ = ‖K t‖ := by
    simp [Theta.normDerivR, Real.exp_log ht]
  have htop : K =O[atTop] (fun t : ℝ => t ^ (-N)) := by
    refine (IsBigOWith.of_bound (c := C) ?_).isBigO
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have h := hC t ht0
    rw [hnorm t ht0] at h
    have hp : t ^ (-N) ≤ t ^ N :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    rw [min_eq_right hp] at h
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] using h
  have hbot : K =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ N) := by
    refine (IsBigOWith.of_bound (c := C) ?_).isBigO
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hC t ht
    rw [hnorm t ht] at h
    have h' : ‖K t‖ ≤ C * t ^ N := by
      calc
        ‖K t‖ ≤ C * min (t ^ N) (t ^ (-N)) := h
        _ ≤ C * t ^ N := mul_le_mul_of_nonneg_left (min_le_left _ _) hC_nonneg
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] using h'
  have hconv : MellinConvergent K (β : ℂ) :=
    mellinConvergent_of_isBigO_rpow (a := N) (b := -N)
      (hK.continuousOn.locallyIntegrableOn measurableSet_Ioi) htop
      (by simpa using hβhi) (by simpa only [neg_neg] using hbot) (by simpa using hβlo)
  have hconv' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((β : ℂ) - 1) * K t) (Set.Ioi 0) := by
    simpa [MellinConvergent, smul_eq_mul] using hconv
  have hEq : (fun t : ℝ => ‖(t : ℂ) ^ ((β : ℂ) - 1) * K t‖) =ᵐ[
      volume.restrict (Set.Ioi 0)] (fun t => ‖K t‖ * t ^ β / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    rw [Real.rpow_sub_one ht.ne']
    ring
  exact hconv'.norm.congr hEq



end ArtinPrimitiveRoots.A2
