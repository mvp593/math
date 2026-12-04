import ArtinPrimitiveRoots.A2.CoherenceInputs
import ArtinPrimitiveRoots.A2.Poisson.MissingEulerCorrection
import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions
import ArtinPrimitiveRoots.A2.Proofs.A2_ZF_TOP.SelfDualMeasure
import ArtinPrimitiveRoots.A1.AddCharExists
import ArtinPrimitiveRoots.Hecke.Dictionary
import ArtinPrimitiveRoots.Hecke.Theta.IdealNormSummability
import ArtinPrimitiveRoots.A2.Proofs.QS_ANALYTIC.RNDict
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup

set_option autoImplicit false
set_option maxHeartbeats 800000

open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory
open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A2 ArtinPrimitiveRoots.Hecke
open ArtinPrimitiveRoots.A1.Theta
open scoped Classical nonZeroDivisors
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_zf_top

set_option genSizeOf false in
set_option genInjectivity false in
structure EndpointAssemblyData (n : ℕ) [NeZero n] (h12 : 12 ∣ n)
    (m : RayClassModulus (CyclotomicField n ℚ))
    (η : RayClassGroup m →* ℂˣ) where
  CE : ℕ
  D : FieldData (CyclotomicField n ℚ)
  S : SData (CyclotomicField n ℚ) CE (modulusIdeal m)
  H : HilbertData (CyclotomicField n ℚ)
  Bd : BData S H
  bc : BalancedChoices D S H Bd
  A : AddCharData (CyclotomicField n ℚ)
  v0 : InfinitePlace (CyclotomicField n ℚ)
  μ : ∀ v : FinPlace (CyclotomicField n ℚ), LocHaar v
  χ : HeckeChar (CyclotomicField n ℚ)
  χ_finite : IsOfFinOrder χ
  χ_conductor : χ.ConductorDvd (modulusIdeal m)
  χ_prime : ∀ v, v ∉ m.finitePart.support →
    χ.UnramifiedAt v ∧ χ.primeValue v = charValue η v.asIdeal
  modulusSupport_subset : m.finitePart.support ⊆ S.Sf
  χ_unramified : ∀ v, v ∉ S.Sf → χ.UnramifiedAt v
  Λ : HeckeChar (CyclotomicField n ℚ)
  G : HeckeChar (CyclotomicField n ℚ)
  G_finite : IsOfFinOrder G
  Λ_unitary : ∀ x, ‖((Λ x : ℂˣ) : ℂ)‖ = 1
  Λ_angular : HeckeChar.HasAngularType D Λ
  gauss : ∀ v, v ∉ S.Sf → ∀ p : (CyclotomicField n ℚ)ˣ,
    S.IsGen (p : CyclotomicField n ℚ) v.asIdeal → Bd.Allowed p →
      gamma D S A 1 v.asIdeal (p : CyclotomicField n ℚ) *
        gamma D S A 2 v.asIdeal (p : CyclotomicField n ℚ) =
          -(Λ.primeValue v * G.primeValue v)
  R : ReflectionSetup D S H Bd A (vartheta Λ G χ) bc μ v0
  U : FrequencyData S D χ
  HA : HeckeAnalysis (CyclotomicField n ℚ)
  HC : EulerCorrection R χ U
  sd : S.SelfDualMeasure A
  W : PoissonWeights (S := S)
  split : GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A)
    (ϑ := vartheta Λ G χ) χ
  euler : EulerHypotheses R χ
  localSmall : ∀ v hv p, eulerNeighborhood p →
    ‖normalizedLocal R χ U U.one v hv (p 0) (p 1) (p 2) - 1‖ < 1 / 2
  weightSpec : WeightSpec R sd W
  inputs : MellinInputs (Heta R χ U HC) (HA.LS S χ)


end ArtinPrimitiveRoots.Proofs.a2_zf_top
