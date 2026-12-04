import ArtinPrimitiveRoots.A2.FSide
import ArtinPrimitiveRoots.A2.Interface
import ArtinPrimitiveRoots.Hecke.Defs

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false
set_option maxHeartbeats 800000
 open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
 open scoped Classical Topology
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
/-- Endpoint package consumed by the Mellin identity. `H` is the actual Euler correction and `L`
the actual incomplete Hecke series (06:691–752). -/
structure MellinInputs (H L : ℂ → ℂ) : Prop where
  H_holomorphic : DifferentiableOn ℂ H {s : ℂ | 998 / 1000 < s.re}
  H_nonzero : ∀ s : ℂ, 998 / 1000 < s.re → H s ≠ 0
  H_bound : ∃ B : ℝ, ∀ s : ℂ, 998 / 1000 < s.re → ‖H s‖ ≤ B
  L_holomorphic : DifferentiableOn ℂ L {s : ℂ | 1 < s.re}
  L_nonzero : ∀ s : ℂ, 1 < s.re → L s ≠ 0
  L_reciprocal_bound : ∃ B : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖(L s)⁻¹‖ ≤ B
  small : ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ,
    0 < Z → Z ≤ 1 → ‖fEta H L Z‖ ≤ C * Z ^ A0
  large : ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z : ℝ,
    Z0 ≤ Z → ‖fEta H L Z‖ ≤ C * Z ^ ((7 / 15 - 1 / 20000 : ℝ))

/-- Deleted finite Euler factors relating the actual S-incomplete Hecke series to the ray-class
series. Constructing this relation needs the modulus dictionary (06:754–764). -/
structure RayDeletion (S : SData F CE condη) (χ : HeckeChar F)
    (m : RayClassModulus F) (η : RayClassGroup m →* ℂˣ) (HA : HeckeAnalysis F) where
  factor : ℂ → ℂ
  factor_holomorphic : Differentiable ℂ factor
  factor_nonzero : ∀ s : ℂ, 0 < s.re → factor s ≠ 0
  agrees : ∀ s : ℂ, 1 < s.re →
    HA.LS S χ s = ArtinPrimitiveRoots.Hecke.LSeriesRay η s * factor s


end ArtinPrimitiveRoots.A2
