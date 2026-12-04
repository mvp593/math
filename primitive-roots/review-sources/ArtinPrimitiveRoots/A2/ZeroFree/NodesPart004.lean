import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart003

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

namespace Proofs.A2Z1
open Filter Topology
open scoped BigOperators Classical
open UniqueFactorizationMonoid

variable {F : Type} [Field F] [NumberField F]

/-- The ideal Möbius function defined in FSide has norm at most one. -/
theorem ideal_moebius_norm_le_one (I : Ideal (𝓞 F)) :
    ‖(ArtinPrimitiveRoots.A2.idealMoebius I : ℂ)‖ ≤ 1 := by
  unfold ArtinPrimitiveRoots.A2.idealMoebius
  split_ifs <;> simp

end Proofs.A2Z1

end ArtinPrimitiveRoots.A2
