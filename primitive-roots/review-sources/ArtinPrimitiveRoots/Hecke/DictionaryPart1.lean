import ArtinPrimitiveRoots.Hecke.Elementary
import ArtinPrimitiveRoots.A1.Characters
import ArtinPrimitiveRoots.A1.Proofs.A1_KUMMER.ContinuousCharacters
import ArtinPrimitiveRoots.Hecke.Dict.LocalCongruence
import ArtinPrimitiveRoots.Hecke.Dict.ConductorSupport
import ArtinPrimitiveRoots.Hecke.Dict.WeakApproximation
import ArtinPrimitiveRoots.Hecke.Proofs.«HK-DICT-IDELIC».Truncation
import ArtinPrimitiveRoots.Hecke.Proofs.«HK-DICT-IDELIC».LocalBridge
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace


/-!
# Hecke package: dictionary between ray-class characters and A1's idelic characters

Frozen interface (owned by the Hecke package). Conductor divisibility is A1's corrected `HeckeChar.ConductorDvd`.

Statements against the two frozen interfaces, imported directly from the built repo modules
`ArtinPrimitiveRoots.Hecke.Defs` and `ArtinPrimitiveRoots.A1.Characters` (both Mathlib-only).
Design and consumers: `A2-ALIGN.md` §2.  Proof sources (not compiled here): TauCeti
`HeckeCharacter.ofRayClassCharacter` (NumberField/Global/HeckeCharacter/Basic.lean:97),
`isFiniteOrder_iff_exists_rayClassCharacter` (HeckeCharacter/FiniteOrder.lean:80),
`RayClassCharacter.conductor`, `primitiveCharacter` (RayClass/Character/Conductor.lean:72,99),
`rayClassQuotient_mk_of_mem` (Ideles/Ray/ClassQuotient.lean:212); ClassFieldTheory
`rayClassGroup_hom_ext_finitePrime` (Theorems/ConductorsAndRayClassFields/
RayClassGroupHomExtFinitePrime.lean); plus an isomorphism between ClassFieldTheory's and TauCeti's
ideal-theoretic ray class groups (new).
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

/-! ## §0 Moduli as ideals; small package lemmas -/

/-- The ideal `∏_v 𝔭_v^{e_v}` of the finite part of a ray modulus. -/
def modulusIdeal (m : RayClassModulus F) : Ideal (𝓞 F) :=
  m.finitePart.prod (fun v e => v.asIdeal ^ e)

/-! The reusable product facts below are stated for arbitrary number-field types, then specialized
to the package's frozen `modulusIdeal` interface. -/
namespace HKDICTRay

variable {K : Type*} [Field K] [NumberField K]

/-- The integral ideal represented by a finitely supported family of prime exponents. -/
def modulusIdealOf (e : HeightOneSpectrum (𝓞 K) →₀ ℕ) : Ideal (𝓞 K) :=
  e.prod (fun v n => v.asIdeal ^ n)

omit [NumberField K] in
theorem modulusIdealOf_ne_bot (e : HeightOneSpectrum (𝓞 K) →₀ ℕ) :
    modulusIdealOf e ≠ ⊥ := by
  classical
  rw [modulusIdealOf, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun v hv => pow_ne_zero _ v.ne_bot

theorem modulusNorm_pos (m : RayClassModulus K) : 0 < Hecke.modulusNorm m := by
  classical
  rw [Hecke.modulusNorm, Finsupp.prod]
  apply Finset.prod_pos
  intro v hv
  exact pow_pos (Nat.zero_lt_of_lt
    (NumberField.HeightOneSpectrum.one_lt_absNorm v)) _

theorem modulusNorm_one_le (m : RayClassModulus K) :
    1 ≤ Hecke.modulusNorm m := by
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (modulusNorm_pos m))

end HKDICTRay

namespace HKDICTRay

section TypeZero

variable {K₀ : Type} [Field K₀] [NumberField K₀]

theorem idealExp_modulusIdealOf (e : HeightOneSpectrum (𝓞 K₀) →₀ ℕ)
    (v : FinPlace K₀) : A1.idealExp v (modulusIdealOf e) = e v := by
  classical
  have hcoe : (modulusIdealOf e : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) =
      ∏ w ∈ e.support, (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) ^ e w := by
    change (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 K₀)) K₀)
        (e.prod (fun w n => w.asIdeal ^ n)) = _
    rw [Finsupp.prod, map_prod]
    simp only [map_pow, FractionalIdeal.coeIdealHom_apply]
  have hcount : FractionalIdeal.count K₀ v
      (modulusIdealOf e : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) = (e v : ℤ) := by
    rw [hcoe, FractionalIdeal.count_prod]
    · have hterm (w : HeightOneSpectrum (𝓞 K₀)) :
          FractionalIdeal.count K₀ v
              ((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀) ^ e w) =
            if w = v then (e w : ℤ) else 0 := by
        rw [FractionalIdeal.count_pow]
        by_cases hwv : w = v
        · subst w
          rw [FractionalIdeal.count_self]
          simp
        · rw [FractionalIdeal.count_maximal_coprime K₀ v hwv]
          simp [hwv]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finsupp.mem_support_iff]
      by_cases hv : e v = 0 <;> simp [hv]
    · intro w hw
      exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)
  unfold A1.idealExp
  have hcount' := hcount
  rw [FractionalIdeal.count_coe K₀ v (modulusIdealOf_ne_bot e)] at hcount'
  exact_mod_cast hcount'

end TypeZero

variable {K : Type*} [Field K] [NumberField K]

/-- Primitivity is unchanged by inverting a ray class character. -/
theorem primitive_inv {m f : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (hprimitive : ∀ n : RayClassModulus K, FactorsThrough ψ n → n = f) :
    ∀ n : RayClassModulus K, FactorsThrough ψ⁻¹ n → n = f := by
  intro n hn
  apply hprimitive n
  refine ⟨hn.1, ?_⟩
  intro x hx hI
  have hval := hn.2 x hx hI
  change (ψ (QuotientGroup.mk ⟨toPrincipalIdeal (𝓞 K) K x, hI⟩))⁻¹ = 1 at hval
  exact inv_eq_one.mp hval

end HKDICTRay

end ArtinPrimitiveRoots.Dictionary
