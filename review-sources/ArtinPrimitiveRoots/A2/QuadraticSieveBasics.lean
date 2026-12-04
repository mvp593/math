import Mathlib

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- The quadratic residue symbol of `c ∈ 𝓞_K` at a finite prime `v`: the quadratic character of
the residue field `𝓞_K/𝔭_v` applied to `c mod 𝔭_v` (value `0` if `𝔭_v ∣ c`).  Meaningful
(a quadratic character) for `v` of odd residue characteristic. -/
def quadSymbolAt (v : HeightOneSpectrum (𝓞 K)) (c : 𝓞 K) : ℤ :=
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  quadraticChar (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal c)

/-- The Jacobi symbol `(c/𝔡)` for the squarefree ideal `𝔡 = ∏_{v ∈ T} 𝔭_v`. -/
def quadSymbol (T : Finset (HeightOneSpectrum (𝓞 K))) (c : 𝓞 K) : ℤ :=
  ∏ v ∈ T, quadSymbolAt v c

/-- `N𝔡` for `𝔡 = ∏_{v ∈ T} 𝔭_v`. -/
def normT (T : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  ∏ v ∈ T, Ideal.absNorm v.asIdeal

/-- `c` represents the squarefree ideal `∏_{v ∈ T} 𝔭_v` away from `S`: `c ≠ 0`, and for every
prime `v ∉ S`, `𝔭_v ∣ c ↔ v ∈ T`, and `𝔭_v² ∤ c`. -/
def IsExteriorGenerator (S T : Finset (HeightOneSpectrum (𝓞 K))) (c : 𝓞 K) : Prop :=
  c ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ((c ∈ v.asIdeal ↔ v ∈ T) ∧ c ∉ v.asIdeal ^ 2)

end ArtinPrimitiveRoots.A2
