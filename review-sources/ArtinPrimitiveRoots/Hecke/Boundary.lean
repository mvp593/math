import ArtinPrimitiveRoots.Hecke.BoundaryCore
import ArtinPrimitiveRoots.A2.Endpoint

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinPrimitiveRoots.HeckeBoundary

open ClassFieldTheory ArtinPrimitiveRoots.Hecke

/-- **A2's theorem, "every continuation" form** (A2 node `thm:hecke-zero-free`, proof chain
`zf:mellin-identification` etc.).  For `F = ℚ(μ_n)`, `12 ∣ n`, `n ≠ 0`, every modulus `𝔪`
and every `η` mod `𝔪`: every function holomorphic on `{Re s > 1 - δ₀}` (minus `s = 1` when
`η = 1`) that equals `L^{(𝔪)}(s, η)` on `Re s > 1` has no zero there.  Sorry: this is what
part A proves. -/
theorem a2_zero_free_every_continuation (n : ℕ) [NeZero n] (h12 : 12 ∣ n)
    (m : RayClassModulus (CyclotomicField n ℚ)) (η : RayClassGroup m →* ℂˣ) (Λ : ℂ → ℂ)
    (hΛ : DifferentiableOn ℂ Λ ({s : ℂ | 1 - δ₀ < s.re} \ {s | η = 1 ∧ s = 1}))
    (hL : ∀ s : ℂ, 1 < s.re → Λ s = LSeriesRay η s) :
    ∀ s : ℂ, 1 - δ₀ < s.re → (η ≠ 1 ∨ s ≠ 1) → Λ s ≠ 0 := by
  have hΛ' : DifferentiableOn ℂ Λ
      ({s : ℂ | 1 - ArtinPrimitiveRoots.A2.a2Delta0 < s.re} \
        {s | η = 1 ∧ s = 1}) := by
    simpa [δ₀, ArtinPrimitiveRoots.A2.a2Delta0] using hΛ
  simpa [δ₀, ArtinPrimitiveRoots.A2.a2Delta0] using
    ArtinPrimitiveRoots.A2.thm_hecke_zero_free n h12 m η Λ hΛ' hL

/-- **Frozen A/B boundary (B's consumer form, B node `thm:hecke-zero-free`, line 70).**
For every `n` with `12 ∣ n` and `n ≠ 0` (see A2-DESIGN §3: `n = 0` must be excluded, since
`CyclotomicField 0 ℚ = ℚ`), every modulus `𝔪` of `F = CyclotomicField n ℚ` and every
character `η` of `Cl_𝔪(F)`: there is `Λ` meromorphic on an open `U ⊇ {Re s > 1 - δ₀}` with
`Λ = L_F^{(𝔪)}(·, η)` on `Re s > 1` and `meromorphicOrderAt Λ s ≤ 0` (no zero) on
`Re s > 1 - δ₀`.

Proved from (H1), (H2) and `a2_zero_free_every_continuation`. -/
theorem thm_hecke_zero_free (n : ℕ) [NeZero n] (h12 : 12 ∣ n)
    (m : RayClassModulus (CyclotomicField n ℚ)) (η : RayClassGroup m →* ℂˣ) :
    ∃ (U : Set ℂ) (Λ : ℂ → ℂ), IsOpen U ∧ {s : ℂ | 1 - δ₀ < s.re} ⊆ U ∧
      MeromorphicOn Λ U ∧ (∀ s : ℂ, 1 < s.re → Λ s = LSeriesRay η s) ∧
      ∀ s : ℂ, 1 - δ₀ < s.re → meromorphicOrderAt Λ s ≤ 0 :=
  hecke_zero_free_of_every_continuation (@a2_zero_free_every_continuation) n h12 m η

theorem hecke_zero_free : HeckeZeroFree := @thm_hecke_zero_free

end ArtinPrimitiveRoots.HeckeBoundary
