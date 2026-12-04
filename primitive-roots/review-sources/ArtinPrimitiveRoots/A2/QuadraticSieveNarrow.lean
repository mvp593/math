import ArtinPrimitiveRoots.A2.QuadraticSieveBasics
import ArtinPrimitiveRoots.A2.ZeroFree.Results
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-NARROW».NQ

/-!
# Design draft A2-QuadraticSieve: the narrow quadratic large sieve consumed by A2

Status: design draft, compiled against Mathlib `d13f23b` only; the theorem is `sorry`.

Consumer: A2 `lem:reflection-quadratic-sieve` (04-reflection.tex:941-1025), which feeds
`rf:retained-mass` and hence `prop:reflection`.  Only this
narrow statement is formalized, not Goldmakher–Louvel's general family theorem.

Mathematical content.  `K` a number field containing a primitive 12th root of unity, `S` a finite
set of finite primes containing every prime above 2.  Rows: squarefree integral ideals `𝔡`
coprime to `S`, `N𝔡 ≤ D`.  Columns: squarefree integral ideals `𝔠` coprime to `S`, `N𝔠 ≤ C`,
each represented by an element `c ∈ 𝓞_K` whose prime factorization outside `S` is exactly `𝔠`
(arbitrary at `S`).  Symbol: the quadratic (Jacobi) symbol `(c/𝔡) = ∏_{𝔭 ∣ 𝔡} (c mod 𝔭)^{(N𝔭-1)/2}`
(zero when `𝔭 ∣ c`).  Conclusion: `Σ_𝔡 |Σ_𝔠 z_𝔠 (c/𝔡)|² ≪_{K,S,ε} (C + D)(CD)^ε Σ |z_𝔠|²`,
the constant independent of the choice of representatives `c`.

Relation to the consumer.  In 04-reflection the symbol is `χ_𝔡(c)^3` (A1's sextic symbol, A1
node for `χ_𝔭`) with `c` an *allowed* generator (A1 `lem:balanced-generators`) of the exterior
ideal `𝔠R`, `R = O_S`.  Since `χ_𝔭(x)^3 ≡ x^{(N𝔭-1)/2}`, `χ_𝔡(c)^3 = (c/𝔡)`.  An allowed `c ∈ R`
may have negative valuations at `S`; multiplying by `π^{2k}` with `π ∈ 𝓞_K` supported exactly on
`S` (exists: a power of each prime of `S` is principal) gives an integral representative with the
same symbol, since `(π/𝔡)² = 1` for `𝔡` coprime to `S`.  Rows of the consumer are the exterior
squarefree ideals of `R`, i.e. squarefree `𝓞_K`-ideals coprime to `S` (same norms).  Hence this
statement implies the consumer's eq. (reflection-quadratic-sieve) verbatim.

Why arbitrary representatives cost nothing in the proof.  The proof (A2-DESIGN §4) first treats
allowed generators, where `χ_𝔡(c)^3 = χ_𝔠(d)^3` exactly (A1 `eq:generator-reciprocity` cubed),
and then splits the columns into the finitely many classes of `c / (allowed generator) ∈ U_S`
modulo squares (finite: A1 `lem:balanced-generators`, injection `U_S/U_S^6 ↪ 𝒱`); each class
contributes a row twist of modulus one.  Enlarging `S` to A1's final set is likewise harmless.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain
open ClassFieldTheory

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

/-- **lem:reflection-quadratic-sieve** (04-reflection.tex:941-1025).  This is the narrow
quadratic large sieve in the any-integral-representative form.  Quantifier
order: `K, S` fixed; for each `ε > 0` one constant `C`
serves all lengths, all row and column families and all choices of representatives `gen`. -/
theorem narrow_quadratic_large_sieve
    (hμ : ∃ ζ : K, IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Cmax Dmax : ℝ), 1 ≤ Cmax → 1 ≤ Dmax →
      ∀ (gen : Finset (HeightOneSpectrum (𝓞 K)) → 𝓞 K)
        (cols rows : Finset (Finset (HeightOneSpectrum (𝓞 K)))),
        (∀ T ∈ cols, Disjoint T S ∧ (normT T : ℝ) ≤ Cmax ∧ IsExteriorGenerator S T (gen T)) →
        (∀ T ∈ rows, Disjoint T S ∧ (normT T : ℝ) ≤ Dmax) →
        ∀ z : Finset (HeightOneSpectrum (𝓞 K)) → ℂ,
          ∑ D ∈ rows, ‖∑ T ∈ cols, z T * (quadSymbol D (gen T) : ℂ)‖ ^ 2 ≤
            C * (Cmax + Dmax) * (Cmax * Dmax) ^ ε * ∑ T ∈ cols, ‖z T‖ ^ 2 :=
  qs_narrow_large_sieve hμ S hS

end ArtinPrimitiveRoots.A2
