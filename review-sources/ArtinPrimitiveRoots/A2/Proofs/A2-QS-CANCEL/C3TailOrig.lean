import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part007


/-!
# A2-QS-CANCEL, part C3: the remainder terms of the error tuple

Common method: split rows `a₀` into
dyads `(B, 2B]`, `B ≤ κ`, the divisors `e ∣ 𝔮 f` into `e_𝔮 e₁ e₂` with `e₁ ∣ c`, `e₂ ∣ d` in
dyads `(D₁,2D₁]`, `(D₂,2D₂]`; apply `qs_divisor_pair_cauchy_C2`; bound
`B1(2B, 2n/D_i) = B1(2n/D_i, 2B)` (`qs_norm_symm_M0`) by `HasExponent α`; sum the dyads
(`α - 1/2 > 0`).  The divisor cutoff ratio is `Λ = (M n)^η`.  Weights that depend on
`N(cd)^{-1/2}` are absorbed into `z(c)/√N c` (columns in `(n, 2n]`).

Original pieces (`E₄` highDiv, `E₀` res, `E₅` trans): no dependence on `N(cd)` except through
the divisor; Dirac `μ`.  Dual pieces (`E₁` highDiv, `E₂` res): `M/(N e √N(cd)) · Z` does not
depend on `N(cd)`; `E₂` carries `N(cd)^{-1/2}`.  Dual transition `E₃`: the weight depends on
`N(cd)` through `Z = √(N e N(cd)/(M N a₀))` inside `T(TW∘sq)`; smooth dyadic cutoff in `N(cd)`
and inverse Mellin with a majorant from `qs_transform_bounds_P0`.
Tails: rapid decay (`qs_transform_bounds_P0`, `qs_tail_bound_M1`) with a large exponent `A`
chosen after the polynomial losses; the dual high-core tail needs the margin
`N𝔮 n² (M n)^θ ≤ κ M` (in the optimized range `κ M = N² P^η'`, `n = N/N g`).
-/

set_option autoImplicit false

open scoped NumberField ComplexConjugate
open Complex MeasureTheory NumberField IsDedekindDomain
open ClassFieldTheory
open ArtinPrimitiveRoots.A2.QSP2

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]
variable {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}

set_option maxHeartbeats 50000000 in
theorem qs_c3_tail_pair_orig [IsTotallyComplex K] :
    ∀ (F : QSFamily m qS),
    ∀ (W : ℝ → ℝ),
    ∀ (η : ℝ),
    ∀ (A : ℕ),
    let H : ℝ → ℂ := fun y => (W (y ^ 2) : ℂ);
    ∀ (CtailO : ℝ),
    ∀ (hCtailO : 0 < CtailO),
    ∀ (hinnerO : ∀ (Λ : ℝ),
    1 ≤ Λ →
      ∀ (Z : ℝ) (n : Ideal (𝓞 K)) (Ylo Zhi : ℝ),
        n ≠ ⊥ →
          0 < Z →
            Ylo ≤ Z / Λ → Λ * Z ≤ Zhi → ‖qsInnerTail K H Z n Ylo Zhi‖ ≤ CtailO * ((qsDivisors n).card : ℝ) * Λ ^ (-((A : ℝ) - 1))),
    ∀ (CI : ℝ),
    ∀ (hCI : 0 < CI),
    ∀ (Cdiv : ℝ),
    ∀ (hCdiv : 0 < Cdiv),
    let CO : ℝ := 4 * CI * Cdiv * CtailO;
    ∀ (M : ℝ),
    ∀ (n : ℝ),
    ∀ (κ : ℝ),
    ∀ (𝔮 : Ideal (𝓞 K)),
    ∀ (cols : Finset (Ideal (𝓞 K))),
    ∀ (hn : 1 ≤ n),
    let X : ℝ := M * n;
    let Λ : ℝ := X ^ η;
    ∀ (hMpos : 0 < M),
    ∀ (hκpos : 0 < κ),
    ∀ (hXpos : 0 < X),
    ∀ (hX : 1 ≤ X),
    ∀ (hΛ : 1 ≤ Λ),
    ∀ (hΛpos : 0 < Λ),
    ∀ (hq0 : 𝔮 ≠ ⊥),
    ∀ (hqNpos : 0 < qsN 𝔮),
    ∀ (hsfCount : ↑(qsSqfUpTo κ 𝔮).card ≤ CI * κ ^ (2 : ℝ)),
    ∀ (hpowProd : κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (4 : ℝ)),
    ∀ (hX4m8 : X ^ (4 : ℝ) * X ^ (-8 : ℝ) = X ^ (-4 : ℝ)),
    ∀ (hΛdec : Λ ^ (-((A : ℝ) - 1)) ≤ X ^ (-8 : ℝ)),
    ∀ (hNqcdBound : ∀ (c d : Ideal (𝓞 K)),
    c ∈ cols → d ∈ cols → c ≠ ⊥ → d ≠ ⊥ → ↑(qsDivisors (𝔮 * (c * d))).card ≤ Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ)),
    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),
    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), ‖(qsPairChar F c d).idealValue I‖ ≤ 1),
    ∀ (c : Ideal (𝓞 K)),
    ∀ (d : Ideal (𝓞 K)),
    ∀ (hc : c ∈ cols),
    ∀ (hd : d ∈ cols),
    ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ ≤ CO * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
  classical
  intro F W η A H CtailO hCtailO hinnerO CI
  intro hCI Cdiv hCdiv CO M n κ 𝔮 cols
  intro hn X Λ hMpos hκpos hXpos hX hΛ hΛpos
  intro hq0 hqNpos hsfCount hpowProd hX4m8 hΛdec hNqcdBound hcolNormPos hcharNorm
  intro c d hc hd
  have hc0 := hcolNormPos c hc
  have hd0 := hcolNormPos d hd
  have hqcd0 : 𝔮 * (c * d) ≠ ⊥ := mul_ne_zero hq0 (mul_ne_zero hc0 hd0)
  let χ := qsPairChar F c d
  let B : ℝ := CtailO * ((qsDivisors (𝔮 * (c * d))).card : ℝ) *
    Λ ^ (-((A : ℝ) - 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hterm (a : Ideal (𝓞 K)) (ha : a ∈ qsSqfUpTo κ 𝔮) :
      ‖χ.idealValue a * qsInnerTail K H (Real.sqrt (M / qsN a))
        (𝔮 * (c * d)) (Real.sqrt (M / qsN a) / Λ)
        (Λ * Real.sqrt (M / qsN a))‖ ≤ B := by
    have ha0 : a ≠ ⊥ := by
      unfold qsSqfUpTo at ha
      simp only [Finset.mem_filter] at ha
      exact ha.2.1
    have hNa : 1 ≤ qsN a := QSC3.one_le_qsN ha0
    have hZ : 0 < Real.sqrt (M / qsN a) := by
      apply Real.sqrt_pos.2
      exact div_pos hMpos (lt_of_lt_of_le zero_lt_one hNa)
    have htail := hinnerO Λ hΛ (Real.sqrt (M / qsN a)) (𝔮 * (c * d))
      (Real.sqrt (M / qsN a) / Λ) (Λ * Real.sqrt (M / qsN a))
      hqcd0 hZ le_rfl le_rfl
    calc
      _ = ‖χ.idealValue a‖ *
          ‖qsInnerTail K H (Real.sqrt (M / qsN a)) (𝔮 * (c * d))
            (Real.sqrt (M / qsN a) / Λ) (Λ * Real.sqrt (M / qsN a))‖ := norm_mul _ _
      _ ≤ 1 * (CtailO * (qsDivisors (𝔮 * (c * d))).card *
            Λ ^ (-((A : ℝ) - 1)) ) :=
        mul_le_mul (hcharNorm c d hc hd a) htail (norm_nonneg _) (by positivity)
      _ = B := by dsimp [B, χ]; ring
  have hOrigRaw :
      ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ ≤
        (qsSqfUpTo κ 𝔮).card * B := by
    unfold qsOrigKernel
    exact qsC3CancelAux_qs_norm_finset_sum_bound_C3d (qsSqfUpTo κ 𝔮)
      (fun a => (qsPairChar F c d).idealValue a *
        qsInnerTail K H (Real.sqrt (M / qsN a)) (𝔮 * (c * d))
          (Real.sqrt (M / qsN a) / Λ) (Λ * Real.sqrt (M / qsN a)))
      B hB (by simpa [χ] using hterm)
  have hBbound : B ≤ CtailO * Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)) := by
    have hcard := hNqcdBound c d hc hd hc0 hd0
    have hcard' : CtailO * ((qsDivisors (𝔮 * (c * d))).card : ℝ) ≤
        CtailO * (Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard (le_of_lt hCtailO)
    calc
      B = (CtailO * ((qsDivisors (𝔮 * (c * d))).card : ℝ)) *
            Λ ^ (-((A : ℝ) - 1)) := by dsimp [B]
      _ ≤ (CtailO * (Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ))) *
            Λ ^ (-((A : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard' (Real.rpow_nonneg (le_of_lt hΛpos) _)
      _ ≤ CtailO * (Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ)) * X ^ (-(8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hΛdec (by positivity)
      _ = CtailO * Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)) := by ring
  calc
    _ ≤ (qsSqfUpTo κ 𝔮).card * B := hOrigRaw
    _ ≤ (CI * κ ^ (2 : ℝ)) *
          (CtailO * Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)) ) :=
      mul_le_mul hsfCount hBbound (by positivity) (by positivity)
    _ = CO * qsN 𝔮 * (κ ^ (2 : ℝ) * n ^ (2 : ℝ)) * X ^ (-(8 : ℝ)) := by
      dsimp [CO]
      ring
    _ ≤ CO * qsN 𝔮 * X ^ (4 : ℝ) * X ^ (-(8 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowProd (by positivity)) (Real.rpow_nonneg (le_of_lt hXpos) _)
    _ = CO * qsN 𝔮 * (X ^ (4 : ℝ) * X ^ (-(8 : ℝ))) := by ring
    _ = CO * qsN 𝔮 * X ^ (-(4 : ℝ)) := by rw [hX4m8]
    _ ≤ CO * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) (by positivity)

end ArtinPrimitiveRoots.A2
