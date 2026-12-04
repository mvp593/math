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
theorem qs_c3_tail_pair_high [IsTotallyComplex K] :
    ∀ (F : QSFamily m qS),
    ∀ (W : ℝ → ℝ),
    ∀ (θ : ℝ),
    ∀ (A : ℕ),
    ∀ (hθA : 8 ≤ θ * (A : ℝ)),
    ∀ (hA2 : 2 ≤ A),
    ∀ (Ctrans : ℝ),
    ∀ (hCtrans : 0 < Ctrans),
    ∀ (htransDec : ∀ (y : ℝ), 1 / 4 ≤ y → ‖qsTransform K (fun x => (W x : ℂ)) y‖ ≤ Ctrans * y ^ (-(A : ℝ))),
    ∀ (Cdiv : ℝ),
    ∀ (hCdiv : 0 < Cdiv),
    ∀ (hChigh : 0 < qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1),
    let CH : ℝ := Cdiv * qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A;
    ∀ (M : ℝ),
    ∀ (n : ℝ),
    ∀ (κ : ℝ),
    ∀ (𝔮 : Ideal (𝓞 K)),
    ∀ (cols : Finset (Ideal (𝓞 K))),
    ∀ (hn : 1 ≤ n),
    ∀ (hκ : 1 ≤ κ),
    let X : ℝ := M * n;
    ∀ (hMpos : 0 < M),
    ∀ (hκpos : 0 < κ),
    ∀ (hXpos : 0 < X),
    ∀ (hX : 1 ≤ X),
    ∀ (hMleX : M ≤ X),
    ∀ (hκX : κ ≤ X),
    ∀ (hq0 : 𝔮 ≠ ⊥),
    ∀ (hqNpos : 0 < qsN 𝔮),
    ∀ (hcdNormNat : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → n ^ 2 ≤ qsN (c * d) ∧ qsN (c * d) ≤ 4 * n ^ 2),
    ∀ (hDivQ : ↑(qsDivisors 𝔮).card ≤ Cdiv * qsN 𝔮),
    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),
    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), ‖(qsPairChar F c d).idealValue I‖ ≤ 1),
    ∀ (hneDiv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ {e : Ideal (𝓞 K)}, e ∈ qsDivisors I → e ≠ ⊥),
    ∀ (heNormLe : ∀ e ∈ qsDivisors 𝔮, qsN e ≤ qsN 𝔮),
    ∀ (hAgt2 : 2 < (A : ℝ)),
    ∀ (hXθpos : 0 < X ^ θ),
    ∀ (hXθ : 1 ≤ X ^ θ),
    ∀ (hmarginX : qsN 𝔮 * n ^ 2 * X ^ θ ≤ κ * M),
    ∀ (c : Ideal (𝓞 K)),
    ∀ (d : Ideal (𝓞 K)),
    ∀ (hc : c ∈ cols),
    ∀ (hd : d ∈ cols),
    ‖qsDualHighKernel F W M κ 𝔮 c d‖ ≤ CH * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
  classical
  intro F W θ A hθA hA2 Ctrans hCtrans htransDec
  intro Cdiv hCdiv hChigh CH M n κ 𝔮 cols
  intro hn hκ X hMpos hκpos hXpos hX hMleX hκX
  intro hq0 hqNpos hcdNormNat hDivQ hcolNormPos hcharNorm hneDiv heNormLe hAgt2
  intro hXθpos hXθ hmarginX c d hc hd
  have hc0 := hcolNormPos c hc
  have hd0 := hcolNormPos d hd
  have hNcdpos : 0 < qsN (c * d) := by
    have hNcd := (hcdNormNat c d hc hd).1
    have hn2 : 0 < n ^ (2 : ℕ) := pow_pos (lt_of_lt_of_le zero_lt_one hn) 2
    exact lt_of_lt_of_le hn2 hNcd
  let χ := qsPairChar F c d
  let Bhigh : ℝ := X * qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A *
    X ^ (-(6 : ℝ))
  have hBhigh : 0 ≤ Bhigh := by dsimp [Bhigh]; positivity
  have hhighTerm (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      ‖(qsMu e : ℂ) * χ.idealValue e *
        ((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ) *
        qsHigh (qsTransform K (fun x => (W x : ℂ)))
          (qsN e * qsN (c * d) / M) κ ⊤ χ‖ ≤ Bhigh := by
    have he0 := hneDiv 𝔮 hq0 he
    have hNe : 1 ≤ qsN e := QSC3.one_le_qsN he0
    have hNePos : 0 < qsN e := lt_of_lt_of_le zero_lt_one hNe
    let Y : ℝ := qsN e * qsN (c * d) / M
    have hYpos : 0 < Y := by
      dsimp [Y]
      exact div_pos (mul_pos hNePos hNcdpos) hMpos
    have hYnum : qsN e * qsN (c * d) ≤ qsN 𝔮 * (4 * n ^ (2 : ℕ)) := by
      have hEe := heNormLe e he
      have hcd := (hcdNormNat c d hc hd).2
      exact mul_le_mul hEe hcd (by positivity) (by positivity)
    have hYleBase : Y ≤ (qsN 𝔮 * (4 * n ^ (2 : ℕ))) / M := by
      dsimp [Y]
      exact div_le_div_of_nonneg_right hYnum (le_of_lt hMpos)
    have hmargin4 : (qsN 𝔮 * (4 * n ^ (2 : ℕ))) * X ^ θ ≤ (4 * κ) * M := by
      calc
        (qsN 𝔮 * (4 * n ^ (2 : ℕ))) * X ^ θ = 4 * (qsN 𝔮 * n ^ (2 : ℕ) * X ^ θ) := by ring
        _ ≤ 4 * (κ * M) := mul_le_mul_of_nonneg_left hmarginX (by norm_num)
        _ = (4 * κ) * M := by ring
    have hYbound : Y ≤ (4 * κ) / (X ^ θ) := by
      calc
        Y ≤ (qsN 𝔮 * (4 * n ^ (2 : ℕ))) / M := hYleBase
        _ ≤ (4 * κ) / (X ^ θ) := by
          rw [div_le_div_iff₀ hMpos hXθpos]
          exact hmargin4
    have hYratio : Y / κ ≤ 4 / (X ^ θ) := by
      rw [div_le_div_iff₀ hκpos hXθpos]
      exact (le_div_iff₀ hXθpos).mp hYbound
    have hYK : Y ≤ 4 * κ := by
      calc
        Y ≤ (4 * κ) / (X ^ θ) := hYbound
        _ ≤ 4 * κ := div_le_self (by positivity) hXθ
    have hχ : ∀ I : Ideal (𝓞 K), ‖χ.idealValue I‖ ≤ 1 :=
      fun I => hcharNorm c d hc hd I
    have hAepsStrict : 1 + 1 < (A : ℝ) := by
      have heq : (1 + 1 : ℝ) = 2 := by norm_num
      rw [heq]
      exact hAgt2
    have hhigh := qsC3CancelAux_qsHigh_tail_bound_C3d (K := K)
      (qsTransform K (fun x => (W x : ℂ))) Ctrans A 1 (le_of_lt hCtrans)
      (by norm_num) hAepsStrict hA2 χ hχ Y κ hYpos hκ hYK htransDec
    have hhigh' :
        ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖ ≤
          qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * κ ^ 2 * (Y / κ) ^ A := by
      have hhigh₂ := hhigh
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at hhigh₂
      have hκpow : κ ^ (2 : ℝ) = κ ^ 2 := Real.rpow_natCast κ 2
      rw [hκpow] at hhigh₂
      exact hhigh₂
    have hratioPow := qsC3CancelAux_qs_high_ratio_pow_bound_C3d A θ X κ Y hX hXpos
      hκpos hκX (le_of_lt hYpos) hYratio hθA
    have hhighBound :
        ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖ ≤
          qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A *
            X ^ (-(6 : ℝ)) := by
      calc
        _ ≤ qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans *
              (κ ^ 2 * (Y / κ) ^ A) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hhigh'
        _ ≤ qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans *
              (4 ^ A * X ^ (-(6 : ℝ))) :=
            mul_le_mul_of_nonneg_left hratioPow (by positivity)
        _ = qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A *
              X ^ (-(6 : ℝ)) := by ring
    have hNsqrt : n ≤ Real.sqrt (qsN (c * d)) :=
      Real.le_sqrt_of_sq_le (hcdNormNat c d hc hd).1
    have hdenom : n ≤ qsN e * Real.sqrt (qsN (c * d)) := by
      have hNeN := QSC3.one_le_qsN he0
      calc
        n ≤ Real.sqrt (qsN (c * d)) := hNsqrt
        _ ≤ qsN e * Real.sqrt (qsN (c * d)) := by
          nlinarith [mul_le_mul_of_nonneg_right hNeN (Real.sqrt_nonneg (qsN (c * d)))]
    have hdenomPos : 0 < qsN e * Real.sqrt (qsN (c * d)) :=
      mul_pos hNePos (Real.sqrt_pos.2 hNcdpos)
    have hpref : M / (qsN e * Real.sqrt (qsN (c * d))) ≤ X := by
      have hpref₁ : M / (qsN e * Real.sqrt (qsN (c * d))) ≤ M / n := by
        rw [div_le_div_iff₀ hdenomPos (lt_of_lt_of_le zero_lt_one hn)]
        exact mul_le_mul_of_nonneg_left hdenom (le_of_lt hMpos)
      have hpref₂ : M / n ≤ X := by
        calc
          M / n ≤ M := div_le_self (le_of_lt hMpos) hn
          _ ≤ X := hMleX
      exact hpref₁.trans hpref₂
    have hscalarpos : 0 < M / (qsN e * Real.sqrt (qsN (c * d))) :=
      div_pos hMpos hdenomPos
    have hscalar : ‖((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ)‖ =
        M / (qsN e * Real.sqrt (qsN (c * d))) := by
      calc
        ‖((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ)‖ =
            |M / (qsN e * Real.sqrt (qsN (c * d)))| := Complex.norm_real _
        _ = M / (qsN e * Real.sqrt (qsN (c * d))) := abs_of_pos hscalarpos
    have hmu := QSC2.norm_qsMu_le e
    have hχe := hcharNorm c d hc hd e
    have hmulChar : ‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖ ≤ 1 :=
      mul_le_one₀ hmu (norm_nonneg _) hχe
    have hrem :
        (M / (qsN e * Real.sqrt (qsN (c * d)))) *
            ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖ ≤
          X * (qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A *
            X ^ (-(6 : ℝ))) :=
      mul_le_mul hpref hhighBound (by positivity) (by positivity)
    have hnormProduct :
        ‖(qsMu e : ℂ) * χ.idealValue e *
          ((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ) *
          qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖ =
        (‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖) *
          ((M / (qsN e * Real.sqrt (qsN (c * d)))) *
            ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖) := by
      calc
        _ = ‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖ *
            ‖((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ)‖ *
            ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖ := by
              simp only [norm_mul]
        _ = _ := by rw [hscalar]; ring
    calc
      _ = (‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖) *
            ((M / (qsN e * Real.sqrt (qsN (c * d)))) *
              ‖qsHigh (qsTransform K (fun x => (W x : ℂ))) Y κ ⊤ χ‖) := hnormProduct
      _ ≤ 1 * (X *
            (qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A *
              X ^ (-(6 : ℝ)))) := by
            exact mul_le_mul hmulChar hrem (by positivity) (by positivity)
      _ = Bhigh := by dsimp [Bhigh]; ring
  have hHighRaw :
      ‖qsDualHighKernel F W M κ 𝔮 c d‖ ≤ (qsDivisors 𝔮).card * Bhigh := by
    unfold qsDualHighKernel
    exact qsC3CancelAux_qs_norm_finset_sum_bound_C3d (qsDivisors 𝔮)
      (fun e => (qsMu e : ℂ) * χ.idealValue e *
        ((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ) *
        qsHigh (qsTransform K (fun x => (W x : ℂ)))
          (qsN e * qsN (c * d) / M) κ ⊤ χ)
      Bhigh hBhigh hhighTerm
  calc
    _ ≤ (qsDivisors 𝔮).card * Bhigh := hHighRaw
    _ ≤ (Cdiv * qsN 𝔮) * Bhigh :=
      mul_le_mul_of_nonneg_right hDivQ hBhigh
    _ = CH * qsN 𝔮 * (X * X ^ (-(6 : ℝ))) := by dsimp [CH, Bhigh]; ring
    _ = CH * qsN 𝔮 * X ^ (-(5 : ℝ)) := by
      have hXone : X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      have hX1m6 : X * X ^ (-(6 : ℝ)) = X ^ (-(5 : ℝ)) := by
        calc
          X * X ^ (-(6 : ℝ)) = X ^ (1 : ℝ) * X ^ (-(6 : ℝ)) :=
            congrArg (fun t : ℝ => t * X ^ (-(6 : ℝ))) hXone
          _ = X ^ ((1 : ℝ) + (-(6 : ℝ))) := by rw [← Real.rpow_add hXpos]
          _ = X ^ (-(5 : ℝ)) := by congr 1 <;> norm_num
      rw [hX1m6]
    _ ≤ CH * qsN 𝔮 * X ^ (-(3 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) (by positivity)

end ArtinPrimitiveRoots.A2
