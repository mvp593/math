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
theorem qs_c3_tail_pair_dual [IsTotallyComplex K] :
    ∀ (F : QSFamily m qS),
    ∀ (W : ℝ → ℝ),
    ∀ (η : ℝ),
    ∀ (A : ℕ),
    let G : ℝ → ℂ := fun y => qsTransform K (fun x => (W x : ℂ)) (y ^ 2);
    ∀ (CtailD : ℝ),
    ∀ (hCtailD : 0 < CtailD),
    ∀ (hinnerD : ∀ (Λ : ℝ),
    1 ≤ Λ →
      ∀ (Z : ℝ) (n : Ideal (𝓞 K)) (Ylo Zhi : ℝ),
        n ≠ ⊥ →
          0 < Z →
            Ylo ≤ Z / Λ → Λ * Z ≤ Zhi → ‖qsInnerTail K G Z n Ylo Zhi‖ ≤ CtailD * ((qsDivisors n).card : ℝ) * Λ ^ (-((A : ℝ) - 1))),
    ∀ (CI : ℝ),
    ∀ (hCI : 0 < CI),
    ∀ (Cdiv : ℝ),
    ∀ (hCdiv : 0 < Cdiv),
    let CD : ℝ := 4 * CI * Cdiv ^ 2 * CtailD;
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
    ∀ (hMleX : M ≤ X),
    ∀ (hΛ : 1 ≤ Λ),
    ∀ (hΛpos : 0 < Λ),
    ∀ (hq0 : 𝔮 ≠ ⊥),
    ∀ (hqNpos : 0 < qsN 𝔮),
    ∀ (hsfCountTop : ↑(qsSqfUpTo κ (⊤ : Ideal (𝓞 K))).card ≤ CI * κ ^ (2 : ℝ)),
    ∀ (hcdNormNat : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → n ^ 2 ≤ qsN (c * d) ∧ qsN (c * d) ≤ 4 * n ^ 2),
    ∀ (hpowProd : κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (4 : ℝ)),
    ∀ (hX5m8 : X ^ (5 : ℝ) * X ^ (-8 : ℝ) = X ^ (-3 : ℝ)),
    ∀ (hΛdec : Λ ^ (-((A : ℝ) - 1)) ≤ X ^ (-8 : ℝ)),
    ∀ (hDivCD : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → c ≠ ⊥ → d ≠ ⊥ → ↑(qsDivisors (c * d)).card ≤ Cdiv * 4 * n ^ (2 : ℝ)),
    ∀ (hDivQ : ↑(qsDivisors 𝔮).card ≤ Cdiv * qsN 𝔮),
    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),
    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), ‖(qsPairChar F c d).idealValue I‖ ≤ 1),
    ∀ (hneDiv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ {e : Ideal (𝓞 K)}, e ∈ qsDivisors I → e ≠ ⊥),
    ∀ (c : Ideal (𝓞 K)),
    ∀ (d : Ideal (𝓞 K)),
    ∀ (hc : c ∈ cols),
    ∀ (hd : d ∈ cols),
    ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ ≤ CD * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
  classical
  intro F W η A G CtailD hCtailD hinnerD CI
  intro hCI Cdiv hCdiv CD M n κ 𝔮 cols
  intro hn X Λ hMpos hκpos hXpos hMleX hΛ hΛpos
  intro hq0 hqNpos hsfCountTop hcdNormNat hpowProd hX5m8 hΛdec hDivCD hDivQ hcolNormPos
  intro hcharNorm hneDiv c d hc hd
  have hc0 := hcolNormPos c hc
  have hd0 := hcolNormPos d hd
  have hcd0 : c * d ≠ ⊥ := mul_ne_zero hc0 hd0
  have hNcdpos : 0 < qsN (c * d) := by
    have hn2 : 0 < n ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one hn) 2
    have hNlow := (hcdNormNat c d hc hd).1
    exact lt_of_lt_of_le hn2 hNlow
  let χ := qsPairChar F c d
  let S : Finset (Ideal (𝓞 K)) := qsSqfUpTo κ (⊤ : Ideal (𝓞 K))
  let Bcore : ℝ := CtailD * ((qsDivisors (c * d)).card : ℝ) *
    Λ ^ (-((A : ℝ) - 1))
  have hBcore : 0 ≤ Bcore := by dsimp [Bcore]; positivity
  have hcoreBound (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      ‖∑ a ∈ S, χ.idealValue a *
        qsInnerTail K G
          (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
          (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
          (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ ≤
        (S.card : ℝ) * Bcore := by
    have he0 := hneDiv 𝔮 hq0 he
    have hNe : 1 ≤ qsN e := QSC3.one_le_qsN he0
    have hNePos : 0 < qsN e := lt_of_lt_of_le zero_lt_one hNe
    have hterm (a : Ideal (𝓞 K)) (ha : a ∈ S) :
        ‖χ.idealValue a *
          qsInnerTail K G
            (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
            (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
            (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ ≤ Bcore := by
      have ha0 : a ≠ ⊥ := by
        change a ∈ qsSqfUpTo κ (⊤ : Ideal (𝓞 K)) at ha
        unfold qsSqfUpTo at ha
        exact (Finset.mem_filter.mp ha).2.1
      have hNa : 1 ≤ qsN a := QSC3.one_le_qsN ha0
      have hNaPos : 0 < qsN a := lt_of_lt_of_le zero_lt_one hNa
      have hden : 0 < M * qsN a := mul_pos hMpos hNaPos
      let Z : ℝ := Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))
      let Zc : ℝ := Real.sqrt (qsN e * n ^ 2 / (M * qsN a))
      have hargLow : qsN e * n ^ 2 / (M * qsN a) ≤
          qsN e * qsN (c * d) / (M * qsN a) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left (hcdNormNat c d hc hd).1 (by positivity)
        · exact hden.le
      have hZcZ : Zc ≤ Z := by
        dsimp [Z, Zc]
        exact Real.sqrt_le_sqrt hargLow
      have hnumHi : qsN e * qsN (c * d) ≤ qsN e * (4 * n ^ 2) := by
        exact mul_le_mul_of_nonneg_left (hcdNormNat c d hc hd).2 (by positivity)
      have hargHi : qsN e * qsN (c * d) / (M * qsN a) ≤
          4 * (qsN e * n ^ 2 / (M * qsN a)) := by
        calc
          qsN e * qsN (c * d) / (M * qsN a) ≤
              (qsN e * (4 * n ^ 2)) / (M * qsN a) :=
            div_le_div_of_nonneg_right hnumHi hden.le
          _ = 4 * (qsN e * n ^ 2 / (M * qsN a)) := by ring
      have hZupper : Z ≤ 2 * Zc := by
        dsimp [Z, Zc]
        calc
          Real.sqrt (qsN e * qsN (c * d) / (M * qsN a)) ≤
              Real.sqrt (4 * (qsN e * n ^ 2 / (M * qsN a))) :=
            Real.sqrt_le_sqrt hargHi
          _ = 2 * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
      have hZpos : 0 < Z := by
        dsimp [Z]
        apply Real.sqrt_pos.2
        exact div_pos (mul_pos hNePos hNcdpos) hden
      have hYlo : Zc / (2 * Λ) ≤ Z / Λ := by
        calc
          Zc / (2 * Λ) ≤ Z / (2 * Λ) :=
            div_le_div_of_nonneg_right hZcZ (by positivity)
          _ ≤ Z / Λ := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hZpos hΛpos]
      have hZhi : Λ * Z ≤ 2 * Λ * Zc := by
        calc
          Λ * Z ≤ Λ * (2 * Zc) := mul_le_mul_of_nonneg_left hZupper (le_of_lt hΛpos)
          _ = 2 * Λ * Zc := by ring
      have htail := hinnerD Λ hΛ Z (c * d) (Zc / (2 * Λ)) (2 * Λ * Zc)
        hcd0 hZpos hYlo hZhi
      calc
        _ = ‖χ.idealValue a‖ *
            ‖qsInnerTail K G Z (c * d) (Zc / (2 * Λ)) (2 * Λ * Zc)‖ := norm_mul _ _
        _ ≤ 1 * (CtailD * (qsDivisors (c * d)).card *
              Λ ^ (-((A : ℝ) - 1)) ) :=
          mul_le_mul (hcharNorm c d hc hd a) htail (norm_nonneg _) (by positivity)
        _ = Bcore := by dsimp [Bcore]; ring
    exact qsC3CancelAux_qs_norm_finset_sum_bound_C3d S
      (fun a => χ.idealValue a *
        qsInnerTail K G
          (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
          (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
          (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a))))
      Bcore hBcore hterm
  let Bdual : ℝ := X * (S.card : ℝ) * Bcore
  have hBdual : 0 ≤ Bdual := by dsimp [Bdual]; positivity
  have hNeGlobal (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      1 ≤ qsN e := QSC3.one_le_qsN (hneDiv 𝔮 hq0 he)
  have hNsqrt : n ≤ Real.sqrt (qsN (c * d)) := by
    have hn2 : n ^ 2 ≤ qsN (c * d) := (hcdNormNat c d hc hd).1
    exact Real.le_sqrt_of_sq_le hn2
  have hdenom (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      n ≤ qsN e * Real.sqrt (qsN (c * d)) := by
    have hNe := hNeGlobal e he
    calc
      n ≤ Real.sqrt (qsN (c * d)) := hNsqrt
      _ ≤ qsN e * Real.sqrt (qsN (c * d)) := by
        nlinarith [mul_le_mul_of_nonneg_right hNe (Real.sqrt_nonneg (qsN (c * d)))]
  have hdenomPos (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      0 < qsN e * Real.sqrt (qsN (c * d)) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (hNeGlobal e he)) (Real.sqrt_pos.2 hNcdpos)
  have hpref (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      M / (qsN e * Real.sqrt (qsN (c * d))) ≤ X := by
    have hdenomPos := hdenomPos e he
    have hpref₁ : M / (qsN e * Real.sqrt (qsN (c * d))) ≤ M / n := by
      rw [div_le_div_iff₀ hdenomPos (lt_of_lt_of_le zero_lt_one hn)]
      exact mul_le_mul_of_nonneg_left (hdenom e he) (le_of_lt hMpos)
    have hpref₂ : M / n ≤ X := by
      calc
        M / n ≤ M := div_le_self (le_of_lt hMpos) hn
        _ ≤ X := hMleX
    exact hpref₁.trans hpref₂
  have houter (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) :
      ‖(qsMu e : ℂ) * χ.idealValue e *
        ((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ) *
        (∑ a ∈ S, χ.idealValue a *
          qsInnerTail K G
            (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
            (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
            (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a))))‖ ≤ Bdual := by
    have hmu := QSC2.norm_qsMu_le e
    have hchar := hcharNorm c d hc hd e
    have hcore := hcoreBound e he
    have hscalarpos : 0 < M / (qsN e * Real.sqrt (qsN (c * d))) :=
      div_pos hMpos (hdenomPos e he)
    have hscalar : ‖((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ)‖ =
        M / (qsN e * Real.sqrt (qsN (c * d))) := by
      rw [Complex.norm_real]
      exact abs_of_pos hscalarpos
    calc
      _ = ‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖ *
            (M / (qsN e * Real.sqrt (qsN (c * d)))) *
            ‖∑ a ∈ S, χ.idealValue a *
              qsInnerTail K G
                (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
                (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
            (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ := by
            rw [norm_mul, norm_mul, norm_mul, hscalar]
      _ ≤ X * (S.card : ℝ) * Bcore := by
            have hstep1 : ‖(qsMu e : ℂ)‖ * ‖χ.idealValue e‖ ≤ 1 := by
              exact mul_le_one₀ hmu (norm_nonneg _) hchar
            calc
              _ ≤ 1 * (M / (qsN e * Real.sqrt (qsN (c * d)))) *
                    ‖∑ a ∈ S, χ.idealValue a *
                      qsInnerTail K G
                        (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
                        (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
                        (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hstep1 (by positivity)) (norm_nonneg _)
              _ ≤ X * (S.card : ℝ) * Bcore := by
                calc
                  _ ≤ 1 * X * ‖∑ a ∈ S, χ.idealValue a *
                        qsInnerTail K G
                          (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
                          (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
                          (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hpref e he) (by norm_num))
                      (norm_nonneg _)
                  _ ≤ X * ((S.card : ℝ) * Bcore) := by
                    calc
                      1 * X * ‖∑ a ∈ S, χ.idealValue a *
                            qsInnerTail K G
                              (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
                              (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
                              (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖
                        = X * ‖∑ a ∈ S, χ.idealValue a *
                            qsInnerTail K G
                              (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
                              (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
                              (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))‖ := by ring
                      _ ≤ X * ((S.card : ℝ) * Bcore) :=
                        mul_le_mul_of_nonneg_left hcore (by positivity)
                  _ = Bdual := by dsimp [Bdual]; ring
  have hDualRaw :
      ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ ≤
        (qsDivisors 𝔮).card * Bdual := by
    unfold qsDualKernel
    exact qsC3CancelAux_qs_norm_finset_sum_bound_C3d (qsDivisors 𝔮)
      (fun e => (qsMu e : ℂ) * χ.idealValue e *
        ((M / (qsN e * Real.sqrt (qsN (c * d))) : ℝ) : ℂ) *
        (∑ a ∈ S, χ.idealValue a *
          qsInnerTail K G
            (Real.sqrt (qsN e * qsN (c * d) / (M * qsN a))) (c * d)
            (Real.sqrt (qsN e * n ^ 2 / (M * qsN a)) / (2 * Λ))
            (2 * Λ * Real.sqrt (qsN e * n ^ 2 / (M * qsN a)))))
      Bdual hBdual houter
  have hBcoreBound : Bcore ≤ CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)) := by
    have hcard := hDivCD c d hc hd hc0 hd0
    have hcard' : CtailD * ((qsDivisors (c * d)).card : ℝ) ≤
        CtailD * (Cdiv * 4 * n ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard (le_of_lt hCtailD)
    calc
      Bcore = (CtailD * ((qsDivisors (c * d)).card : ℝ)) *
            Λ ^ (-((A : ℝ) - 1)) := by dsimp [Bcore]
      _ ≤ (CtailD * (Cdiv * 4 * n ^ (2 : ℝ))) *
            Λ ^ (-((A : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard' (Real.rpow_nonneg (le_of_lt hΛpos) _)
      _ ≤ CtailD * (Cdiv * 4 * n ^ (2 : ℝ)) * X ^ (-(8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hΛdec (by positivity)
      _ = CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)) := by ring
  have hDualMain :
      ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ ≤
        CD * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
    calc
      _ ≤ (qsDivisors 𝔮).card * Bdual := hDualRaw
      _ ≤ (Cdiv * qsN 𝔮) * (X * (S.card : ℝ) * Bcore) := by
        dsimp [Bdual]
        exact mul_le_mul_of_nonneg_right hDivQ hBdual
      _ ≤ (Cdiv * qsN 𝔮) * (X * (CI * κ ^ (2 : ℝ)) *
            (CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)))) := by
        have hcoreprod : (S.card : ℝ) * Bcore ≤
            (CI * κ ^ (2 : ℝ)) *
              (CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ))) :=
          mul_le_mul hsfCountTop hBcoreBound
            (by positivity) (by positivity)
        calc
          (Cdiv * qsN 𝔮) * (X * (S.card : ℝ) * Bcore) =
              (Cdiv * qsN 𝔮) * (X * ((S.card : ℝ) * Bcore)) := by ring
          _ ≤ (Cdiv * qsN 𝔮) *
                (X * ((CI * κ ^ (2 : ℝ)) *
                  (CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)))) ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcoreprod (by positivity)) (by positivity)
          _ = (Cdiv * qsN 𝔮) * (X * (CI * κ ^ (2 : ℝ)) *
                (CtailD * Cdiv * 4 * n ^ (2 : ℝ) * X ^ (-(8 : ℝ)))) := by ring
      _ = CD * qsN 𝔮 * (X * (κ ^ (2 : ℝ) * n ^ (2 : ℝ)) * X ^ (-(8 : ℝ))) := by
        dsimp [CD]
        ring
      _ ≤ CD * qsN 𝔮 * (X * X ^ (4 : ℝ) * X ^ (-(8 : ℝ))) := by
        gcongr
      _ = CD * qsN 𝔮 * (X ^ (5 : ℝ) * X ^ (-(8 : ℝ))) := by
        have hXmul4 : X * X ^ (4 : ℝ) = X ^ (5 : ℝ) := by
          have h4 : X ^ (4 : ℝ) = X ^ 4 := Real.rpow_natCast X 4
          have h5 : X ^ (5 : ℝ) = X ^ 5 := Real.rpow_natCast X 5
          rw [h4, h5]
          ring
        rw [hXmul4]
      _ = CD * qsN 𝔮 * X ^ (-(3 : ℝ)) := by rw [hX5m8]
  simpa [χ] using hDualMain

end ArtinPrimitiveRoots.A2
