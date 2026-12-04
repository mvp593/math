import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3TailOrig
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3TailDual
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3TailHigh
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
/-- C3d (IMPL): rapid tails (both inner tails and the dual high-core kernel), under the margin
`N𝔮 n² (Mn)^θ ≤ κ M`. -/
theorem qs_tails_C3d [IsTotallyComplex K] (F : QSFamily m qS)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥) (W : ℝ → ℝ) (hW : IsCapWeight W)
    (θ : ℝ) (hθ : 0 < θ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ : ℝ) (𝔮 : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ),
        1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → QSBlockCols m qS 𝔮 n cols →
        qsN 𝔮 * n ^ 2 * (M * n) ^ θ ≤ κ * M →
        ‖qsPairSum cols z (fun c d =>
            qsDualKernel (qsInnerTail K) F W M κ ((M * n) ^ η) n 𝔮 c d -
              qsOrigKernel (qsInnerTail K) F W M κ ((M * n) ^ η) 𝔮 c d +
              qsDualHighKernel F W M κ 𝔮 c d)‖ ≤
          C * qsN 𝔮 ^ 8 * (M * n) ^ (-1 : ℝ) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  let R : ℝ := 9 / η + 9 / θ + 10
  obtain ⟨A, hRA⟩ := exists_nat_gt R
  have hRA' : R < (A : ℝ) := by exact_mod_cast hRA
  have hRη : 8 / η + 1 < R := by
    dsimp [R]
    have hηi : 0 < 1 / η := one_div_pos.mpr hη
    have hθi : 0 < 1 / θ := one_div_pos.mpr hθ
    have hpos9θ : 0 < 9 / θ := div_pos (by norm_num) hθ
    have heq : 9 / η = 8 / η + 1 / η := by ring
    rw [heq]
    linarith
  have hRθ : 8 / θ < R := by
    dsimp [R]
    have hηi : 0 < 1 / η := one_div_pos.mpr hη
    have hθi : 0 < 1 / θ := one_div_pos.mpr hθ
    have hpos9η : 0 < 9 / η := div_pos (by norm_num) hη
    have heq : 9 / θ = 8 / θ + 1 / θ := by ring
    rw [heq]
    linarith
  have hηA₀ : 8 / η + 1 < (A : ℝ) := lt_trans hRη hRA'
  have hθA₀ : 8 / θ < (A : ℝ) := lt_trans hRθ hRA'
  have hηmul := mul_lt_mul_of_pos_left hηA₀ hη
  have hθmul := mul_lt_mul_of_pos_left hθA₀ hθ
  have hηcancel : η * (8 / η) = 8 := by
    calc
      η * (8 / η) = (η / η) * 8 := by ring
      _ = 8 := by rw [div_self (ne_of_gt hη), one_mul]
  have hθcancel : θ * (8 / θ) = 8 := by
    calc
      θ * (8 / θ) = (θ / θ) * 8 := by ring
      _ = 8 := by rw [div_self (ne_of_gt hθ), one_mul]
  have hηL : 8 ≤ η * ((A : ℝ) - 1) := by nlinarith [hηmul, hηcancel]
  have hθA : 8 ≤ θ * (A : ℝ) := by nlinarith [hθmul, hθcancel]
  have hA2 : 2 ≤ A := by
    have hRbig : 10 ≤ R := by
      dsimp [R]
      have hηi : 0 < 9 / η := div_pos (by norm_num) hη
      have hθi : 0 < 9 / θ := div_pos (by norm_num) hθ
      linarith
    have : (2 : ℝ) ≤ (A : ℝ) := by linarith [hRA', hRbig]
    exact_mod_cast this
  have hAε : 1 + 1 ≤ (A : ℝ) := by exact_mod_cast hA2
  let H : ℝ → ℂ := fun y => (W (y ^ 2) : ℂ)
  let G : ℝ → ℂ := fun y => qsTransform K (fun x => (W x : ℂ)) (y ^ 2)
  have hHQS : IsQSWeight H := qsC3CancelAux_capSquare_isQSWeight_C3d W hW
  obtain ⟨CdirO, hCdirO, hdirO⟩ := qsC3CancelAux_capSquare_decay_C3d W hW A
  obtain ⟨CdualO, hCdualO, hdualO⟩ :=
    qsC3CancelAux_qs_transform_decay_C3d (K := K) H hHQS A (1 / 8) (by norm_num)
  obtain ⟨Ctw, hCtw, htwdec⟩ :=
    qsC3CancelAux_qs_transform_decay_C3d (K := K) (fun x => (W x : ℂ)) hW.1 A (1 / 8) (by norm_num)
  obtain ⟨CdualD, hCdualD, hdualD⟩ :=
    qsC3CancelAux_caseB_doubleTransform_decay_C3d (K := K) (fun x => (W x : ℂ)) hW.1 A
  have hdirD : ∀ y : ℝ, 1 ≤ y → ‖G y‖ ≤ Ctw * y ^ (-(A : ℝ)) := by
    intro y hy
    have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
    have h := htwdec (y ^ 2) hy2
    have hpow : (y ^ 2) ^ (-(A : ℝ)) ≤ y ^ (-(A : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos (by linarith : 0 < y)
      · nlinarith [sq_nonneg (y - 1)]
      · exact neg_nonpos.mpr (Nat.cast_nonneg A)
    calc
      ‖G y‖ ≤ Ctw * (y ^ 2) ^ (-(A : ℝ)) := by simpa [G] using h
      _ ≤ Ctw * y ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hpow (le_of_lt hCtw)
  obtain ⟨CtailO, hCtailO, hinnerO⟩ :=
    qsC3CancelAux_qs_innerTail_bound_C3d (K := K) H CdualO CdirO A 1
      hCdualO hCdirO (by norm_num) hAε hA2 hdualO hdirO
  obtain ⟨CtailD, hCtailD, hinnerD⟩ :=
    qsC3CancelAux_qs_innerTail_bound_C3d (K := K) G CdualD Ctw A 1
      hCdualD hCtw (by norm_num) hAε hA2 hdualD hdirD
  obtain ⟨Ctrans, hCtrans, htransDec⟩ :=
    qsC3CancelAux_qs_transform_decay_quarter_C3d (K := K) (fun x => (W x : ℂ)) hW.1 A
  obtain ⟨CI, hCI, hcount⟩ := qs_ideal_count_M1 (K := K) 1 (by norm_num)
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := qs_divisor_bound_M1 (K := K) 1 (by norm_num)
  have hnormTsum : 0 ≤ ∑' I : Ideal (𝓞 K),
      ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + 1) I := by
    apply tsum_nonneg
    intro I
    dsimp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
    split_ifs <;> positivity
  have hChigh : 0 < qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 := by
    dsimp [qsC3CancelAux_qsHigh_tail_constant_C3d]
    linarith
  let CO : ℝ := 4 * CI * Cdiv * CtailO
  let CD : ℝ := 4 * CI * Cdiv ^ 2 * CtailD
  let CH : ℝ := Cdiv * qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 ^ A
  let Cker : ℝ := CO + CD + CH + 1
  let Ccols : ℝ := CI * (2 : ℝ) ^ (2 : ℝ)
  let C : ℝ := Cker * Ccols
  have hCker : 0 < Cker := by dsimp [Cker, CO, CD, CH]; positivity
  have hCcols : 0 < Ccols := by dsimp [Ccols]; positivity
  refine ⟨C, by dsimp [C]; exact mul_pos hCker hCcols, ?_⟩
  intro M n κ 𝔮 cols z hn hκ hM hcols hmargin
  let X : ℝ := M * n
  let Λ : ℝ := X ^ η
  have hMpos : 0 < M := by nlinarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκleM : κ ≤ M := by nlinarith
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX : 1 ≤ X := by dsimp [X]; nlinarith
  have hnX : n ≤ X := by dsimp [X]; nlinarith
  have hMleX : M ≤ X := by
    dsimp [X]
    calc
      M = M * 1 := by ring
      _ ≤ M * n := mul_le_mul_of_nonneg_left hn (le_of_lt hMpos)
  have hκX : κ ≤ X := le_trans hκleM hMleX
  have hΛ : 1 ≤ Λ := by
    dsimp [Λ]
    exact Real.one_le_rpow hX hη.le
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hq0 : 𝔮 ≠ ⊥ := by
    intro hqbot
    have hqzero : 𝔮 = 0 := by simpa using hqbot
    exact (Squarefree.ne_zero hcols.1) hqzero
  have hqN : 1 ≤ qsN 𝔮 := QSC3.one_le_qsN hq0
  have hqNpos : 0 < qsN 𝔮 := lt_of_lt_of_le zero_lt_one hqN
  have hdivBound (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
      ((qsDivisors I).card : ℝ) ≤ Cdiv * qsN I := by
    have h := hdiv I hI
    simpa [qsN, Real.rpow_one] using h
  have hsfCount : ((qsSqfUpTo κ 𝔮).card : ℝ) ≤ CI * κ ^ (2 : ℝ) := by
    have h := qsC3CancelAux_qs_sqfUpTo_card_bound_C3d (K := K) CI 1 hcount (by norm_num) κ hκ 𝔮
    have hexp : (1 + 1 : ℝ) = 2 := by norm_num
    rw [hexp] at h
    exact h
  have hsfCountTop : ((qsSqfUpTo κ (⊤ : Ideal (𝓞 K))).card : ℝ) ≤ CI * κ ^ (2 : ℝ) := by
    have h := qsC3CancelAux_qs_sqfUpTo_card_bound_C3d (K := K) CI 1 hcount (by norm_num) κ hκ
      (⊤ : Ideal (𝓞 K))
    have hexp : (1 + 1 : ℝ) = 2 := by norm_num
    rw [hexp] at h
    exact h
  have hcolsCount : (cols.card : ℝ) ≤ Ccols * n ^ (2 : ℝ) := by
    have h := qsC3CancelAux_qs_block_cols_card_bound_C3d (K := K) CI 1 hcount (by norm_num)
      n hn 𝔮 cols hcols
    have hexp : (1 + 1 : ℝ) = 2 := by norm_num
    rw [hexp] at h
    simpa [Ccols] using h
  have hcolumn (c : Ideal (𝓞 K)) (hc : c ∈ cols) :
      QSAdm m qS c ∧ IsCoprime c 𝔮 ∧ n < qsN c ∧ qsN c ≤ 2 * n :=
    hcols.2.2.1 c hc
  have hcdNorm (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      n ^ (2 : ℝ) ≤ qsN (c * d) ∧ qsN (c * d) ≤ 4 * n ^ (2 : ℝ) := by
    have hcNlow := (hcolumn c hc).2.2.1
    have hdNlow := (hcolumn d hd).2.2.1
    have hcNhigh := (hcolumn c hc).2.2.2
    have hdNhigh := (hcolumn d hd).2.2.2
    have hmul : qsN (c * d) = qsN c * qsN d := by simp [qsN, map_mul]
    have hnPow : n ^ (2 : ℝ) = n ^ 2 := Real.rpow_natCast n 2
    constructor
    · rw [hnPow, hmul]
      have h := mul_le_mul_of_nonneg hcNlow.le hdNlow.le (by linarith) (by linarith)
      nlinarith
    · rw [hmul, hnPow]
      have h := mul_le_mul_of_nonneg hcNhigh hdNhigh (by positivity) (by positivity)
      nlinarith
  have hcdNormNat (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      n ^ 2 ≤ qsN (c * d) ∧ qsN (c * d) ≤ 4 * n ^ 2 := by
    have hnPow : n ^ (2 : ℝ) = n ^ 2 := Real.rpow_natCast n 2
    constructor
    · calc
        n ^ 2 = n ^ (2 : ℝ) := hnPow.symm
        _ ≤ qsN (c * d) := (hcdNorm c d hc hd).1
    · calc
        qsN (c * d) ≤ 4 * n ^ (2 : ℝ) := (hcdNorm c d hc hd).2
        _ = 4 * n ^ 2 := by rw [hnPow]
  have hpowκ2 : κ ^ (2 : ℝ) ≤ X ^ (2 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hκpos) hκX (by norm_num)
  have hpowN2 : n ^ (2 : ℝ) ≤ X ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hnX (by norm_num)
  have hpowProd : κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (4 : ℝ) := by
    calc
      κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (2 : ℝ) * X ^ (2 : ℝ) :=
        mul_le_mul hpowκ2 hpowN2 (by positivity) (by positivity)
      _ = X ^ (4 : ℝ) := by
        rw [← Real.rpow_add hXpos]
        congr 1
        norm_num
  have hX4m8 : X ^ (4 : ℝ) * X ^ (-(8 : ℝ)) = X ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hX5m8 : X ^ (5 : ℝ) * X ^ (-(8 : ℝ)) = X ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hΛdec : Λ ^ (-((A : ℝ) - 1)) ≤ X ^ (-(8 : ℝ)) := by
    have hpowEq : Λ ^ (-((A : ℝ) - 1)) =
        X ^ (-(η * ((A : ℝ) - 1))) := by
      dsimp [Λ]
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      ring
    rw [hpowEq]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith [hηL])
  have hNqcdBound (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols)
      (hc0 : c ≠ ⊥) (hd0 : d ≠ ⊥) :
      ((qsDivisors (𝔮 * (c * d))).card : ℝ) ≤ Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ) := by
    have hqcd0 : 𝔮 * (c * d) ≠ ⊥ := mul_ne_zero hq0 (mul_ne_zero hc0 hd0)
    have hNormMul : qsN (𝔮 * (c * d)) = qsN 𝔮 * qsN (c * d) := by
      simp [qsN, map_mul]
    calc
      ((qsDivisors (𝔮 * (c * d))).card : ℝ) ≤ Cdiv * qsN (𝔮 * (c * d)) :=
        hdivBound _ hqcd0
      _ = Cdiv * (qsN 𝔮 * qsN (c * d)) := by rw [hNormMul]
      _ ≤ Cdiv * (qsN 𝔮 * (4 * n ^ (2 : ℝ))) := by
        gcongr
        exact (hcdNorm c d hc hd).2
      _ = Cdiv * qsN 𝔮 * 4 * n ^ (2 : ℝ) := by ring
  have hDivCD (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols)
      (hc0 : c ≠ ⊥) (hd0 : d ≠ ⊥) :
      ((qsDivisors (c * d)).card : ℝ) ≤ Cdiv * 4 * n ^ (2 : ℝ) := by
    calc
      ((qsDivisors (c * d)).card : ℝ) ≤ Cdiv * qsN (c * d) := hdivBound _ (mul_ne_zero hc0 hd0)
      _ ≤ Cdiv * (4 * n ^ (2 : ℝ)) := by gcongr; exact (hcdNorm c d hc hd).2
      _ = Cdiv * 4 * n ^ (2 : ℝ) := by ring
  have hDivQ : ((qsDivisors 𝔮).card : ℝ) ≤ Cdiv * qsN 𝔮 := hdivBound 𝔮 hq0
  have hcolNormPos (c : Ideal (𝓞 K)) (hc : c ∈ cols) : c ≠ ⊥ := by
    intro hc0
    have hcn := (hcolumn c hc).2.2.1
    have hnorm0 : qsN c = 0 := by simp [qsN, hc0]
    rw [hnorm0] at hcn
    linarith [hn]
  have hmulNorm (c d : Ideal (𝓞 K)) : qsN (c * d) = qsN c * qsN d := by
    simp [qsN, map_mul]
  have hcharNorm (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols)
      (I : Ideal (𝓞 K)) :
      ‖(qsPairChar F c d).idealValue I‖ ≤ 1 := by
    apply qsC3CancelAux_qs_idealValue_norm_le_one_C3d
    exact qsC3CancelAux_qs_pairChar_sq_C3d F (hcolumn c hc).1 (hcolumn d hd).1
  have hneDiv (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
      {e : Ideal (𝓞 K)} (he : e ∈ qsDivisors I) : e ≠ ⊥ := by
    intro hebot
    have hediv : e ∣ I := by
      unfold qsDivisors at he
      exact (Finset.mem_filter.mp he).2
    have hbotdiv : (⊥ : Ideal (𝓞 K)) ∣ I := by simpa [hebot] using hediv
    exact hI (le_bot_iff.mp (Ideal.dvd_iff_le.mp hbotdiv))
  have heNormLe (e : Ideal (𝓞 K)) (he : e ∈ qsDivisors 𝔮) : qsN e ≤ qsN 𝔮 := by
    have hediv : e ∣ 𝔮 := by
      unfold qsDivisors at he
      exact (Finset.mem_filter.mp he).2
    have hnormQ : 0 < Ideal.absNorm 𝔮 := by
      apply Nat.pos_iff_ne_zero.mpr
      intro hz
      exact hq0 (Ideal.absNorm_eq_zero_iff.mp hz)
    have hdvd : Ideal.absNorm e ∣ Ideal.absNorm 𝔮 := map_dvd Ideal.absNorm hediv
    have hle : Ideal.absNorm e ≤ Ideal.absNorm 𝔮 := Nat.le_of_dvd hnormQ hdvd
    exact_mod_cast hle
  have hOrigPairBound (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ ≤
        CO * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
    exact qs_c3_tail_pair_orig F W η A CtailO hCtailO hinnerO CI hCI Cdiv hCdiv M n κ 𝔮 cols hn hMpos hκpos hXpos hX hΛ hΛpos hq0 hqNpos hsfCount hpowProd hX4m8 hΛdec hNqcdBound hcolNormPos hcharNorm c d hc hd
  have hDualPairBound (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ ≤
        CD * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
    exact qs_c3_tail_pair_dual F W η A CtailD hCtailD hinnerD CI hCI Cdiv hCdiv M n κ 𝔮 cols hn hMpos hκpos hXpos hMleX hΛ hΛpos hq0 hqNpos hsfCountTop hcdNormNat hpowProd hX5m8 hΛdec hDivCD hDivQ hcolNormPos hcharNorm hneDiv c d hc hd
  have hRge10 : 10 ≤ R := by
    dsimp [R]
    have hηp : 0 < 9 / η := div_pos (by norm_num) hη
    have hθp : 0 < 9 / θ := div_pos (by norm_num) hθ
    linarith
  have hAgt2 : (2 : ℝ) < (A : ℝ) := by linarith [hRA', hRge10]
  have hXθpos : 0 < X ^ θ := Real.rpow_pos_of_pos hXpos θ
  have hXθ : 1 ≤ X ^ θ := Real.one_le_rpow hX hθ.le
  have hmarginX : qsN 𝔮 * n ^ 2 * X ^ θ ≤ κ * M := by simpa [X] using hmargin
  have hHighPairBound (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      ‖qsDualHighKernel F W M κ 𝔮 c d‖ ≤ CH * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
    exact qs_c3_tail_pair_high F W θ A hθA hA2 Ctrans hCtrans htransDec Cdiv hCdiv hChigh M n κ 𝔮 cols hn hκ hMpos hκpos hXpos hX hMleX hκX hq0 hqNpos hcdNormNat hDivQ hcolNormPos hcharNorm hneDiv heNormLe hAgt2 hXθpos hXθ hmarginX c d hc hd
  let Φ : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun c d =>
    qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d -
      qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d +
      qsDualHighKernel F W M κ 𝔮 c d
  have hE : 0 ≤ Cker * qsN 𝔮 * X ^ (-(3 : ℝ)) := by positivity
  have hPoint : ∀ c ∈ cols, ∀ d ∈ cols, ‖Φ c d‖ ≤ Cker * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
    intro c hc d hd
    have hnormsum : ‖Φ c d‖ ≤
        (‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ +
          ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖) +
          ‖qsDualHighKernel F W M κ 𝔮 c d‖ := by
      dsimp [Φ]
      calc
        _ ≤ ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d -
              qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ +
              ‖qsDualHighKernel F W M κ 𝔮 c d‖ := norm_add_le _ _
        _ ≤ (‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ +
              ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖) +
              ‖qsDualHighKernel F W M κ 𝔮 c d‖ := by
          calc
            _ = ‖qsDualHighKernel F W M κ 𝔮 c d‖ +
                  ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d -
                    qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ := by ring
            _ ≤ ‖qsDualHighKernel F W M κ 𝔮 c d‖ +
                  (‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ +
                    ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖) :=
              add_le_add_right (norm_sub_le _ _) _
            _ = _ := by ring
    have hterms :
        (‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ +
          ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖) +
          ‖qsDualHighKernel F W M κ 𝔮 c d‖ ≤
        (CD + CO + CH) * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
      calc
        _ ≤ (CD * qsN 𝔮 * X ^ (-(3 : ℝ)) +
              CO * qsN 𝔮 * X ^ (-(3 : ℝ))) +
              CH * qsN 𝔮 * X ^ (-(3 : ℝ)) := by
          gcongr
          · exact hDualPairBound c d hc hd
          · exact hOrigPairBound c d hc hd
          · exact hHighPairBound c d hc hd
        _ = (CD + CO + CH) * qsN 𝔮 * X ^ (-(3 : ℝ)) := by ring
    have hsumcoef : CD + CO + CH ≤ Cker := by
      dsimp [Cker]
      nlinarith
    calc
      ‖Φ c d‖ ≤ (CD + CO + CH) * qsN 𝔮 * X ^ (-(3 : ℝ)) := hnormsum.trans hterms
      _ ≤ Cker * qsN 𝔮 * X ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsumcoef (by positivity))
          (Real.rpow_nonneg (by positivity) _)
  have hPair := qsC3CancelAux_qs_pairSum_uniform_bound_C3d cols z Φ
      (Cker * qsN 𝔮 * X ^ (-(3 : ℝ))) hE hPoint
  have hcolsBound : (cols.card : ℝ) ≤ Ccols * X ^ (2 : ℝ) := by
    calc
      (cols.card : ℝ) ≤ Ccols * n ^ (2 : ℝ) := hcolsCount
      _ ≤ Ccols * X ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowN2 (by positivity)
  have henergy : 0 ≤ ∑ c ∈ cols, ‖z c‖ ^ 2 :=
    Finset.sum_nonneg fun c hc => sq_nonneg _
  have hX3m1 : X ^ (-(3 : ℝ)) * X ^ (2 : ℝ) = X ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hXpos]
    congr 1
    norm_num
  have hqpow : qsN 𝔮 ≤ qsN 𝔮 ^ 8 := by
    have hq7 : 1 ≤ qsN 𝔮 ^ 7 := one_le_pow₀ hqN
    calc
      qsN 𝔮 = qsN 𝔮 * 1 := by ring
      _ ≤ qsN 𝔮 * qsN 𝔮 ^ 7 :=
        mul_le_mul_of_nonneg_left hq7 (le_of_lt hqNpos)
      _ = qsN 𝔮 ^ 8 := by rw [pow_succ]; ring
  have hcoef : Cker * Ccols * qsN 𝔮 ≤ C * qsN 𝔮 ^ 8 := by
    calc
      Cker * Ccols * qsN 𝔮 = C * qsN 𝔮 := by dsimp [C]
      _ ≤ C * qsN 𝔮 ^ 8 := mul_le_mul_of_nonneg_left hqpow (by positivity)
  calc
    ‖qsPairSum cols z Φ‖ ≤
        (Cker * qsN 𝔮 * X ^ (-(3 : ℝ))) * (cols.card : ℝ) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := hPair
    _ ≤ (Cker * qsN 𝔮 * X ^ (-(3 : ℝ))) *
          (Ccols * X ^ (2 : ℝ)) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcolsBound (by positivity)) henergy
    _ = (Cker * Ccols * qsN 𝔮) *
          (X ^ (-(3 : ℝ)) * X ^ (2 : ℝ)) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by ring
    _ = (Cker * Ccols * qsN 𝔮) * X ^ (-(1 : ℝ)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by rw [hX3m1]
    _ ≤ (C * qsN 𝔮 ^ 8) * X ^ (-(1 : ℝ)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (le_of_lt hXpos) _)) henergy
    _ = C * qsN 𝔮 ^ 8 * X ^ (-(1 : ℝ)) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by ring
    _ = C * qsN 𝔮 ^ 8 * (M * n) ^ (-1 : ℝ) *
          ∑ c ∈ cols, ‖z c‖ ^ 2 := by dsimp [X]



end ArtinPrimitiveRoots.A2
