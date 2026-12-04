import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part004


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

theorem qsC3CancelAux_qs_scaled_tsum_decay_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (CA : ℝ) (A : ℕ) (ε : ℝ)
    (hCA : 0 ≤ CA) (hε : 0 < ε) (hA : 1 + ε ≤ (A : ℝ))
    (hdec : ∀ y : ℝ, 1 ≤ y → ‖h y‖ ≤ CA * y ^ (-(A : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → X ≤ 1 →
      Summable (fun b : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        ‖h (qsN b.1 / X)‖) ∧
      ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, ‖h (qsN b.1 / X)‖ ≤ C * CA * X ^ A := by
  have hbase₀ : Summable
      (fun I : Ideal (𝓞 K) => ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) I) :=
    ArtinPrimitiveRoots.Hecke.summable_idealNormRpow (K := K) (by linarith)
  let S : ℝ := ∑' I : Ideal (𝓞 K),
    ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) I
  have hS : 0 ≤ S := by
    dsimp [S]
    exact tsum_nonneg fun I => by
      dsimp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
      split_ifs <;> positivity
  let C : ℝ := 1 + S
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro X hX hX1
  let base : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ := fun b =>
    ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) b.1
  let f : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ := fun b => ‖h (qsN b.1 / X)‖
  have hbase : Summable base := by
    dsimp [base]
    exact hbase₀.subtype {I : Ideal (𝓞 K) | I ≠ ⊥}
  let factor : ℝ := CA * X ^ A
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hpoint : ∀ b, f b ≤ factor * base b := by
    intro b
    have hn : 1 ≤ qsN b.1 := QSC3.one_le_qsN b.2
    have hnpos : 0 < qsN b.1 := lt_of_lt_of_le zero_lt_one hn
    have hratio : 1 ≤ qsN b.1 / X := by
      rw [one_le_div₀ hX]
      exact le_trans hX1 hn
    have hscale : (qsN b.1 / X) ^ (-(A : ℝ)) =
        X ^ (A : ℝ) * qsN b.1 ^ (-(A : ℝ)) := by
      calc
        (qsN b.1 / X) ^ (-(A : ℝ)) = (qsN b.1 / X)⁻¹ ^ (A : ℝ) :=
          Real.rpow_neg_eq_inv_rpow _ _
        _ = (X / qsN b.1) ^ (A : ℝ) := by congr 1 <;> field_simp
        _ = X ^ (A : ℝ) / qsN b.1 ^ (A : ℝ) :=
          Real.div_rpow (x := X) (y := qsN b.1) (by positivity) (by positivity) (A : ℝ)
        _ = X ^ (A : ℝ) * qsN b.1 ^ (-(A : ℝ)) := by
          rw [Real.rpow_neg hnpos.le]
          rw [div_eq_mul_inv]
    have hpowN : qsN b.1 ^ (-(A : ℝ)) ≤ qsN b.1 ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have hnormNat : Ideal.absNorm b.1 ≠ 0 := by
      intro hz
      exact b.2 (Ideal.absNorm_eq_zero_iff.mp hz)
    have hbaseEq : base b = qsN b.1 ^ (-(1 + ε)) := by
      dsimp [base, ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
      simp [qsN, hnormNat]
    calc
      f b ≤ CA * (qsN b.1 / X) ^ (-(A : ℝ)) := hdec _ hratio
      _ = factor * qsN b.1 ^ (-(A : ℝ)) := by
        dsimp [factor]
        rw [hscale]
        rw [Real.rpow_natCast]
        ac_rfl
      _ ≤ factor * qsN b.1 ^ (-(1 + ε)) :=
        mul_le_mul_of_nonneg_left hpowN hfactor
      _ = factor * base b := by rw [hbaseEq]
  have hmajor : Summable (fun b => factor * base b) := hbase.mul_left factor
  have hsum : Summable f := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hbaseSum : (∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, base b) ≤ S := by
    calc
      _ = ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
            ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) b.1 := by rfl
      _ ≤ S := by
        dsimp [S]
        exact hbase₀.tsum_subtype_le _ {I : Ideal (𝓞 K) | I ≠ ⊥} (fun I => by
          dsimp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
          split_ifs <;> positivity)
  have hsumBound : (∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, f b) ≤ factor * S := by
    calc
      _ ≤ ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, factor * base b :=
        hsum.tsum_le_tsum hpoint hmajor
      _ = factor * ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, base b := hbase.tsum_mul_left factor
      _ ≤ factor * S := mul_le_mul_of_nonneg_left hbaseSum hfactor
  constructor
  · simpa [f] using hsum
  · calc
      (∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, ‖h (qsN b.1 / X)‖) = ∑' b, f b := by rfl
      _ ≤ factor * S := hsumBound
      _ ≤ C * CA * X ^ A := by
        dsimp [factor, C]
        calc
          CA * X ^ A * S = S * (CA * X ^ A) := by ring
          _ ≤ (1 + S) * (CA * X ^ A) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (1 + S) * CA * X ^ A := by ring

set_option maxHeartbeats 1000000 in
theorem qsC3CancelAux_qs_innerTail_bound_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (Cdual Cdir : ℝ) (A : ℕ) (ε : ℝ)
    (hCdual : 0 < Cdual) (hCdir : 0 < Cdir) (hε : 0 < ε) (hAε : 1 + ε ≤ (A : ℝ))
    (hA2 : 2 ≤ A)
    (hdual : ∀ y : ℝ, 1 ≤ y →
      ‖qsTransform K h y‖ ≤ Cdual * y ^ (-(A : ℝ)))
    (hdir : ∀ y : ℝ, 1 ≤ y → ‖h y‖ ≤ Cdir * y ^ (-(A : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ (Z : ℝ) (n : Ideal (𝓞 K)) (Ylo Zhi : ℝ),
      n ≠ ⊥ → 0 < Z → Ylo ≤ Z / Λ → Λ * Z ≤ Zhi →
      ‖qsInnerTail K h Z n Ylo Zhi‖ ≤
        C * (qsDivisors n).card * Λ ^ (-((A : ℝ) - 1)) := by
  classical
  obtain ⟨Cd, hCd, hdualScale⟩ :=
    qsC3CancelAux_qs_scaled_tsum_decay_C3d (K := K) (qsTransform K h) Cdual A ε
      (le_of_lt hCdual) hε hAε hdual
  obtain ⟨Co, hCo, hdirScale⟩ :=
    qsC3CancelAux_qs_scaled_tsum_decay_C3d (K := K) h Cdir A ε
      (le_of_lt hCdir) hε hAε hdir
  let C : ℝ := 2 * (Cd * Cdual + Co * Cdir + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Λ hΛ
  intro Z n Ylo Zhi hn hZ hYlo hZhi
  let low := (qsDivisors n).filter (fun e => qsN e ≤ Ylo)
  let high := (qsDivisors n).filter (fun e => Zhi < qsN e)
  have hΛpos : 0 < Λ := by linarith
  have hdivisor_ne_bot {e : Ideal (𝓞 K)} (he : e ∈ qsDivisors n) : e ≠ ⊥ := by
    intro hebot
    have hdvd : e ∣ n := by
      classical
      unfold qsDivisors at he
      exact (Finset.mem_filter.mp he).2
    have hbotdiv : (⊥ : Ideal (𝓞 K)) ∣ n := by simpa [hebot] using hdvd
    exact hn (le_bot_iff.mp (Ideal.dvd_iff_le.mp hbotdiv))
  have hlowTerm : ∀ e ∈ low,
      ‖(qsMu e : ℂ) * ((Z / qsN e : ℝ) : ℂ) *
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
          qsTransform K h (Z * qsN b.1 / qsN e)‖ ≤
        (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) := by
    intro e he
    have helow := Finset.mem_filter.mp he
    have he0 := hdivisor_ne_bot helow.1
    have heN : 1 ≤ qsN e := QSC3.one_le_qsN he0
    let X : ℝ := qsN e / Z
    have hXpos : 0 < X := div_pos (lt_of_lt_of_le zero_lt_one heN) hZ
    have hXlim : X ≤ 1 / Λ := by
      dsimp [X]
      rw [div_le_iff₀ hZ]
      calc
        qsN e ≤ Z / Λ := le_trans helow.2 hYlo
        _ = (1 / Λ) * Z := by ring
    have hX1 : X ≤ 1 := le_trans hXlim ((div_le_one hΛpos).2 hΛ)
    obtain ⟨hsNorm, hsumNorm⟩ := hdualScale X hXpos hX1
    have hseries : Summable (fun b : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        qsTransform K h (Z * qsN b.1 / qsN e)) := by
      apply Summable.of_norm
      apply hsNorm.congr
      intro b
      have harg : qsN b.1 / X = Z * qsN b.1 / qsN e := by
        dsimp [X]
        field_simp
      rw [harg]
    have hsumNorm' :
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
          ‖qsTransform K h (Z * qsN b.1 / qsN e)‖ ≤ Cd * Cdual * X ^ A := by
      calc
        _ = ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
              ‖qsTransform K h (qsN b.1 / X)‖ := by
                apply tsum_congr
                intro b
                have harg : qsN b.1 / X = Z * qsN b.1 / qsN e := by
                  dsimp [X]
                  field_simp
                rw [harg]
        _ ≤ Cd * Cdual * X ^ A := hsumNorm
    have htsum :=
      (norm_tsum_le_tsum_norm hseries.norm).trans hsumNorm'
    have hscale : (Z / qsN e) * X ^ A = X ^ ((A : ℝ) - 1) := by
      have hZX : Z / qsN e = X⁻¹ := by dsimp [X]; field_simp
      have hinv : X⁻¹ = X ^ (-1 : ℝ) := by
        have h := Real.rpow_neg hXpos.le (1 : ℝ)
        simpa using h.symm
      calc
        (Z / qsN e) * X ^ A = X⁻¹ * X ^ (A : ℝ) := by
          rw [hZX, ← Real.rpow_natCast]
        _ = X ^ (-1 : ℝ) * X ^ (A : ℝ) := by rw [hinv]
        _ = X ^ ((A : ℝ) - 1) := by
          rw [← Real.rpow_add hXpos]
          congr 1
          ring
    have hA1 : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hposExp : 0 ≤ (A : ℝ) - 1 := by linarith
    have hpowΛ : X ^ ((A : ℝ) - 1) ≤ Λ ^ (-((A : ℝ) - 1)) := by
      have hpowX := Real.rpow_le_rpow hXpos.le hXlim hposExp
      have hpowInv : (1 / Λ) ^ ((A : ℝ) - 1) = Λ ^ (-((A : ℝ) - 1)) := by
        rw [Real.div_rpow (by norm_num) (le_of_lt hΛpos) ((A : ℝ) - 1), Real.one_rpow,
          Real.rpow_neg hΛpos.le]
        simpa [one_div]
      rw [hpowInv] at hpowX
      exact hpowX
    have hnormMu := QSC2.norm_qsMu_le e
    have hZNePos : 0 < Z / qsN e := div_pos hZ (lt_of_lt_of_le zero_lt_one heN)
    have hnormScalar : ‖((Z / qsN e : ℝ) : ℂ)‖ = Z / qsN e := by
      rw [Complex.norm_real]
      exact abs_of_pos hZNePos
    calc
      ‖(qsMu e : ℂ) * ((Z / qsN e : ℝ) : ℂ) *
          ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
            qsTransform K h (Z * qsN b.1 / qsN e)‖
        = ‖(qsMu e : ℂ)‖ * (Z / qsN e) *
            ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
              qsTransform K h (Z * qsN b.1 / qsN e)‖ := by
                rw [norm_mul, norm_mul, hnormScalar]
      _ ≤ 1 * (Z / qsN e) * (Cd * Cdual * X ^ A) := by
        calc
          ‖(qsMu e : ℂ)‖ * (Z / qsN e) *
              ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
                qsTransform K h (Z * qsN b.1 / qsN e)‖
            ≤ 1 * (Z / qsN e) *
                ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
                  qsTransform K h (Z * qsN b.1 / qsN e)‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hnormMu (by positivity)) (norm_nonneg _)
          _ ≤ 1 * (Z / qsN e) * (Cd * Cdual * X ^ A) := by
              exact mul_le_mul_of_nonneg_left htsum (by positivity)
      _ = Cd * Cdual * ((Z / qsN e) * X ^ A) := by ring
      _ = Cd * Cdual * X ^ ((A : ℝ) - 1) := by rw [hscale]
      _ ≤ Cd * Cdual * Λ ^ (-((A : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hpowΛ (by positivity)
  have hhighTerm : ∀ e ∈ high,
      ‖(qsMu e : ℂ) *
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ ≤
        (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by
    intro e he
    have hehigh := Finset.mem_filter.mp he
    have he0 := hdivisor_ne_bot hehigh.1
    have heN : 1 ≤ qsN e := QSC3.one_le_qsN he0
    let X : ℝ := Z / qsN e
    have hXpos : 0 < X := div_pos hZ (by positivity)
    have hXlim : X ≤ 1 / Λ := by
      dsimp [X]
      have hstrict : Λ * Z < qsN e := lt_of_le_of_lt hZhi hehigh.2
      rw [div_le_iff₀ (by positivity : 0 < qsN e)]
      calc
        Z ≤ qsN e / Λ := (le_div_iff₀ hΛpos).2 (by simpa [mul_comm] using hstrict.le)
        _ = (1 / Λ) * qsN e := by ring
    have hX1 : X ≤ 1 := le_trans hXlim ((div_le_one hΛpos).2 hΛ)
    obtain ⟨hsNorm, hsumNorm⟩ := hdirScale X hXpos hX1
    have harg (b : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
        qsN b.1 / X = qsN e * qsN b.1 / Z := by
      dsimp [X]
      field_simp
    have hseries : Summable (fun b : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        h (qsN e * qsN b.1 / Z)) := by
      apply Summable.of_norm
      apply hsNorm.congr
      intro b
      rw [harg b]
    have hsumNorm' :
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, ‖h (qsN e * qsN b.1 / Z)‖ ≤
          Co * Cdir * X ^ A := by
      calc
        _ = ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, ‖h (qsN b.1 / X)‖ := by
              apply tsum_congr
              intro b
              rw [← harg b]
        _ ≤ Co * Cdir * X ^ A := hsumNorm
    have htsum := (norm_tsum_le_tsum_norm hseries.norm).trans hsumNorm'
    have hXsmallPow : X ^ A ≤ Λ ^ (-((A : ℝ) - 1)) := by
      calc
        X ^ A = X ^ (A : ℝ) := (Real.rpow_natCast X A).symm
        _ ≤ (1 / Λ) ^ (A : ℝ) :=
          Real.rpow_le_rpow hXpos.le hXlim (by positivity)
        _ = Λ ^ (-(A : ℝ)) := by
          rw [Real.div_rpow (by norm_num) (le_of_lt hΛpos) (A : ℝ), Real.one_rpow,
            Real.rpow_neg hΛpos.le]
          simpa [one_div]
        _ ≤ Λ ^ (-((A : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hΛ (by linarith)
    have hmu : ‖(qsMu e : ℂ)‖ ≤ 1 := QSC2.norm_qsMu_le e
    calc
      ‖(qsMu e : ℂ) *
          ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖
        = ‖(qsMu e : ℂ)‖ *
            ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ := norm_mul _ _
      _ ≤ 1 * (Co * Cdir * X ^ A) := by
        calc
          ‖(qsMu e : ℂ)‖ *
              ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖
            ≤ 1 *
                ‖∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ :=
              mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
          _ ≤ 1 * (Co * Cdir * X ^ A) :=
            mul_le_mul_of_nonneg_left htsum (by norm_num)
      _ = Co * Cdir * X ^ A := by ring
      _ ≤ Co * Cdir * Λ ^ (-((A : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hXsmallPow (by positivity)
  unfold qsInnerTail
  let low := (qsDivisors n).filter (fun e => qsN e ≤ Ylo)
  let high := (qsDivisors n).filter (fun e => Zhi < qsN e)
  have hlowCard : (low.card : ℝ) ≤ (qsDivisors n).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hhighCard : (high.card : ℝ) ≤ (qsDivisors n).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hsumLow :
      ‖∑ e ∈ low, (qsMu e : ℂ) * ((Z / qsN e : ℝ) : ℂ) *
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
          qsTransform K h (Z * qsN b.1 / qsN e)‖ ≤
        (low.card : ℝ) * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) := by
    calc
      _ ≤ ∑ e ∈ low, ‖(qsMu e : ℂ) * ((Z / qsN e : ℝ) : ℂ) *
            ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
              qsTransform K h (Z * qsN b.1 / qsN e)‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ low, (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) := by
            apply Finset.sum_le_sum
            intro e he
            exact hlowTerm e he
      _ = (low.card : ℝ) * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsumHigh :
      ‖∑ e ∈ high, (qsMu e : ℂ) *
        ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ ≤
        (high.card : ℝ) * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by
    calc
      _ ≤ ∑ e ∈ high, ‖(qsMu e : ℂ) *
            ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ high, (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by
            apply Finset.sum_le_sum
            intro e he
            exact hhighTerm e he
      _ = (high.card : ℝ) * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have htotal :
      ‖(∑ e ∈ low, (qsMu e : ℂ) * ((Z / qsN e : ℝ) : ℂ) *
          ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥},
            qsTransform K h (Z * qsN b.1 / qsN e)) +
        ∑ e ∈ high, (qsMu e : ℂ) *
          ∑' b : {I : Ideal (𝓞 K) // I ≠ ⊥}, h (qsN e * qsN b.1 / Z)‖ ≤
        C * (qsDivisors n).card * Λ ^ (-((A : ℝ) - 1)) := by
    calc
      _ ≤ (low.card : ℝ) * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) +
          (high.card : ℝ) * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) :=
            (norm_add_le _ _).trans (add_le_add hsumLow hsumHigh)
      _ ≤ 2 * ((qsDivisors n).card : ℝ) *
            (Cd * Cdual + Co * Cdir + 1) * Λ ^ (-((A : ℝ) - 1)) := by
          let Ndiv : ℝ := (qsDivisors n).card
          have hNdiv : 0 ≤ Ndiv := by dsimp [Ndiv]; positivity
          have hL : 0 ≤ Λ ^ (-((A : ℝ) - 1)) := Real.rpow_nonneg (le_of_lt hΛpos) _
          have hleft : (low.card : ℝ) * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) ≤
              Ndiv * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlowCard (by positivity)) hL
          have hright : (high.card : ℝ) * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) ≤
              Ndiv * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hhighCard (by positivity)) hL
          have hcoef0 : 0 ≤ Cd * Cdual + Co * Cdir := by positivity
          have hcoef : Cd * Cdual + Co * Cdir ≤
              2 * (Cd * Cdual + Co * Cdir + 1) := by nlinarith
          have hcoeffN : Ndiv * (Cd * Cdual + Co * Cdir) ≤
              2 * Ndiv * (Cd * Cdual + Co * Cdir + 1) := by
            calc
              _ ≤ Ndiv * (2 * (Cd * Cdual + Co * Cdir + 1)) :=
                mul_le_mul_of_nonneg_left hcoef hNdiv
              _ = _ := by ring
          calc
            _ ≤ Ndiv * (Cd * Cdual) * Λ ^ (-((A : ℝ) - 1)) +
                  Ndiv * (Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := add_le_add hleft hright
            _ = Ndiv * (Cd * Cdual + Co * Cdir) * Λ ^ (-((A : ℝ) - 1)) := by ring
            _ ≤ 2 * Ndiv * (Cd * Cdual + Co * Cdir + 1) *
                  Λ ^ (-((A : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_right hcoeffN hL
      _ = C * (qsDivisors n).card * Λ ^ (-((A : ℝ) - 1)) := by dsimp [C]; ring
  simpa [low, high] using htotal



end ArtinPrimitiveRoots.A2
