import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part006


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

noncomputable def qsC3CancelAux_qsHigh_tail_constant_C3d (ε : ℝ) : ℝ :=
  1 + ∑' I : Ideal (𝓞 K),
    ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) I

set_option maxHeartbeats 50000000 in
theorem qsC3CancelAux_qsHigh_tail_bound_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (CA : ℝ) (A : ℕ) (ε : ℝ)
    (hCA : 0 ≤ CA) (hε : 0 < ε) (hAε : 1 + ε < (A : ℝ)) (hA2 : 2 ≤ A)
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K)
    (hχ : ∀ I : Ideal (𝓞 K), ‖χ.idealValue I‖ ≤ 1)
    (Y κ : ℝ) (hY : 0 < Y) (hκ : 1 ≤ κ) (hYK : Y ≤ 4 * κ)
    (hdec : ∀ x : ℝ, 1 / 4 ≤ x → ‖h x‖ ≤ CA * x ^ (-(A : ℝ))) :
    ‖qsHigh h Y κ ⊤ χ‖ ≤
      qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) ε * CA * κ ^ (1 + ε) * (Y / κ) ^ A := by
  classical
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
  let q : ℝ := (A : ℝ) - (1 + ε)
  have hq : 0 < q := by dsimp [q]; exact sub_pos.mpr hAε
  let factor : ℝ := CA * Y ^ A * κ ^ (1 + ε - A)
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  let base : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℝ := fun a =>
    ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) a.1
  have hbase : Summable base := by
    dsimp [base]
    exact hbase₀.subtype {I : Ideal (𝓞 K) | I ≠ ⊥}
  let f : {I : Ideal (𝓞 K) // I ≠ ⊥} → ℂ := fun a =>
    if IsCoprime a.1 ⊤ ∧ κ < (qsSfNorm a.1 : ℝ) then
      χ.idealValue a.1 * h (qsN a.1 / Y) else 0
  have hpoint : ∀ a, ‖f a‖ ≤ factor * base a := by
    intro a
    by_cases hc : IsCoprime a.1 ⊤ ∧ κ < (qsSfNorm a.1 : ℝ)
    · have hsfN := qsC3CancelAux_qs_sfNorm_le_qsN_C3d a.1 a.2
      have hNgt : κ < qsN a.1 := lt_of_lt_of_le hc.2 hsfN
      have hn : 1 ≤ qsN a.1 := QSC3.one_le_qsN a.2
      have hnpos : 0 < qsN a.1 := lt_of_lt_of_le zero_lt_one hn
      have hratio : 1 / 4 ≤ qsN a.1 / Y := by
        rw [le_div_iff₀ hY]
        nlinarith [hYK, hNgt]
      have hscale : (qsN a.1 / Y) ^ (-(A : ℝ)) =
          Y ^ (A : ℝ) * qsN a.1 ^ (-(A : ℝ)) := by
        calc
          (qsN a.1 / Y) ^ (-(A : ℝ)) = (qsN a.1 / Y)⁻¹ ^ (A : ℝ) :=
            Real.rpow_neg_eq_inv_rpow _ _
          _ = (Y / qsN a.1) ^ (A : ℝ) := by congr 1 <;> field_simp
          _ = Y ^ (A : ℝ) / qsN a.1 ^ (A : ℝ) :=
            Real.div_rpow (by positivity) (by positivity) (A : ℝ)
          _ = Y ^ (A : ℝ) * qsN a.1 ^ (-(A : ℝ)) := by
            rw [Real.rpow_neg hnpos.le, div_eq_mul_inv]
      have hsplit : qsN a.1 ^ (-(A : ℝ)) =
          qsN a.1 ^ (-(1 + ε)) * qsN a.1 ^ (-q) := by
        have he : -(A : ℝ) = -(1 + ε) + -q := by dsimp [q]; ring
        rw [he, Real.rpow_add hnpos]
      have hNκ : κ ≤ qsN a.1 := hNgt.le
      have hsmall : qsN a.1 ^ (-q) ≤ κ ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hκ)
          hNκ (neg_nonpos.mpr hq.le)
      have hnormNat : Ideal.absNorm a.1 ≠ 0 := by
        intro hz
        exact a.2 (Ideal.absNorm_eq_zero_iff.mp hz)
      have hbaseEq : base a = qsN a.1 ^ (-(1 + ε)) := by
        dsimp [base, ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
        simp [qsN, hnormNat]
      simp [f, hc]
      have hW := hdec (qsN a.1 / Y) hratio
      calc
        ‖χ.idealValue a.1‖ * ‖h (qsN a.1 / Y)‖ ≤
            1 * (CA * (qsN a.1 / Y) ^ (-(A : ℝ))) :=
          mul_le_mul (hχ a.1) hW (norm_nonneg _) (by positivity)
        _ = CA * Y ^ (A : ℝ) *
              (qsN a.1 ^ (-(1 + ε)) * qsN a.1 ^ (-q)) := by
          rw [hscale, hsplit]
          ring
        _ ≤ factor * base a := by
          rw [hbaseEq]
          have hcoef : 0 ≤ CA * Y ^ (A : ℝ) * qsN a.1 ^ (-(1 + ε)) := by positivity
          calc
            CA * Y ^ (A : ℝ) *
                (qsN a.1 ^ (-(1 + ε)) * qsN a.1 ^ (-q))
              = (CA * Y ^ (A : ℝ) * qsN a.1 ^ (-(1 + ε))) * qsN a.1 ^ (-q) := by ring
            _ ≤ (CA * Y ^ (A : ℝ) * qsN a.1 ^ (-(1 + ε))) * κ ^ (-q) :=
              mul_le_mul_of_nonneg_left hsmall hcoef
            _ = factor * qsN a.1 ^ (-(1 + ε)) := by
              dsimp [factor]
              rw [show 1 + ε - (A : ℝ) = -q by dsimp [q]; ring]
              rw [Real.rpow_natCast]
              ac_rfl
    · simp [f, hc]
      have hbase0 : 0 ≤ base a := by
        dsimp [base, ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
        split_ifs <;> positivity
      exact mul_nonneg hfactor hbase0
  have hmajor : Summable (fun a => factor * base a) := hbase.mul_left factor
  have hnormf : Summable (fun a => ‖f a‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hsum : Summable f := Summable.of_norm hnormf
  have hbaseSum : (∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥}, base a) ≤ S := by
    calc
      _ = ∑' a : {I : Ideal (𝓞 K) // I ≠ ⊥},
            ArtinPrimitiveRoots.Hecke.idealNormRpowTerm (1 + ε) a.1 := by rfl
      _ ≤ S := by
        dsimp [S]
        exact hbase₀.tsum_subtype_le _ {I : Ideal (𝓞 K) | I ≠ ⊥} (fun I => by
          dsimp [ArtinPrimitiveRoots.Hecke.idealNormRpowTerm]
          split_ifs <;> positivity)
  have hsumBound : (∑' a, ‖f a‖) ≤ factor * S := by
    calc
      _ ≤ ∑' a, factor * base a := hnormf.tsum_le_tsum hpoint hmajor
      _ = factor * ∑' a, base a := hbase.tsum_mul_left factor
      _ ≤ factor * S := mul_le_mul_of_nonneg_left hbaseSum hfactor
  have hEq : qsHigh h Y κ ⊤ χ = ∑' a, f a := by
    unfold qsHigh f
    apply tsum_congr
    intro a
    have htop : IsCoprime a.1 ⊤ := by
      rw [Ideal.isCoprime_iff_sup_eq]
      simp
    simp [htop]
  rw [hEq]
  calc
    ‖∑' a, f a‖ ≤ ∑' a, ‖f a‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ factor * S := hsumBound
    _ ≤ (1 + S) * factor := by
      calc
        factor * S = S * factor := by ring
        _ ≤ (1 + S) * factor := mul_le_mul_of_nonneg_right (by linarith) hfactor
    _ = qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) ε * CA * κ ^ (1 + ε) * (Y / κ) ^ A := by
      dsimp [qsC3CancelAux_qsHigh_tail_constant_C3d, S, factor]
      rw [← Real.rpow_natCast Y A, ← Real.rpow_natCast (Y / κ) A,
        Real.div_rpow (by positivity) (by positivity) (A : ℝ),
        Real.rpow_sub (lt_of_lt_of_le zero_lt_one hκ) (1 + ε) (A : ℝ)]
      ring

theorem qsC3CancelAux_qs_norm_finset_sum_bound_C3d {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ B) :
    ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) * B := by
  calc
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, B := by
      apply Finset.sum_le_sum
      intro x hx
      exact hf x hx
    _ = (s.card : ℝ) * B := by simp [nsmul_eq_mul]

theorem qsC3CancelAux_qs_high_ratio_pow_bound_C3d (A : ℕ) (θ X κ Y : ℝ)
    (hX : 1 ≤ X) (hXpos : 0 < X) (hκpos : 0 < κ) (hκX : κ ≤ X) (hY : 0 ≤ Y)
    (hRatio : Y / κ ≤ 4 / X ^ θ) (hθA : 8 ≤ θ * (A : ℝ)) :
    κ ^ 2 * (Y / κ) ^ A ≤ 4 ^ A * X ^ (-(6 : ℝ)) := by
  have hκsq : κ ^ 2 ≤ X ^ 2 := by
    have hprod : 0 ≤ (X - κ) * (X + κ) :=
      mul_nonneg (sub_nonneg.mpr hκX) (by linarith)
    nlinarith [hprod]
  have hratioPow : (Y / κ) ^ A ≤ (4 / X ^ θ) ^ A :=
    pow_le_pow_left₀ (div_nonneg hY (le_of_lt hκpos)) hRatio A
  have hpow : (4 / X ^ θ) ^ A = 4 ^ A * X ^ (-(θ * (A : ℝ))) := by
    calc
      (4 / X ^ θ) ^ A = (4 : ℝ) ^ (A : ℝ) / (X ^ θ) ^ (A : ℝ) := by
        rw [← Real.rpow_natCast (4 / X ^ θ) A,
          Real.div_rpow (by norm_num) (by positivity) (A : ℝ)]
      _ = 4 ^ A / X ^ (θ * (A : ℝ)) := by
        rw [← Real.rpow_natCast 4 A, ← Real.rpow_mul hXpos.le]
      _ = 4 ^ A * X ^ (-(θ * (A : ℝ))) := by
        rw [Real.rpow_neg hXpos.le]
        ring
  have hXtail : X ^ 2 * X ^ (-(θ * (A : ℝ))) ≤ X ^ (-(6 : ℝ)) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hXpos]
    apply Real.rpow_le_rpow_of_exponent_le hX
    calc
      (2 : ℝ) + (-(θ * (A : ℝ))) = (-(θ * (A : ℝ))) + 2 := by ring
      _ ≤ (-8) + 2 := by
        have h := add_le_add_right (neg_le_neg hθA) 2
        simpa [add_comm] using h
      _ = -6 := by norm_num
  calc
    κ ^ 2 * (Y / κ) ^ A ≤ X ^ 2 * (Y / κ) ^ A :=
      mul_le_mul_of_nonneg_right hκsq (by positivity)
    _ ≤ X ^ 2 * (4 / X ^ θ) ^ A :=
      mul_le_mul_of_nonneg_left hratioPow (by positivity)
    _ = 4 ^ A * (X ^ 2 * X ^ (-(θ * (A : ℝ)))) := by rw [hpow]; ring
    _ ≤ 4 ^ A * X ^ (-(6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hXtail (by positivity)



end ArtinPrimitiveRoots.A2
