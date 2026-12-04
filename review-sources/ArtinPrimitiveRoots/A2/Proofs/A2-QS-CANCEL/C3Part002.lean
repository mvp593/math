import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part001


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

theorem qsC3CancelAux_qs_sqfUpTo_card_bound_C3d [IsTotallyComplex K]
    (CI ε : ℝ) (hcount : ∀ X : ℝ, 1 ≤ X →
      (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊X⌋₊).toFinset.card : ℕ) : ℝ) ≤
        CI * X ^ (1 + ε))
    (hε : 0 < ε) (κ : ℝ) (hκ : 1 ≤ κ) (𝔮 : Ideal (𝓞 K)) :
    ((qsSqfUpTo κ 𝔮).card : ℝ) ≤ CI * κ ^ (1 + ε) := by
  classical
  have hsub : qsSqfUpTo κ 𝔮 ⊆
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊κ⌋₊).toFinset := by
    intro a ha
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    unfold qsSqfUpTo at ha
    simp only [Finset.mem_filter] at ha
    exact Nat.le_floor (by exact_mod_cast ha.2.2.2.2)
  calc
    ((qsSqfUpTo κ 𝔮).card : ℝ) ≤
        ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊κ⌋₊).toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ CI * κ ^ (1 + ε) := hcount κ hκ

theorem qsC3CancelAux_qs_ratio_shift_right_C3d [IsTotallyComplex K] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, -1/2 ≤ v.re → v.re ≤ 3/2 →
      1 ≤ |v.im| →
      ‖qsGammaRatio K (v + (k : ℂ))‖ ≤
        C * (1 + |v.im|) ^ (2 * InfinitePlace.nrComplexPlaces K * (k + 1)) := by
  obtain ⟨C₀, hC₀, hpoly⟩ := QSP2.exists_ratio_poly_wide (K := K)
  have hbase : ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, -1/2 ≤ v.re → v.re ≤ 3/2 →
      1 ≤ |v.im| → ‖qsGammaRatio K v‖ ≤
        C * (1 + |v.im|) ^ (2 * InfinitePlace.nrComplexPlaces K) := by
    refine ⟨C₀ + 1, by linarith, ?_⟩
    intro v h₁ h₂ ht
    exact (hpoly v h₁ h₂ (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  induction k with
  | zero =>
      obtain ⟨C, hC, hbound⟩ := hbase
      refine ⟨C, hC, ?_⟩
      intro v h₁ h₂ ht
      simpa using hbound v h₁ h₂ ht
  | succ k ih =>
      obtain ⟨Ck, hCk, hbound⟩ := ih
      let B : ℝ := (k : ℝ) + 4
      let C : ℝ := Ck * dK K * B ^ (2 * InfinitePlace.nrComplexPlaces K)
      have hB : 0 < B := by dsimp [B]; positivity
      have hdK : 0 < dK K := dK_pos
      refine ⟨C, by dsimp [C]; positivity, ?_⟩
      intro v h₁ h₂ ht
      have hvim : (v + (k : ℂ)).im = v.im := by simp
      have hvre : (v + (k : ℂ)).re = v.re + k := by simp
      have hnorm : ‖v + (k : ℂ)‖ ≤ B * (1 + |v.im|) := by
        calc
          ‖v + (k : ℂ)‖ ≤ |(v + (k : ℂ)).re| + |(v + (k : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          _ ≤ B * (1 + |v.im|) := by
            rw [hvre, hvim]
            dsimp [B]
            have hvabs : |v.re| ≤ 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
            have hkbound : |v.re + (k : ℝ)| ≤ |v.re| + (k : ℝ) := by
              calc
                |v.re + (k : ℝ)| ≤ |v.re| + |(k : ℝ)| := abs_add_le _ _
                _ = |v.re| + (k : ℝ) := by rw [abs_of_nonneg hk0]
            nlinarith [abs_nonneg v.im]
      have hden : 1 ≤ (4 * Real.pi ^ 2 : ℝ) := by nlinarith [Real.pi_gt_three]
      have hratio :
          ‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2) ≤
            (B * (1 + |v.im|)) ^ 2 := by
        have hsq : ‖v + (k : ℂ)‖ ^ 2 ≤ (B * (1 + |v.im|)) ^ 2 := by
          have hmul := mul_le_mul hnorm hnorm (norm_nonneg _) (by positivity)
          simpa [pow_two] using hmul
        rw [div_le_iff₀ (by positivity)]
        calc
          ‖v + (k : ℂ)‖ ^ 2 ≤ (B * (1 + |v.im|)) ^ 2 := hsq
          _ ≤ (B * (1 + |v.im|)) ^ 2 * (4 * Real.pi ^ 2) := by
            calc
              (B * (1 + |v.im|)) ^ 2 = (B * (1 + |v.im|)) ^ 2 * 1 := by ring
              _ ≤ (B * (1 + |v.im|)) ^ 2 * (4 * Real.pi ^ 2) :=
                mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      have hpow :
          (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
              InfinitePlace.nrComplexPlaces K ≤
            (B * (1 + |v.im|)) ^ (2 * InfinitePlace.nrComplexPlaces K) := by
        calc
          _ ≤ ((B * (1 + |v.im|)) ^ 2) ^ InfinitePlace.nrComplexPlaces K :=
            pow_le_pow_left₀ (by positivity) hratio _
          _ = _ := by rw [← pow_mul]
      have hvimne : (v + (k : ℂ)).im ≠ 0 := by
        rw [hvim]
        intro hi
        rw [hi] at ht
        simp at ht
        linarith
      have hv0 : v + (k : ℂ) ≠ 0 := by
        intro hz
        exact hvimne (by simpa using congrArg Complex.im hz)
      have hrec := norm_ratio_add_one (K := K) (v := v + (k : ℂ)) hv0
        (by
          intro n hz
          apply hvimne
          have him := congrArg Complex.im hz
          simpa using him)
        (by
          intro n hz
          apply hvimne
          have him := congrArg Complex.im hz
          simpa using him)
      have hprev := hbound v h₁ h₂ ht
      have hrec' :
          ‖qsGammaRatio K (v + ((k + 1 : ℕ) : ℂ))‖ =
            dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
              InfinitePlace.nrComplexPlaces K *
              ‖qsGammaRatio K (v + (k : ℂ))‖ := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hrec
      calc
        ‖qsGammaRatio K (v + ((k + 1 : ℕ) : ℂ))‖ =
            dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
              InfinitePlace.nrComplexPlaces K *
              ‖qsGammaRatio K (v + (k : ℂ))‖ := hrec'
        _ ≤ dK K * (B * (1 + |v.im|)) ^ (2 * InfinitePlace.nrComplexPlaces K) *
              (Ck * (1 + |v.im|) ^
                (2 * InfinitePlace.nrComplexPlaces K * (k + 1))) := by
          have hp := mul_le_mul hpow hprev (norm_nonneg _) (by positivity)
          calc
            _ = dK K * ((‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
                  InfinitePlace.nrComplexPlaces K *
                  ‖qsGammaRatio K (v + (k : ℂ))‖) := by ring
            _ ≤ _ := by
              simpa [mul_assoc] using
                (mul_le_mul_of_nonneg_left hp (le_of_lt hdK))
        _ = C * (1 + |v.im|) ^
              (2 * InfinitePlace.nrComplexPlaces K * (k + 2)) := by
                dsimp [C, B]
                calc
                  _ = Ck * dK K * ((k : ℝ) + 4) ^
                      (2 * InfinitePlace.nrComplexPlaces K) *
                      ((1 + |v.im|) ^ (2 * InfinitePlace.nrComplexPlaces K) *
                        (1 + |v.im|) ^
                          (2 * InfinitePlace.nrComplexPlaces K * (k + 1))) := by
                    rw [mul_pow]
                    ring_nf
                  _ = Ck * dK K * ((k : ℝ) + 4) ^
                      (2 * InfinitePlace.nrComplexPlaces K) *
                      (1 + |v.im|) ^ (2 * InfinitePlace.nrComplexPlaces K +
                        2 * InfinitePlace.nrComplexPlaces K * (k + 1)) := by
                        rw [← pow_add]
                  _ = _ := by
                    congr 1
                    rw [show 2 * InfinitePlace.nrComplexPlaces K +
                      2 * InfinitePlace.nrComplexPlaces K * (k + 1) =
                        2 * InfinitePlace.nrComplexPlaces K * (k + 2) by ring]

theorem qsC3CancelAux_qs_ratio_shift_left_C3d [IsTotallyComplex K] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 1 ≤ |v.im| →
      ‖qsGammaRatio K v‖ ≤ C * ‖qsGammaRatio K (v + (k : ℂ))‖ := by
  let c0 : ℝ := dK K * (1 / (4 * Real.pi ^ 2)) ^ InfinitePlace.nrComplexPlaces K
  let Cstep : ℝ := c0⁻¹
  have hdK : 0 < dK K := dK_pos
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hCstep : 0 < Cstep := by dsimp [Cstep]; positivity
  induction k with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro v hv
      simpa using (le_of_eq (by rfl : ‖qsGammaRatio K (v + (0 : ℂ))‖ =
        ‖qsGammaRatio K v‖))
  | succ k ih =>
      obtain ⟨Ck, hCk, hbound⟩ := ih
      refine ⟨Ck * Cstep, mul_pos hCk hCstep, ?_⟩
      intro v hv
      have hvim (u : ℂ) : (u + (k : ℂ)).im = u.im := by simp
      have huimne (u : ℂ) (hu : 1 ≤ |u.im|) : (u + (k : ℂ)).im ≠ 0 := by
        rw [hvim u]
        intro h0
        rw [h0] at hu
        norm_num at hu
      have hu0 (u : ℂ) (hu : 1 ≤ |u.im|) : u + (k : ℂ) ≠ 0 := by
        intro hz
        exact huimne u hu (by simpa using congrArg Complex.im hz)
      have hrec := norm_ratio_add_one (K := K) (v := v + (k : ℂ)) (hu0 v hv)
        (by
          intro n hz
          have him : (v + (k : ℂ)).im = 0 := by
            have h := congrArg Complex.im hz
            simpa using h
          exact huimne v hv him)
        (by
          intro n hz
          have him : (v + (k : ℂ)).im = 0 := by
            have h := congrArg Complex.im hz
            simpa using h
          exact huimne v hv him)
      have hnorm : 1 ≤ ‖v + (k : ℂ)‖ := by
        have him := Complex.abs_im_le_norm (v + (k : ℂ))
        rw [hvim] at him
        exact hv.trans him
      have hratio : 1 / (4 * Real.pi ^ 2) ≤
          ‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      have hpow : (1 / (4 * Real.pi ^ 2)) ^ InfinitePlace.nrComplexPlaces K ≤
          (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
            InfinitePlace.nrComplexPlaces K :=
        pow_le_pow_left₀ (by positivity) hratio _
      have hfac : dK K * (1 / (4 * Real.pi ^ 2)) ^
          InfinitePlace.nrComplexPlaces K ≤
            dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
              InfinitePlace.nrComplexPlaces K :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hdK)
      have hprod : 1 ≤ Cstep *
          (dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
            InfinitePlace.nrComplexPlaces K) := by
        have hone : Cstep * c0 = 1 := by
          dsimp [Cstep]
          exact inv_mul_cancel₀ hc0.ne'
        have hfac' : c0 ≤ dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
            InfinitePlace.nrComplexPlaces K := by
          simpa [c0] using hfac
        calc
          1 = Cstep * c0 := hone.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hfac' (le_of_lt hCstep)
      have hstep : ‖qsGammaRatio K (v + (k : ℂ))‖ ≤
          Cstep * ‖qsGammaRatio K (v + ((k + 1 : ℕ) : ℂ))‖ := by
        rw [show v + ((k + 1 : ℕ) : ℂ) = (v + (k : ℂ)) + 1 by
          push_cast; ring, hrec]
        calc
          ‖qsGammaRatio K (v + (k : ℂ))‖ =
              1 * ‖qsGammaRatio K (v + (k : ℂ))‖ := by ring
          _ ≤ Cstep * (dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
                InfinitePlace.nrComplexPlaces K) *
                ‖qsGammaRatio K (v + (k : ℂ))‖ :=
              mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
          _ = Cstep * ((dK K * (‖v + (k : ℂ)‖ ^ 2 / (4 * Real.pi ^ 2)) ^
                InfinitePlace.nrComplexPlaces K) *
                ‖qsGammaRatio K (v + (k : ℂ))‖) := by ring
      have hv0left := hbound v hv
      calc
        ‖qsGammaRatio K v‖ ≤ Ck * ‖qsGammaRatio K (v + (k : ℂ))‖ := hv0left
        _ ≤ Ck * (Cstep * ‖qsGammaRatio K (v + ((k + 1 : ℕ) : ℂ))‖) :=
          mul_le_mul_of_nonneg_left hstep (le_of_lt hCk)
        _ = Ck * Cstep * ‖qsGammaRatio K (v + ((k + 1 : ℕ) : ℂ))‖ := by ring



end ArtinPrimitiveRoots.A2
