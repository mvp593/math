import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part005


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

theorem qsC3CancelAux_capSquare_isQSWeight_C3d (W : ℝ → ℝ) (hW : IsCapWeight W) :
    IsQSWeight (fun y : ℝ => (W (y ^ 2) : ℂ)) := by
  rcases hW.1 with ⟨hcont, hsupport, hnear⟩
  refine ⟨hcont.comp (contDiff_id.pow 2), ?_, ?_⟩
  · refine ⟨Real.sqrt (5 / 2), fun y hy => ?_⟩
    have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg _) hy
    have hsquare : (5 / 2 : ℝ) ≤ y ^ 2 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 2)
      calc
        5 / 2 = Real.sqrt (5 / 2) ^ 2 := hs.symm
        _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    simp [hW.2.2.2 (y ^ 2) hsquare]
  · obtain ⟨δ, hδ, hconst⟩ := hnear
    refine ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ, ?_⟩
    intro y hy
    have hs := Real.sq_sqrt (le_of_lt hδ)
    have hsquare : y ^ 2 ≤ δ := by
      calc
        y ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
        _ = δ := hs
    have hy2 : y ^ 2 ∈ Set.Icc (0 : ℝ) δ := ⟨sq_nonneg _, hsquare⟩
    simpa using hconst (y ^ 2) hy2

set_option maxHeartbeats 1000000 in
theorem qsC3CancelAux_capSquare_decay_C3d (W : ℝ → ℝ) (hW : IsCapWeight W) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖(W (y ^ 2) : ℂ)‖ ≤ C * y ^ (-(A : ℝ)) := by
  let R : ℝ := Real.sqrt (5 / 2)
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hsq := qsC3CancelAux_capSquare_isQSWeight_C3d W hW
  have hcont : ContinuousOn (fun y : ℝ => (W (y ^ 2) : ℂ)) (Set.Icc (1 : ℝ) R) :=
    hsq.1.continuous.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) R) hcont
  let M₀ : ℝ := |B| + 1
  let C : ℝ := M₀ * R ^ A
  refine ⟨C, by dsimp [C, M₀]; positivity, ?_⟩
  intro y hy
  by_cases hlarge : R ≤ y
  · have hsquare : (5 / 2 : ℝ) ≤ y ^ 2 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 2)
      calc
        5 / 2 = R ^ 2 := by simpa [R] using hs.symm
        _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlarge 2
    simp [hW.2.2.2 (y ^ 2) hsquare]
    positivity
  · have hyR : y ≤ R := le_of_not_ge hlarge
    have hnorm := hB y ⟨hy, hyR⟩
    have hbound : ‖(W (y ^ 2) : ℂ)‖ ≤ M₀ := by
      calc
        ‖(W (y ^ 2) : ℂ)‖ ≤ B := hnorm
        _ ≤ |B| + 1 := by linarith [le_abs_self B]
        _ = M₀ := by rfl
    have hyPow : y ^ A ≤ R ^ A := pow_le_pow_left₀ (by linarith) hyR _
    have hdenpos : 0 < y ^ A := pow_pos (by linarith) _
    have hdenposR : 0 < y ^ (A : ℝ) := by rw [Real.rpow_natCast]; exact hdenpos
    rw [Real.rpow_neg (by linarith : 0 ≤ y)]
    rw [← div_eq_mul_inv]
    rw [le_div_iff₀ hdenposR]
    rw [Real.rpow_natCast]
    dsimp [C]
    calc
      ‖(W (y ^ 2) : ℂ)‖ * y ^ A ≤ M₀ * y ^ A :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ ≤ M₀ * R ^ A := mul_le_mul_of_nonneg_left hyPow (by positivity)
      _ = C := rfl

theorem qsC3CancelAux_qs_transform_decay_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (A : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖qsTransform K h y‖ ≤ C * y ^ (-(A : ℝ)) := by
  obtain ⟨_, ⟨C, hC, hb⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh A 0 η hη
  refine ⟨C, hC, ?_⟩
  intro y hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have h := (hb y hypos).2 hy
  simpa only [iteratedDeriv_zero] using h

theorem qsC3CancelAux_qs_transform_decay_quarter_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 / 4 ≤ y →
      ‖qsTransform K h y‖ ≤ C * y ^ (-(A : ℝ)) := by
  obtain ⟨_, ⟨C₀, hC₀, hb⟩⟩ :=
    qs_transform_bounds_P0 (K := K) h hh A 0 (1 / 8) (by norm_num)
  let C : ℝ := C₀ * ((1 / 4 : ℝ) ^ (-(1 / 8 : ℝ)) + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy
  have hypos : 0 < y := by linarith
  by_cases hy1 : y ≤ 1
  · have hsmall := (hb y hypos).1 hy1
    have hquarter : y ^ (-(1 / 8 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by norm_num)
    have hinv : 1 ≤ 1 / y := (one_le_div₀ hypos).2 hy1
    have hpow : 1 ≤ y ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact Real.one_le_rpow (by simpa [one_div] using hinv) (Nat.cast_nonneg A)
    calc
      ‖qsTransform K h y‖ ≤ C₀ * y ^ (-(1 / 8 : ℝ)) := by
        simpa [iteratedDeriv_zero] using hsmall
      _ ≤ C₀ * (1 / 4 : ℝ) ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hquarter (le_of_lt hC₀)
      _ ≤ C * y ^ (-(A : ℝ)) := by
        dsimp [C]
        have h₀ : 0 ≤ C₀ * ((1 / 4 : ℝ) ^ (-(1 / 8 : ℝ))) := by positivity
        nlinarith
  · have hlarge := (hb y hypos).2 (le_of_not_ge hy1)
    calc
      ‖qsTransform K h y‖ ≤ C₀ * y ^ (-(A : ℝ)) := by
        simpa only [iteratedDeriv_zero] using hlarge
      _ ≤ C * y ^ (-(A : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        dsimp [C]
        have hD : 0 ≤ (1 / 4 : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
        nlinarith [hC₀, hD]

theorem qsC3CancelAux_qs_norm_multiset_prod_le_one_C3d {α : Type*} (s : Multiset α)
    (f : α → ℂ) (hf : ∀ x, x ∈ s → ‖f x‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _) (ih fun x hx =>
        hf x (Multiset.mem_cons_of_mem hx))

theorem qsC3CancelAux_qs_primeValue_norm_le_one_C3d
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (hsq : χ ^ 2 = 1)
    (v : ArtinPrimitiveRoots.A1.FinPlace K) :
    ‖ArtinPrimitiveRoots.A1.HeckeChar.primeValue χ v‖ ≤ 1 := by
  by_cases hu : ArtinPrimitiveRoots.A1.HeckeChar.UnramifiedAt χ v
  · simp only [ArtinPrimitiveRoots.A1.HeckeChar.primeValue, hu, ↓reduceDIte]
    let u : (v.adicCompletion K)ˣ :=
      ArtinPrimitiveRoots.A1.toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif v)
        (ArtinPrimitiveRoots.A1.unif_ne_zero v))
    have hloc : (ArtinPrimitiveRoots.A1.HeckeChar.loc χ v u) ^ 2 = 1 := by
      let x := IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u
      have h := congrArg (fun ψ : ArtinPrimitiveRoots.A1.HeckeChar K => ψ x) hsq
      simpa [pow_two, x, ArtinPrimitiveRoots.A1.HeckeChar.loc] using h
    have hpow :
        ((ArtinPrimitiveRoots.A1.HeckeChar.loc χ v u : ℂˣ) : ℂ) ^ 2 = 1 := by
      simpa only [pow_two, Units.val_mul, Units.val_one] using
        congrArg (fun z : ℂˣ => (z : ℂ)) hloc
    have hnorm : ‖((ArtinPrimitiveRoots.A1.HeckeChar.loc χ v u : ℂˣ) : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow (by norm_num)
    simpa using le_of_eq hnorm
  · simp [ArtinPrimitiveRoots.A1.HeckeChar.primeValue, hu]

theorem qsC3CancelAux_qs_idealValue_norm_le_one_C3d
    (χ : ArtinPrimitiveRoots.A1.HeckeChar K) (hsq : χ ^ 2 = 1)
    (I : Ideal (𝓞 K)) :
    ‖ArtinPrimitiveRoots.A1.HeckeChar.idealValue χ I‖ ≤ 1 := by
  unfold ArtinPrimitiveRoots.A1.HeckeChar.idealValue
  apply qsC3CancelAux_qs_norm_multiset_prod_le_one_C3d
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using qsC3CancelAux_qs_primeValue_norm_le_one_C3d χ hsq ⟨P, h.1, h.2⟩
  · simp [h]

theorem qsC3CancelAux_qs_pairChar_sq_C3d (F : QSFamily m qS)
    {c d : Ideal (𝓞 K)} (hc : QSAdm m qS c) (hd : QSAdm m qS d) :
    (qsPairChar F c d) ^ 2 = 1 := by
  have hc2 := F.character_order_two c hc.1 hc.2.1
  have hd2 := F.character_order_two d hd.1 hd.2.1
  rw [qsPairChar, mul_pow, hc2, inv_pow, hd2]
  simp

theorem qsC3CancelAux_qs_sfNorm_le_qsN_C3d (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (qsSfNorm I : ℝ) ≤ qsN I := by
  obtain ⟨p, hp, -⟩ := qs_squarefree_decomposition_M1 I hI
  rcases p with ⟨a₀, b⟩
  rcases hp with ⟨ha₀, hIeq⟩
  have hb0 : b ≠ ⊥ := by
    intro hb
    apply hI
    rw [hIeq, hb]
    simp
  have hsf : qsSfNorm I = Ideal.absNorm a₀ := by
    rw [hIeq, qs_sfNorm_eq_M1 a₀ b ha₀ hb0]
  have hsfCast : (qsSfNorm I : ℝ) = qsN a₀ := by
    simpa [qsN] using congrArg (fun n : ℕ => (n : ℝ)) hsf
  have hmul : qsN I = qsN a₀ * (qsN b) ^ 2 := by
    simp [qsN, hIeq, map_mul, map_pow]
  have hbn : 1 ≤ qsN b := QSC3.one_le_qsN hb0
  have hbSq : 1 ≤ (qsN b) ^ 2 := one_le_pow₀ hbn
  calc
    (qsSfNorm I : ℝ) = qsN a₀ := hsfCast
    _ ≤ qsN a₀ * (qsN b) ^ 2 := by
      have hna : 0 ≤ qsN a₀ := by positivity
      have := mul_le_mul_of_nonneg_left hbSq hna
      nlinarith
    _ = qsN I := hmul.symm



end ArtinPrimitiveRoots.A2
