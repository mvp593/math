import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C2
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-POISSON».P2
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3Helpers
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HighDiv
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HighDivExpand
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HighDivBound
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3TransTsum
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3TransShell
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3TransExpand
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3TransBound
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualPair
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualArith
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualHighDiv
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualHighDivExpand
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualHighDivBound
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualResShell
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualResExpand
import ArtinPrimitiveRoots.Proofs.qs_c_p.C3DualResBound
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3.Main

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

/-- C3a (IMPL): original remainders `E₄` (high divisors), `E₀` (zero residue), `E₅`
(transition) are `≪ (N𝔮)^8 (Mn)^δ (M + n + √M κ^{α-1/2} + n√(M/κ)) ‖z‖²`. -/
theorem qs_orig_remainders_C3a [IsTotallyComplex K] (F : QSFamily m qS)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥) (W : ℝ → ℝ) (hW : IsCapWeight W)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) (hexp : QSHasExponent F α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ : ℝ) (𝔮 : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ),
        1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → QSBlockCols m qS 𝔮 n cols →
        ‖qsPairSum cols z (qsOrigKernel (qsInnerHighDiv K) F W M κ ((M * n) ^ η) 𝔮)‖ +
            ‖qsPairSum cols z (qsOrigKernel (qsInnerRes K) F W M κ ((M * n) ^ η) 𝔮)‖ +
            ‖qsPairSum cols z (qsOrigKernel (qsInnerTrans K) F W M κ ((M * n) ^ η) 𝔮)‖ ≤
          C * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨CH, hCH, hHigh⟩ :=
    ArtinPrimitiveRoots.Proofs.qs_c3_sol.orig_highdiv_C3a_bound
      F hrf hqS W α hα1 hexp δ hδ
  obtain ⟨ηR, hηR, hRes⟩ :=
    ArtinPrimitiveRoots.Proofs.qs_c_p.qs_c3_orig_residue_C3a_bound
      F hrf hqS W hW α hα1 hα2 hexp δ hδ
  obtain ⟨ηT, hηT, hTrans⟩ :=
    ArtinPrimitiveRoots.Proofs.qs_c3_sol.orig_transition_C3a_bound
      F hrf hqS W hW α hα1 hexp δ hδ
  refine ⟨min ηR ηT, lt_min hηR hηT, ?_⟩
  intro η hη hη₀
  obtain ⟨CR, hCR, hR⟩ := hRes η hη (hη₀.trans (min_le_left _ _))
  obtain ⟨CT, hCT, hT⟩ := hTrans η hη (hη₀.trans (min_le_right _ _))
  refine ⟨CH + CR + CT, by positivity, ?_⟩
  intro M n κ 𝔮 cols z hn hκ hκM hblock
  have hM2 : 2 ≤ M := by linarith
  have hMn : 1 ≤ M * n := by nlinarith
  have hΛ : 1 ≤ (M * n) ^ η := Real.one_le_rpow hMn hη.le
  have hh := hHigh M n κ ((M * n) ^ η) 𝔮 cols z hn hκ hκM hΛ hblock
  have hr := hR M n κ 𝔮 cols z hn hκ hκM hblock
  have ht := hT M n κ 𝔮 cols z hn hκ hκM hblock
  calc
    _ ≤ CH * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
          (∑ c ∈ cols, ‖z c‖ ^ 2) +
        CR * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
          (∑ c ∈ cols, ‖z c‖ ^ 2) +
        CT * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
          (∑ c ∈ cols, ‖z c‖ ^ 2) := add_le_add (add_le_add hh hr) ht
    _ = _ := by ring

/-- C3b (IMPL): dual main-type remainders `E₁` (high divisors) and `E₂` (the transformed
residue at zero, retained for every field). -/
theorem qs_dual_main_remainders_C3b [IsTotallyComplex K] (F : QSFamily m qS)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥) (W : ℝ → ℝ) (hW : IsCapWeight W)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) (hexp : QSHasExponent F α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ : ℝ) (𝔮 : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ),
        1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → QSBlockCols m qS 𝔮 n cols →
        ‖qsPairSum cols z (qsDualKernel (qsInnerHighDiv K) F W M κ ((M * n) ^ η) n 𝔮)‖ +
            ‖qsPairSum cols z (qsDualKernel (qsInnerRes K) F W M κ ((M * n) ^ η) n 𝔮)‖ ≤
          C * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨ηH, hηH, hHigh⟩ :=
    ArtinPrimitiveRoots.Proofs.qs_c3_sol.dual_highdiv_C3b_bound
      F hrf hqS W α hα1 hexp δ hδ
  obtain ⟨ηR, hηR, hRes⟩ :=
    ArtinPrimitiveRoots.Proofs.qs_c3_sol.dual_residue_C3b_bound
      F hrf hqS W α hα1 hα2 hexp δ hδ
  refine ⟨min ηH ηR, lt_min hηH hηR, ?_⟩
  intro η hη hη₀
  obtain ⟨CH, hCH, hH⟩ := hHigh η hη (hη₀.trans (min_le_left _ _))
  obtain ⟨CR, hCR, hR⟩ := hRes η hη (hη₀.trans (min_le_right _ _))
  refine ⟨CH + CR, by positivity, ?_⟩
  intro M n κ 𝔮 cols z hn hκ hκM hblock
  have hh := hH M n κ 𝔮 cols z hn hκ hκM hblock
  have hr := hR M n κ 𝔮 cols z hn hκ hκM hblock
  calc
    _ ≤ CH * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
          (∑ c ∈ cols, ‖z c‖ ^ 2) +
        CR * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α *
          (∑ c ∈ cols, ‖z c‖ ^ 2) := add_le_add hh hr
    _ = _ := by ring

/-- C3c (SOL-LEAD): the dual transition remainder `E₃`, whose weight depends on the product of
the column norms; inverse Mellin separation with an integrable majorant. -/
theorem qs_dual_transition_C3c [IsTotallyComplex K] (F : QSFamily m qS)
    (hrf : ∀ g h, F.rayFactor g h = 1) (hqS : qS ≠ ⊥) (W : ℝ → ℝ) (hW : IsCapWeight W)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) (hexp : QSHasExponent F α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (M n κ : ℝ) (𝔮 : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ),
        1 ≤ n → 1 ≤ κ → 2 * κ ≤ M → QSBlockCols m qS 𝔮 n cols →
        ‖qsPairSum cols z (qsDualKernel (qsInnerTrans K) F W M κ ((M * n) ^ η) n 𝔮)‖ ≤
          C * qsN 𝔮 ^ 8 * (M * n) ^ δ * qsBlockShape M n κ α * ∑ c ∈ cols, ‖z c‖ ^ 2 :=
  QSC3.c3c_main F hrf hqS W hW α hα1 hα2 hexp δ hδ

theorem qsC3CancelAux_qs_pairSum_uniform_bound_C3d
    (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ)
    (Φ : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hΦ : ∀ c ∈ cols, ∀ d ∈ cols, ‖Φ c d‖ ≤ E) :
    ‖qsPairSum cols z Φ‖ ≤ E * (cols.card : ℝ) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  classical
  let x : Ideal (𝓞 K) → ℝ := fun c => ‖z c‖
  have hx (c : Ideal (𝓞 K)) : 0 ≤ x c := by positivity
  have hterms (c d : Ideal (𝓞 K)) (hc : c ∈ cols) (hd : d ∈ cols) :
      ‖if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ ≤ E * x c * x d := by
    by_cases hcop : IsCoprime c d
    · simp only [if_pos hcop, norm_mul, Complex.norm_conj]
      calc
        ‖z c‖ * ‖z d‖ * ‖Φ c d‖ ≤ ‖z c‖ * ‖z d‖ * E :=
          mul_le_mul_of_nonneg_left (hΦ c hc d hd) (by positivity)
        _ = E * x c * x d := by dsimp [x]; ring
    · simp only [if_neg hcop, norm_zero]
      exact mul_nonneg (mul_nonneg hE (hx c)) (hx d)
  have hdouble :
      ‖∑ c ∈ cols, ∑ d ∈ cols,
        if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ ≤
      ∑ c ∈ cols, ∑ d ∈ cols,
        ‖if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ := by
    calc
      _ ≤ ∑ c ∈ cols, ‖∑ d ∈ cols,
          if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c hc
        exact norm_sum_le _ _
  have hmajor :
      (∑ c ∈ cols, ∑ d ∈ cols,
        ‖if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖) ≤
      ∑ c ∈ cols, ∑ d ∈ cols, E * x c * x d := by
    apply Finset.sum_le_sum
    intro c hc
    apply Finset.sum_le_sum
    intro d hd
    exact hterms c d hc hd
  have hfactor :
      (∑ c ∈ cols, ∑ d ∈ cols, E * x c * x d) =
        E * (∑ c ∈ cols, x c) * (∑ d ∈ cols, x d) := by
    calc
      _ = ∑ c ∈ cols, E * (∑ d ∈ cols, x c * x d) := by
        apply Finset.sum_congr rfl
        intro c hc
        calc
          _ = ∑ d ∈ cols, E * (x c * x d) := by
            apply Finset.sum_congr rfl
            intro d hd
            ring
          _ = E * (∑ d ∈ cols, x c * x d) := by rw [← Finset.mul_sum]
      _ = E * (∑ c ∈ cols, ∑ d ∈ cols, x c * x d) := by rw [← Finset.mul_sum]
      _ = E * ((∑ c ∈ cols, x c) * (∑ d ∈ cols, x d)) := by
        rw [Finset.sum_mul_sum]
      _ = E * (∑ c ∈ cols, x c) * (∑ d ∈ cols, x d) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq cols x (fun _ => (1 : ℝ))
  have hcs' : (∑ c ∈ cols, x c) ^ 2 ≤
      (∑ c ∈ cols, x c ^ 2) * (cols.card : ℝ) := by
    simpa using hcs
  calc
    ‖qsPairSum cols z Φ‖ =
        ‖∑ c ∈ cols, ∑ d ∈ cols,
          if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ := by
            rfl
    _ ≤ ∑ c ∈ cols, ∑ d ∈ cols,
          ‖if IsCoprime c d then z c * conj (z d) * Φ c d else 0‖ := hdouble
    _ ≤ ∑ c ∈ cols, ∑ d ∈ cols, E * x c * x d := hmajor
    _ = E * (∑ c ∈ cols, x c) * (∑ d ∈ cols, x d) := hfactor
    _ = E * (∑ c ∈ cols, x c) ^ 2 := by ring
    _ ≤ E * ((∑ c ∈ cols, x c ^ 2) * (cols.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs' hE
    _ = E * (cols.card : ℝ) * ∑ c ∈ cols, ‖z c‖ ^ 2 := by
      simp only [x]
      ring

theorem qsC3CancelAux_qs_block_cols_card_bound_C3d [IsTotallyComplex K]
    (CI ε : ℝ) (hcount : ∀ X : ℝ, 1 ≤ X →
      (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊X⌋₊).toFinset.card : ℕ) : ℝ) ≤
        CI * X ^ (1 + ε))
    (hε : 0 < ε) (n : ℝ) (hn : 1 ≤ n)
    (𝔮 : Ideal (𝓞 K)) (cols : Finset (Ideal (𝓞 K)))
    (hcols : QSBlockCols m qS 𝔮 n cols) :
    (cols.card : ℝ) ≤ CI * 2 ^ (1 + ε) * n ^ (1 + ε) := by
  have hsub : cols ⊆
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊2 * n⌋₊).toFinset := by
    intro c hc
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Nat.le_floor (by exact_mod_cast (hcols.2.2.1 c hc).2.2.2)
  calc
    (cols.card : ℝ) ≤
        ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊2 * n⌋₊).toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ CI * (2 * n) ^ (1 + ε) := hcount (2 * n) (by linarith)
    _ = CI * 2 ^ (1 + ε) * n ^ (1 + ε) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ n)]
          ring



end ArtinPrimitiveRoots.A2
