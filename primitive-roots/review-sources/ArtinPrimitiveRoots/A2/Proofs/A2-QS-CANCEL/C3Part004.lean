import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».C3Part003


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

theorem qsC3CancelAux_caseBDualDext_decay_strip_C3d [IsTotallyComplex K]
    {h : ℝ → ℂ} (hh : IsQSWeight h) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ,
      3 / 2 + 2 * (j : ℝ) ≤ u.re → u.re ≤ 7 / 2 + 2 * (j : ℝ) →
      1 ≤ |u.im| →
      ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h u‖ ≤ C / u.im ^ 2 := by
  obtain ⟨C₀, hC₀, hlarge⟩ := qsC3CancelAux_caseBDualDext_decay_large_C3d (K := K) hh j
  obtain ⟨C₁, hstrip⟩ := QSP2.strip_decay_extend
    (a := 3 / 2 + 2 * (j : ℝ)) (b := 7 / 2 + 2 * (j : ℝ)) (T := 2) (C := C₀)
    (by norm_num)
    (fun u hu₁ hu₂ huT =>
      (qsC3CancelAux_caseBDualDext_differentiableAt_C3d (K := K) hh (by linarith)).continuousAt)
    (fun u hu₁ hu₂ huT => hlarge u hu₁ hu₂ huT)
  have hC₁ : 0 ≤ C₁ := by
    let u₀ : ℂ := ((3 / 2 + 2 * (j : ℝ)) : ℂ) + Complex.I
    have hre : u₀.re = 3 / 2 + 2 * (j : ℝ) := by simp [u₀]
    have him : u₀.im = 1 := by simp [u₀]
    have hr : 3 / 2 + 2 * (j : ℝ) ≤ u₀.re := by rw [hre]
    have hr' : u₀.re ≤ 7 / 2 + 2 * (j : ℝ) := by rw [hre]; linarith
    have hi : 1 ≤ |u₀.im| := by rw [him]; norm_num
    have hb := hstrip u₀ hr hr' hi
    rw [him] at hb
    simp at hb
    exact le_trans (norm_nonneg _) hb
  refine ⟨C₁ + 1, by positivity, ?_⟩
  intro u hu₁ hu₂ huim
  exact (hstrip u hu₁ hu₂ huim).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem qsC3CancelAux_caseBData_D_eq_Dext_C3d [IsTotallyComplex K] {h : ℝ → ℂ}
    (hh : IsQSWeight h) {u : ℂ} (hu : u.im ≠ 0) :
    (QSP2.caseBData (K := K) hh).D u = qsC3CancelAux_caseBDualDext_C3d (K := K) h u := by
  unfold qsC3CancelAux_caseBDualDext_C3d
  change (1 / 2 : ℂ) * Hecke.dedekindPrefactor K u * QSP2.Qd K (1 - u) *
      (Hecke.dedekindPrefactor K ((1 + u) / 2))⁻¹ * QSP2.qsPhiH h ((1 + u) / 2) =
    (1 / 2 : ℂ) * Hecke.dedekindPrefactor K u * qsC3CancelAux_qdExt_C3d (K := K) (1 - u) *
      (Hecke.dedekindPrefactor K ((1 + u) / 2))⁻¹ * QSP2.qsPhiH h ((1 + u) / 2)
  have hsim : (1 - u).im ≠ 0 := by
    have him : (1 - u).im = -u.im := by simp
    rw [him]
    exact neg_ne_zero.mpr hu
  rw [qsC3CancelAux_Qd_eq_qdExt_C3d (K := K) hsim]

set_option maxHeartbeats 1000000 in
theorem qsC3CancelAux_caseBDualDext_mellinInv_shift_C3d [IsTotallyComplex K]
    {h : ℝ → ℂ} (hh : IsQSWeight h) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    mellinInv (3 / 2 + 2 * (j : ℝ)) (qsC3CancelAux_caseBDualDext_C3d (K := K) h) x =
      mellinInv (3 / 2) (qsC3CancelAux_caseBDualDext_C3d (K := K) h) x := by
  induction j with
  | zero =>
      norm_num
  | succ j ih =>
      let a : ℝ := 3 / 2 + 2 * (j : ℝ)
      let b : ℝ := 7 / 2 + 2 * (j : ℝ)
      let F : ℂ → ℂ := fun u => (x : ℂ) ^ (-u) * qsC3CancelAux_caseBDualDext_C3d (K := K) h u
      obtain ⟨Ctail, hCtail, hDtail⟩ := qsC3CancelAux_caseBDualDext_decay_strip_C3d (K := K) hh j
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have hFdiff : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ F s := by
        intro s h₁ h₂
        have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) s :=
          (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hx.ne'))
        have ha32 : 3 / 2 ≤ a := by dsimp [a]; linarith
        have hD := qsC3CancelAux_caseBDualDext_differentiableAt_C3d (K := K) hh (ha32.trans h₁)
        exact hpow.mul hD
      have hFlineBound : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
          ‖F s‖ ≤ Ctail * (x ^ (-a) + x ^ (-b)) / s.im ^ 2 := by
        intro s h₁ h₂ ht
        have hpow : x ^ (-s.re) ≤ x ^ (-b) + x ^ (-a) :=
          QSP2.rpow_le_add_of_mem hx (by linarith) (by linarith)
        have hD := hDtail s (by dsimp [a] at h₁; exact h₁)
          (by dsimp [b] at h₂; exact h₂) ht
        change ‖(x : ℂ) ^ (-s) * qsC3CancelAux_caseBDualDext_C3d (K := K) h s‖ ≤ _
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
        have hmul := mul_le_mul hpow hD (norm_nonneg _) (by positivity)
        calc
          x ^ (-s.re) * ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h s‖ ≤
              (x ^ (-b) + x ^ (-a)) * (Ctail / s.im ^ 2) := hmul
          _ = Ctail * (x ^ (-a) + x ^ (-b)) / s.im ^ 2 := by ring
      have hlineCont : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
          Continuous (fun t : ℝ => F (σ + t * I)) := by
        intro σ hσa hσb
        refine continuous_iff_continuousAt.mpr fun t => ?_
        exact ContinuousAt.comp (g := F) (f := fun t : ℝ => σ + t * I)
          (hFdiff (σ + t * I) (by simp; exact hσa) (by simp; exact hσb)).continuousAt
          (by fun_prop)
      have hlineInt : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
          Integrable (fun t : ℝ => F (σ + t * I)) := by
        intro σ hσa hσb
        exact QSP2.integrable_of_cont_decay (hlineCont σ hσa hσb)
          (Ctail * (x ^ (-a) + x ^ (-b))) (fun t ht => by
            have h := hFlineBound (σ + t * I) (by simp; exact hσa) (by simp; exact hσb)
              (by simpa using ht)
            simpa using h)
      have hshift := QSP2.vline_eq_of_differentiable (G := F) (a := a) (b := b) hab
        (fun s h₁ h₂ => hFdiff s h₁ h₂)
        (hlineInt a (by rfl) (by linarith))
        (hlineInt b (by linarith) (by rfl))
        (Ctail * (x ^ (-a) + x ^ (-b))) hFlineBound
      have hstep : mellinInv b (qsC3CancelAux_caseBDualDext_C3d (K := K) h) x =
          mellinInv a (qsC3CancelAux_caseBDualDext_C3d (K := K) h) x := by
        unfold mellinInv
        simp only [smul_eq_mul]
        rw [hshift]
      have hab' : b = 3 / 2 + 2 * ((j + 1 : ℕ) : ℝ) := by
        dsimp [b]
        push_cast
        ring
      rw [hab'] at hstep
      exact hstep.trans ih


set_option maxHeartbeats 1000000 in
theorem qsC3CancelAux_caseB_doubleTransform_decay_C3d [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖qsTransform K (fun y : ℝ => qsTransform K h (y ^ 2)) x‖ ≤
        C * x ^ (-(A : ℝ)) := by
  let j : ℕ := A
  let σ : ℝ := 3 / 2 + 2 * (j : ℝ)
  let f : ℝ → ℂ := fun y => qsTransform K h (y ^ 2)
  let P := QSP2.caseBData (K := K) (h := h) hh
  obtain ⟨Cdec, hCdec, hdec⟩ := qsC3CancelAux_caseBDualDext_decay_strip_C3d (K := K) hh j
  have hσlow : 3 / 2 ≤ σ := by dsimp [σ, j]; nlinarith
  have hcont : Continuous (fun t : ℝ => qsC3CancelAux_caseBDualDext_C3d (K := K) h (σ + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hD := qsC3CancelAux_caseBDualDext_differentiableAt_C3d (K := K) hh (by
      have : (σ + t * I).re = σ := by simp
      rw [this]
      exact hσlow)
    exact ContinuousAt.comp (g := qsC3CancelAux_caseBDualDext_C3d (K := K) h)
      (f := fun t : ℝ => σ + t * I) hD.continuousAt (by fun_prop)
  have hlineBound : ∀ t : ℝ, 1 ≤ |t| →
      ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h (σ + t * I)‖ ≤ Cdec / t ^ 2 := by
    intro t ht
    have hre : (σ + t * I).re = σ := by simp
    have him : (σ + t * I).im = t := by simp
    have hsEq : σ = 3 / 2 + 2 * (j : ℝ) := rfl
    have hlower : 3 / 2 + 2 * (j : ℝ) ≤ (σ + t * I).re := by rw [hre, hsEq]
    have hupper : (σ + t * I).re ≤ 7 / 2 + 2 * (j : ℝ) := by
      rw [hre, hsEq]
      linarith
    have h := hdec (σ + t * I) hlower hupper
      (by rw [him]; exact ht)
    simpa [him] using h
  have hInt := QSP2.integrable_of_cont_decay hcont Cdec hlineBound
  let J : ℝ := ∫ t : ℝ, ‖qsC3CancelAux_caseBDualDext_C3d (K := K) h (σ + t * I)‖
  have hJ : 0 ≤ J := by dsimp [J]; exact integral_nonneg fun t => norm_nonneg _
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have hline : (fun t : ℝ => P.D ((3 / 2 : ℝ) + t * I)) =ᵐ[volume]
      fun t => qsC3CancelAux_caseBDualDext_C3d (K := K) h ((3 / 2 : ℝ) + t * I) := by
    filter_upwards [hne] with t ht
    have him : (((3 / 2 : ℝ) : ℂ) + t * I).im = t := by simp
    simpa [him] using qsC3CancelAux_caseBData_D_eq_Dext_C3d (K := K) hh (by simpa [him] using ht)
  refine ⟨1 + J, by positivity, ?_⟩
  intro X hX
  have hlineInt :
      ∫ t : ℝ, (((X : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + t * I))) *
        P.D (((3 / 2 : ℝ) : ℂ) + t * I)) =
      ∫ t : ℝ, (((X : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + t * I))) *
        qsC3CancelAux_caseBDualDext_C3d (K := K) h (((3 / 2 : ℝ) : ℂ) + t * I)) := by
    apply integral_congr_ae
    filter_upwards [hline] with t ht
    rw [ht]
  have hInv : mellinInv (3 / 2) P.D X =
      mellinInv (3 / 2) (qsC3CancelAux_caseBDualDext_C3d (K := K) h) X := by
    unfold mellinInv
    simp only [smul_eq_mul]
    rw [hlineInt]
  have hshift := qsC3CancelAux_caseBDualDext_mellinInv_shift_C3d (K := K) hh (x := X)
    (by positivity) j
  have hbound : qsTransform K f X =
      mellinInv σ (qsC3CancelAux_caseBDualDext_C3d (K := K) h) X := by
    calc
      qsTransform K f X = mellinInv (3 / 2) P.D X := QSP2.transform_eq P (by positivity)
      _ = mellinInv (3 / 2) (qsC3CancelAux_caseBDualDext_C3d (K := K) h) X := hInv
      _ = mellinInv σ (qsC3CancelAux_caseBDualDext_C3d (K := K) h) X := hshift.symm
  have hσA : (A : ℝ) ≤ σ := by dsimp [σ, j]; nlinarith
  have hσexp : -σ ≤ -(A : ℝ) := by linarith
  have hpow : X ^ (-σ) ≤ X ^ (-(A : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX hσexp
  have hcoef : 0 < 1 / (2 * Real.pi) ∧ 1 / (2 * Real.pi) ≤ 1 := by
    constructor
    · positivity
    · have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      simpa using one_div_le_one_div_of_le (by norm_num) hpi
  have hnorm := QSP2.norm_mellinInv_le σ (qsC3CancelAux_caseBDualDext_C3d (K := K) h) (by linarith : 0 < X)
  calc
    ‖qsTransform K f X‖ =
        ‖mellinInv σ (qsC3CancelAux_caseBDualDext_C3d (K := K) h) X‖ := by rw [hbound]
    _ ≤ (1 / (2 * Real.pi)) * X ^ (-σ) * J := by
      simpa [J] using hnorm
    _ ≤ (1 + J) * X ^ (-(A : ℝ)) := by
      calc
        (1 / (2 * Real.pi)) * X ^ (-σ) * J ≤ X ^ (-σ) * J := by
          have h₁ := mul_le_mul_of_nonneg_right hcoef.2
            (Real.rpow_nonneg (by linarith : 0 ≤ X) (-σ))
          have h₂ := mul_le_mul_of_nonneg_right h₁ hJ
          simpa using h₂
        _ ≤ X ^ (-(A : ℝ)) * J := mul_le_mul_of_nonneg_right hpow hJ
        _ ≤ (1 + J) * X ^ (-(A : ℝ)) := by
          have hXpow : 0 ≤ X ^ (-(A : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc
            X ^ (-(A : ℝ)) * J = J * X ^ (-(A : ℝ)) := by ring
            _ ≤ (1 + J) * X ^ (-(A : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hXpow



end ArtinPrimitiveRoots.A2
