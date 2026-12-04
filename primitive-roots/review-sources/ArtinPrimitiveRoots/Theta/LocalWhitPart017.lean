import ArtinPrimitiveRoots.Theta.LocalWhitPart016

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- **wh:tau-tame**: `τ(s) e_k = A_k(s) e_{-k} + q^{2s-1} G(ρ^{k-1}) e_{k+1}` with
`G(ρ^j) = q^{1/2} g_{2j}`. -/
theorem local_coefficient_tame (L : FinLocalCover D H v) (T : TorusRep D H v)
    (B : TameTorusBasis T) (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (s : ℂ) (hs : 0 < s.re) (τ : T.V →ₗ[ℂ] T.V)
    (hτ : ∀ f ∈ sectionSpace L T s, jacquet L A μ (intertwine L μ f) = τ (jacquet L A μ f))
    (k : ZMod 3) :
    τ (B.e k) = tauDiag v s k • B.e (-k) +
      ((qv v : ℂ) ^ (2 * s - 1) * ((qv v : ℂ) ^ ((1 : ℂ) / 2) *
        gaussLoc D A v (2 * ((k.val : ℤ) - 1)))) • B.e (k + 1) := by
  classical
  obtain ⟨φ, hφ, hφc, hhat, hf, hJ⟩ :=
    localWhitAux_localCoeff_jacquet_surjective L T A μ s (B.e k)
  obtain ⟨Nφ, hSupport⟩ := localWhitAux_localCoeff_compactSupport_in_ball T φ hφc
  let f : L.L → T.V := bigCell L T s φ
  obtain ⟨hint, hfTarget⟩ := intertwine_isSection L T μ s hs f hf
  obtain ⟨NJ, hstable⟩ := jacquet_stable L T.weyl A μ (-s) (intertwine L μ f) hfTarget
  let N : ℕ := max 1 (max Nφ NJ)
  have hballMono {a b : ℕ} (hab : a ≤ b) :
      ball v (-(a : ℤ)) ⊆ ball v (-(b : ℤ)) := by
    intro x hx
    simp only [ball, Set.mem_setOf_eq, Int.neg_neg] at hx ⊢
    exact hx.trans (WithZero.exp_le_exp.mpr (by exact_mod_cast hab))
  have hSupportN : tsupport φ ⊆ ball v (-(N : ℤ)) :=
    hSupport.trans (hballMono ((Nat.le_max_left Nφ NJ).trans (Nat.le_max_right 1 _)))
  have hstableN : jacquetTrunc L A μ N (intertwine L μ f) =
      jacquet L A μ (intertwine L μ f) := by
    exact hstable N ((Nat.le_max_right Nφ NJ).trans (Nat.le_max_right 1 _))
  calc
    τ (B.e k) = τ (jacquet L A μ f) := by rw [hJ]
    _ = jacquet L A μ (intertwine L μ f) := (hτ f hf).symm
    _ = jacquetTrunc L A μ N (intertwine L μ f) := hstableN.symm
    _ = ∫ x, ∫ y in ball v (-(N : ℤ)), A.ψ v (-y) •
          f (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) ∂μ.μ ∂μ.μ :=
      localWhitAux_localCoeff_jacquetTrunc_swap L T A μ s φ hs hf N
    _ = ∫ x, if hx : x ≠ 0 then
          if hu : (((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
              ball v (-(N : ℤ)) then
            ((absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s)) •
              T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹))
                (A.ψ v (((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) • B.e k)
          else 0
        else 0 ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards with x
      simpa [f] using
        (localWhitAux_localCoeff_innerFourier L T A μ s φ hφ hφc (B.e k) hhat N hSupportN x)
    _ = _ := by
      exact localWhitAux_inverse_kernel_integral T B A μ hv hd s hs N (Nat.le_max_left 1 _) k

/-- **wh:tau-rank**: at `s0 = 1/6`, `range τ = ℂ u` with `u = shellVec` of the Weyl basis. -/
theorem local_coefficient_rank_one (L : FinLocalCover D H v) (T : TorusRep D H v)
    (B : TameTorusBasis T) (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (τ : T.V →ₗ[ℂ] T.V)
    (hτ : ∀ f ∈ sectionSpace L T (1 / 6),
      jacquet L A μ (intertwine L μ f) = τ (jacquet L A μ f)) :
    LinearMap.range τ = Submodule.span ℂ {shellVec D A B.weyl} := by
  classical
  have hAdd : T.weyl.nacg.toAddCommMonoid = T.nacg.toAddCommMonoid := rfl
  have hModule : T.weyl.nsp.toModule = T.nsp.toModule := rfl
  cases hAdd
  cases hModule
  have hs : (0 : ℝ) < (1 / 6 : ℂ).re := by norm_num
  have hmatrix (k : ZMod 3) :=
    local_coefficient_tame L T B A μ hv hd (1 / 6 : ℂ) hs τ hτ k
  let q : ℂ := qv v
  let a : ℂ := q ^ (-(1 / 6 : ℂ)) * gaussLoc D A v (-2)
  let b : ℂ := q ^ (-(1 / 6 : ℂ)) * gaussLoc D A v 2
  let u : T.V := shellVec D A (T := T.weyl) B.weyl
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (qv_gt_one v)))
  have hpow : q ^ (2 * (1 / 6 : ℂ) - 1) * q ^ ((1 : ℂ) / 2) =
      q ^ (-(1 / 6 : ℂ)) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    ring
  have hpowHalf : (((qv v : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (qv v : ℂ) ^ (-(1 / 2 : ℂ)) := by
    simpa using Complex.ofReal_cpow
      (le_of_lt (lt_trans zero_lt_one (qv_gt_one v))) (-(1 / 2 : ℝ))
  have hgauss0 : gaussLoc D A v 0 = -q ^ (-(1 / 2 : ℂ)) := by
    rw [localWhitAux_gaussLoc_zero D A v hv hd, hpowHalf]
  have hu : u = B.e 0 + a • B.e 1 := by
    have hidx : (-2 : ZMod 3) = 1 := by decide
    simp [u, a, q, shellVec, TameTorusBasis.weyl, hidx]
    rfl
  have hcol0 : τ (B.e 0) = u := by
    calc
      τ (B.e 0) = B.e 0 + a • B.e 1 := by
        rw [hmatrix 0, localWhitAux_tauDiag_sixth_zero]
        have hidx : 2 * (((0 : ZMod 3).val : ℤ) - 1) = -2 := by norm_num
        rw [hidx, ← mul_assoc, show (qv v : ℂ) = q by rfl, hpow]
        simp [a, q]
      _ = u := hu.symm
  have hscalarCancel : q ^ (-(2 / 3 : ℂ)) +
      q ^ (-(1 / 6 : ℂ)) * (-q ^ (-(1 / 2 : ℂ))) = 0 := by
    calc
      q ^ (-(2 / 3 : ℂ)) + q ^ (-(1 / 6 : ℂ)) * (-q ^ (-(1 / 2 : ℂ))) =
          q ^ (-(2 / 3 : ℂ)) - q ^ (-(1 / 6 : ℂ)) * q ^ (-(1 / 2 : ℂ)) := by ring
      _ = q ^ (-(2 / 3 : ℂ)) - q ^ (-(1 / 6 : ℂ) + -(1 / 2 : ℂ)) := by
        rw [← Complex.cpow_add _ _ hq0]
      _ = 0 := by congr 1 <;> norm_num
  have hcol1 : τ (B.e 1) = 0 := by
    rw [hmatrix 1, localWhitAux_tauDiag_sixth_one]
    have hv1 : (1 : ZMod 3).val = 1 := by decide
    have hidx : 2 * (((1 : ZMod 3).val : ℤ) - 1) = 0 := by rw [hv1]; norm_num
    rw [hidx, hgauss0]
    rw [show (-1 : ZMod 3) = 2 by decide, show (1 : ZMod 3) + 1 = 2 by decide]
    rw [← mul_assoc, show (qv v : ℂ) = q by rfl, hpow]
    rw [← add_smul, hscalarCancel, zero_smul]
  have hgaussprod : gaussLoc D A v 2 * gaussLoc D A v (-2) = 1 :=
    gaussLoc_mul_neg D A v hv hd 2 (by norm_num)
  have hscalarB : b * a = q ^ (-(1 / 3 : ℂ)) := by
    dsimp [a, b]
    calc
      (q ^ (-(1 / 6 : ℂ)) * gaussLoc D A v 2) *
          (q ^ (-(1 / 6 : ℂ)) * gaussLoc D A v (-2)) =
          (q ^ (-(1 / 6 : ℂ)) * q ^ (-(1 / 6 : ℂ))) *
            (gaussLoc D A v 2 * gaussLoc D A v (-2)) := by ring
      _ = q ^ (-(1 / 3 : ℂ)) := by
        rw [← Complex.cpow_add _ _ hq0, hgaussprod]
        congr 1
        ring
  have hcol2 : τ (B.e 2) = b • u := by
    rw [hmatrix 2, localWhitAux_tauDiag_sixth_two]
    have hv2 : (2 : ZMod 3).val = 2 := by decide
    have hidx : 2 * (((2 : ZMod 3).val : ℤ) - 1) = 2 := by rw [hv2]; norm_num
    rw [hidx]
    rw [show (-2 : ZMod 3) = 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide]
    rw [← mul_assoc, show (qv v : ℂ) = q by rfl, hpow]
    rw [hu, smul_add, smul_smul, hscalarB, add_comm]
  have hcol (k : ZMod 3) : τ (B.e k) ∈ Submodule.span ℂ {u} := by
    have hkcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.val_lt; omega
    rcases hkcases with hk0 | hk1 | hk2
    · have hk : k = 0 := ZMod.val_injective 3 (by simpa using hk0)
      rw [hk, hcol0]
      exact Submodule.subset_span (Set.mem_singleton u)
    · have hk : k = 1 := ZMod.val_injective 3 (by
        rw [show (1 : ZMod 3).val = 1 by decide]
        exact hk1)
      rw [hk, hcol1]
      exact Submodule.zero_mem _
    · have hk : k = 2 := ZMod.val_injective 3 (by rw [show (2 : ZMod 3).val = 2 by decide]; exact hk2)
      rw [hk, hcol2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have himage (x : T.V) : τ x ∈ Submodule.span ℂ {u} := by
    have hx : x ∈ Submodule.span ℂ (Set.range B.e) := by
      rw [B.spans]
      exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun y _ => τ y ∈ Submodule.span ℂ {u}) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨k, rfl⟩
      exact hcol k
    · simpa using (Submodule.zero_mem (Submodule.span ℂ {u}))
    · intro x y hx hy hpx hpy
      rw [map_add]
      exact Submodule.add_mem _ hpx hpy
    · intro c x hx hpx
      rw [map_smul]
      exact Submodule.smul_mem _ c hpx
  have hrange : LinearMap.range τ ≤ Submodule.span ℂ {u} := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact himage x
  have huRange : u ∈ LinearMap.range τ := ⟨B.e 0, hcol0⟩
  have hspanRange : Submodule.span ℂ {u} ≤ LinearMap.range τ :=
    Submodule.span_le.mpr fun x hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact huRange
  change LinearMap.range τ = Submodule.span ℂ {u}
  exact le_antisymm hrange hspanRange

/-- The local theta space `Θ_v = M(1/6) I(T, 1/6) ⊆ I(T.weyl, -1/6)`. -/
def thetaSpace (L : FinLocalCover D H v) (T : TorusRep D H v) (μ : LocHaar v) :
    Submodule ℂ (L.L → T.V) :=
  Submodule.span ℂ (intertwine L μ '' {f | IsSection L T (1 / 6) f})


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
