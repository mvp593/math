import ArtinPrimitiveRoots.Theta.TorusIndPart23

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]


/-! ## Complex places -/

/-- Sections of the spherical principal series of `PGL₂(ℂ)` with parameter `s` (normalized
absolute value `|y|_ℂ = |y|²`): `f(n(x) a(y) g) = |y|_ℂ^{1/2+s} f(g)`, smooth. -/
def IsSectionC (s : ℂ) (f : PGL2 ℂ → ℂ) : Prop :=
  ∀ (x : ℂ) (y : ℂˣ) (g : PGL2 ℂ),
    f (QuotientGroup.mk (upperM ℂ x) * QuotientGroup.mk (diagM ℂ y) * g) =
      ((Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)) * f g

/-- **ind:complex-spherical** (03:316–318): `f°(g) = (|det g| / (|g₂₁|²+|g₂₂|²))^{1+2s}` is the
spherical section (invariant under `PU(2)`, value 1 at 1). -/
def sphericalC (s : ℂ) (g : GL (Fin 2) ℂ) : ℂ :=
  ((‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
      (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 + ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) : ℝ) : ℂ) ^
    (1 + 2 * s)

theorem torusIndAux_sphericalC_bottomRow_pos (g : GL (Fin 2) ℂ) :
    0 < ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 := by
  by_cases h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      intro h11
      apply g.det_ne_zero
      rw [Matrix.det_fin_two, h10, h11]
      simp
    positivity
  · positivity

theorem torusIndAux_sphericalC_scalar_invariant (s : ℂ) (c : ℂˣ)
    (g : GL (Fin 2) ℂ) :
    sphericalC s (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) = sphericalC s g := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := g
  let r := ‖(c : ℂ)‖ ^ 2
  have hc : r ≠ 0 := by
    have hcn : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
    exact pow_ne_zero 2 hcn
  have hdet : ‖((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det‖ =
        r * ‖G.det‖ := by
    simp [G, r, Matrix.det_mul, Matrix.GeneralLinearGroup.scalar, Matrix.det_fin_two,
      norm_mul, pow_two]
  have h10 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (c : ℂ) * G 1 0 := by
    simp [G, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (c : ℂ) * G 1 1 := by
    simp [G, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have hden :
      ‖((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :
          GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :
          GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
      r * (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2) := by
    rw [h10, h11, norm_mul, norm_mul]
    dsimp [r]
    ring
  have hratio :
      (r * ‖G.det‖) / (r * (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2)) =
        ‖G.det‖ / (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2) := by
    field_simp [hc, (torusIndAux_sphericalC_bottomRow_pos g).ne']
  unfold sphericalC
  rw [hdet, hden, hratio]

theorem torusIndAux_sphericalC_leftBorel (s : ℂ) (x : ℂ) (y : ℂˣ)
    (g : GL (Fin 2) ℂ) :
    sphericalC s (upperM ℂ x * diagM ℂ y * g) =
      ((Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)) * sphericalC s g := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := g
  let B : GL (Fin 2) ℂ := upperM ℂ x * diagM ℂ y
  let r : ℝ := ‖G.det‖ / (‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2)
  have hden : 0 < ‖G 1 0‖ ^ 2 + ‖G 1 1‖ ^ 2 := torusIndAux_sphericalC_bottomRow_pos g
  have hy : 0 < ‖(y : ℂ)‖ := norm_pos_iff.mpr y.ne_zero
  have hdetB : (B : Matrix (Fin 2) (Fin 2) ℂ).det = (y : ℂ) := by
    simp [B, upperM, diagM, Matrix.det_fin_two]
  have hdet : ((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
      (y : ℂ) * G.det := by
    change ((B : Matrix (Fin 2) (Fin 2) ℂ) * G).det = _
    rw [Matrix.det_mul, hdetB]
  have h10 : ((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = G 1 0 := by
    simp [B, G, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = G 1 1 := by
    simp [B, G, upperM, diagM, Matrix.mul_apply, Fin.sum_univ_two]
  have hratio :
      ‖((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
            ‖((B * g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) =
        ‖(y : ℂ)‖ * r := by
    rw [hdet, norm_mul, h10, h11]
    dsimp [r]
    ring
  have hfactor :
      ((‖(y : ℂ)‖ * r : ℝ) : ℂ) ^ (1 + 2 * s) =
        ((‖(y : ℂ)‖ : ℝ) : ℂ) ^ (1 + 2 * s) * (r : ℂ) ^ (1 + 2 * s) := by
    rw [Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (le_of_lt (div_pos (norm_pos_iff.mpr g.det_ne_zero) hden)) _
  have hnormpow :
      ((Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)) =
        ((‖(y : ℂ)‖ : ℝ) : ℂ) ^ (1 + 2 * s) := by
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show (1 + 2 * s : ℂ) = (2 : ℂ) * ((1 : ℂ) / 2 + s) by ring]
    symm
    simpa using Complex.cpow_mul_ofReal_nonneg (norm_nonneg _) 2 ((1 : ℂ) / 2 + s)
  unfold sphericalC
  rw [hratio, hfactor, hnormpow]

theorem sphericalC_isSection (s : ℂ) :
    ∃ f : PGL2 ℂ → ℂ, IsSectionC s f ∧ ∀ g : GL (Fin 2) ℂ, f (QuotientGroup.mk g) = sphericalC s g := by
  classical
  let f : PGL2 ℂ → ℂ := Quotient.lift (sphericalC s) (by
    intro g h hgh
    have hcent : g⁻¹ * h ∈ Subgroup.center (GL (Fin 2) ℂ) :=
      QuotientGroup.leftRel_apply.mp hgh
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcent
    obtain ⟨c, hc⟩ := hcent
    have hmat : h = Matrix.GeneralLinearGroup.scalar (Fin 2) c * g := by
      calc
        h = g * (g⁻¹ * h) := by group
        _ = g * Matrix.GeneralLinearGroup.scalar (Fin 2) c := by rw [hc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :=
          (Matrix.GeneralLinearGroup.scalar_commute c g).symm
    calc
      sphericalC s g =
          sphericalC s (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) :=
        (torusIndAux_sphericalC_scalar_invariant s c g).symm
      _ = sphericalC s h := by rw [hmat])
  refine ⟨f, ?_, ?_⟩
  · intro x y g
    obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective g
    have hquot : QuotientGroup.mk (upperM ℂ x) * QuotientGroup.mk (diagM ℂ y) * g =
        QuotientGroup.mk (upperM ℂ x * diagM ℂ y * G) := by
      rw [← hG]
      simp [map_mul, mul_assoc]
    have hg : f g = sphericalC s G := by
      rw [← hG]
      rfl
    calc
      f (QuotientGroup.mk (upperM ℂ x) * QuotientGroup.mk (diagM ℂ y) * g) =
          f (QuotientGroup.mk (upperM ℂ x * diagM ℂ y * G)) := by rw [hquot]
      _ = sphericalC s (upperM ℂ x * diagM ℂ y * G) := rfl
      _ = ((Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)) *
          sphericalC s G := torusIndAux_sphericalC_leftBorel s x y G
      _ = ((Complex.normSq (y : ℂ) : ℂ) ^ ((1 : ℂ) / 2 + s)) * f g := by rw [hg]
  · intro G
    rfl

end ArtinPrimitiveRoots.A1.Theta
