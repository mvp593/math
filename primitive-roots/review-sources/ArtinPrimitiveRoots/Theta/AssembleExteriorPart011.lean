import ArtinPrimitiveRoots.Theta.AssembleExteriorPart010

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open Module

variable {F : Type} [Field F] [NumberField F]


/-! ## P-ASSEMBLE -/

section Assemble

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

attribute [local instance] thetaExterior_residue_maximal thetaExterior_residue_field

/-- **cor:theta-exterior-coefficient** (family form, eq:theta-exterior-coefficient): from `Wv_table`. -/
theorem theta_exterior_coefficient {C : ThetaCover D S H A} {𝓛 : Finset (SChar S)}
    (TF : ThetaFamily C 𝓛) (Bd : BData S H) (𝔄 : Ideal (𝓞 F)) (h𝔄 : S.IsExterior 𝔄) (a : Fˣ)
    (ha : S.IsGen (a : F) 𝔄 ∧ Bd.Allowed a) :
    (Function.mulSupport fun v : {v : FinPlace F // v ∉ S.Sf} => TF.Wv v.1 (C.a v.1 (toLoc v.1 a))).Finite ∧
    (∀ (c n : Ideal (𝓞 F)) (cg : Fˣ), Squarefree c → 𝔄 = c * n ^ 3 →
      S.IsGen (cg : F) c ∧ Bd.Allowed cg →
      ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, TF.Wv v.1 (C.a v.1 (toLoc v.1 a)) =
        gamma D S A 2 c (cg : F) * ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) *
          (((Ideal.absNorm n : ℝ))⁻¹ : ℝ)) ∧
    ((∀ c n : Ideal (𝓞 F), Squarefree c → 𝔄 ≠ c * n ^ 3) →
      ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, TF.Wv v.1 (C.a v.1 (toLoc v.1 a)) = 0) := by
  classical
  have htable (v : FinPlace F) (hv : v ∉ S.Sf) :
      TF.Wv v (C.a v (toLoc v a)) =
        sphericalTable D A v (ordv v (toLoc v a)) (unitPart v (toLoc v a)) := by
    let e := ordv v (toLoc v a)
    let u := unitPart v (toLoc v a)
    have hdecomp : toLoc v a =
        (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e * u := by
      change toLoc v a =
        (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e *
          (toLoc v a *
            (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ (-e))
      have hcancel : (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e *
          (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ (-e) = 1 := by
        rw [← zpow_add]
        simp
      calc
        toLoc v a = toLoc v a * 1 := by simp
        _ = toLoc v a *
            ((toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e *
              (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ (-e)) := by
          rw [hcancel, mul_one]
        _ = (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e *
              (toLoc v a *
                (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ (-e)) := by ac_rfl
    have hu : IsLocUnit v u := assembleAux_unitPart_isLocUnit v (toLoc v a)
    calc
      TF.Wv v (C.a v (toLoc v a)) =
          TF.Wv v (C.a v
            ((toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) ^ e * u)) := by
        rw [hdecomp]
      _ = sphericalTable D A v e u := TF.Wv_table v hv e u hu.1 hu.2
      _ = sphericalTable D A v (ordv v (toLoc v a)) (unitPart v (toLoc v a)) := by
        simp [e, u]
  have hfun :
      (fun v : {v : FinPlace F // v ∉ S.Sf} => TF.Wv v.1 (C.a v.1 (toLoc v.1 a))) =
        fun v => sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a))
          (unitPart v.1 (toLoc v.1 a)) := by
    funext v
    exact htable v.1 v.2
  obtain ⟨hfinite, hvalue, hzero⟩ :=
    sphericalTable_product D S A H Bd 𝔄 h𝔄 a ha
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hfinite
  · intro c n cg hsq hAn hgen
    rw [hfun]
    exact hvalue c n cg hsq hAn hgen
  · intro hnot
    rw [hfun]
    exact hzero hnot


end Assemble

end ArtinPrimitiveRoots.A1.Theta
