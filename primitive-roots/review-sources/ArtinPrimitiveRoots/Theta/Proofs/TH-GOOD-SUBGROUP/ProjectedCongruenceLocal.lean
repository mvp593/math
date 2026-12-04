import ArtinPrimitiveRoots.Theta.Proofs.TH_CLASSICAL.Helpers

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical MatrixGroups
noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

set_option maxHeartbeats 400000 in
theorem projected_congruence_local (P : CoverPackage D S H A) (v : FinPlace F) (t : ℕ) (ht : (P.loc v).m0 ≤ t)
      (g : SL(2, v.adicCompletion F))
      (hprec : ∀ i l : Fin 2,
        Valued.v (g i l - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i l) ≤
          WithZero.exp (-((max t 1 : ℕ) : ℤ))) :
      ∃ a ∈ (P.loc v).Kc t, (P.loc v).pr a = QuotientGroup.mk (g : GL (Fin 2) _) := by
  classical
  have hr : WithZero.exp (-((max t 1 : ℕ) : ℤ)) <
      (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hbnd (i l : Fin 2) :
      Valued.v (g i l - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i l) ≤
        WithZero.exp (-(t : ℤ)) :=
    (hprec i l).trans (WithZero.exp_le_exp.mpr (by omega))
  have ha : Valued.v (g 0 0) = 1 := by
    have hclose : Valued.v (g 0 0 - 1) < 1 := by simpa using (hprec 0 0).trans_lt hr
    simpa only [map_one] using Valued.v.map_eq_of_sub_lt
      (x := (1 : v.adicCompletion F)) (y := g 0 0) (by simpa using hclose)
  have ha0 : g 0 0 ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, map_zero] using ha)
  let u : (v.adicCompletion F)ˣ := Units.mk0 (g 0 0) ha0
  have hc : g 1 0 / g 0 0 ∈ ball v t := by
    change Valued.v (g 1 0 / g 0 0) ≤ WithZero.exp (-(t : ℤ))
    rw [Valuation.map_div, ha, div_one]
    simpa using hbnd 1 0
  have hb : g 0 1 / g 0 0 ∈ ball v t := by
    change Valued.v (g 0 1 / g 0 0) ≤ WithZero.exp (-(t : ℤ))
    rw [Valuation.map_div, ha, div_one]
    simpa using hbnd 0 1
  have hu : ((u ^ 2 : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 ∈ ball v t := by
    change Valued.v (((u ^ 2 : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) ≤
      WithZero.exp (-(t : ℤ))
    have he : ((u ^ 2 : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 =
        (g 0 0 - 1) * (g 0 0 + 1) := by simp [u]; ring
    rw [he, map_mul]
    have hp : Valued.v (g 0 0 + 1) ≤ 1 := by
      simpa only [ha, map_one, max_self] using Valued.v.map_add (g 0 0) 1
    calc
      Valued.v (g 0 0 - 1) * Valued.v (g 0 0 + 1) ≤
          Valued.v (g 0 0 - 1) * 1 := mul_le_mul_of_nonneg_left hp zero_le
      _ = Valued.v (g 0 0 - 1) := mul_one _
      _ ≤ WithZero.exp (-(t : ℤ)) := by simpa using hbnd 0 0
  let a : (P.loc v).L := (P.loc v).nbar (Multiplicative.ofAdd (g 1 0 / g 0 0)) *
    (P.loc v).a (u ^ 2) * (P.loc v).n (Multiplicative.ofAdd (g 0 1 / g 0 0))
  have hamem : a ∈ (P.loc v).Kc t :=
    ((P.loc v).Kc t).mul_mem
      (((P.loc v).Kc t).mul_mem ((P.loc v).nbar_Kc t ht _ hc) ((P.loc v).a_Kc t ht _ hu))
      ((P.loc v).n_Kc t ht _ hb)
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hword : (QuotientGroup.mk (g : GL (Fin 2) _) : PGL2 (v.adicCompletion F)) =
      QuotientGroup.mk (lowerM _ (g 1 0 / g 0 0) * diagM _ (u ^ 2) *
        upperM _ (g 0 1 / g 0 0)) := by
    change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
    apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨u, ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i l
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    fin_cases i <;> fin_cases l
    all_goals
      simp [u, lowerM, diagM, upperM, Matrix.scalar, Matrix.diagonal,
        Matrix.mul_apply, Fin.sum_univ_two]
      <;> field_simp [ha0]
      <;> linear_combination hdet
  refine ⟨a, hamem, ?_⟩
  rw [hword]
  simp only [a, map_mul, (P.loc v).pr_nbar, (P.loc v).pr_a, (P.loc v).pr_n,
    ← QuotientGroup.mk_mul]

end ArtinPrimitiveRoots.A1.Theta
