import ArtinPrimitiveRoots.A2.Poisson.MissingPart005

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
theorem poissonAux_po_gen_ratio_mem_R (I : S.ExtIdeal) (a : Fˣ)
    (ha : S.IsGen (a : F) I.1) :
    ((R.exterior.genR I : F) / (a : F)) ∈ S.R := by
  have hg : S.IsGen (R.exterior.genR I : F) I.1 := by
    rw [R.exterior.genR_val]
    exact (bc.gen_spec I).1
  change ∀ v : FinPlace F, v ∉ S.Sf →
    HeightOneSpectrum.valuation F v ((R.exterior.genR I : F) / (a : F)) ≤ 1
  intro v hv
  have hcount := poissonAux_po_count_spanSingleton_div v (R.exterior.genR I : F) (a : F)
    hg.2.1 a.ne_zero
  rw [hg.2.2 v hv, ha.2.2 v hv, sub_self] at hcount
  have hlog := poissonAux_po_count_spanSingleton_eq_neg_log_valuation v
    ((R.exterior.genR I : F) / (a : F)) (div_ne_zero hg.2.1 a.ne_zero)
  rw [hcount] at hlog
  have hlog0 : WithZero.log
      (HeightOneSpectrum.valuation F v ((R.exterior.genR I : F) / (a : F))) = 0 := by
    linarith
  have hv0 : HeightOneSpectrum.valuation F v ((R.exterior.genR I : F) / (a : F)) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr (div_ne_zero hg.2.1 a.ne_zero)
  have hv1 : HeightOneSpectrum.valuation F v ((R.exterior.genR I : F) / (a : F)) = 1 := by
    have h := WithZero.exp_log hv0
    rw [hlog0] at h
    simpa using h.symm
  rw [hv1]

theorem poissonAux_po_gen_lt_one (I : S.ExtIdeal) (v : FinPlace F)
    (hvI : v.asIdeal ∣ I.1) :
    HeightOneSpectrum.valuation F v (R.exterior.genR I : F) < 1 := by
  have hg : S.IsGen (R.exterior.genR I : F) I.1 := by
    rw [R.exterior.genR_val]
    exact (bc.gen_spec I).1
  have hI0 : I.1 ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using I.2.1
  have hcountI : 0 < FractionalIdeal.count F v (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [FractionalIdeal.count_coe F v hI0]
    exact_mod_cast Nat.pos_of_ne_zero
      ((Associates.count_ne_zero_iff_dvd hI0 v.irreducible).2 hvI)
  have hvS : v ∉ S.Sf := fun hv => I.2.2 v hv (Ideal.le_of_dvd hvI)
  have hcountg := hg.2.2 v hvS
  have hlog := poissonAux_po_count_spanSingleton_eq_neg_log_valuation v
    (R.exterior.genR I : F) hg.2.1
  rw [hcountg] at hlog
  have hloglt : WithZero.log (HeightOneSpectrum.valuation F v (R.exterior.genR I : F)) < 0 := by
    linarith
  have hgval0 : HeightOneSpectrum.valuation F v (R.exterior.genR I : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr hg.2.1
  calc
    HeightOneSpectrum.valuation F v (R.exterior.genR I : F) =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F v (R.exterior.genR I : F))) :=
      (WithZero.exp_log hgval0).symm
    _ < 1 := WithZero.exp_lt_one_iff.mpr hloglt

theorem poissonAux_po_e_add (S : SData F CE condη) (A : AddCharData F)
    (x y : S.FS) : S.e A (x + y) = S.e A x * S.e A y := by
  unfold SData.e
  have hfin : (∏ v : S.Sf, A.ψ v.1 ((x + y).1 v)) =
      (∏ v : S.Sf, A.ψ v.1 (x.1 v)) * ∏ v : S.Sf, A.ψ v.1 (y.1 v) := by
    calc
      _ = ∏ v : S.Sf, A.ψ v.1 (x.1 v) * A.ψ v.1 (y.1 v) := by
        apply Finset.prod_congr rfl
        intro v hv
        exact (A.ψ v.1).map_add_eq_mul (x.1 v) (y.1 v)
      _ = _ := Finset.prod_mul_distrib
  have harch : (∏ w : InfinitePlace F, psiC ((x + y).2 w)) =
      (∏ w : InfinitePlace F, psiC (x.2 w)) * ∏ w : InfinitePlace F, psiC (y.2 w) := by
    calc
      _ = ∏ w : InfinitePlace F, psiC (x.2 w) * psiC (y.2 w) := by
        apply Finset.prod_congr rfl
        intro w hw
        dsimp [psiC]
        have harg : -(4 * Real.pi * Complex.I *
          (((x.2 w).re : ℂ) + ((y.2 w).re : ℂ))) =
            -(4 * Real.pi * Complex.I * ((x.2 w).re : ℂ)) +
            -(4 * Real.pi * Complex.I * ((y.2 w).re : ℂ)) := by ring
        rw [Complex.ofReal_add, harg, Complex.exp_add]
      _ = _ := Finset.prod_mul_distrib
  rw [hfin, harch]
  ring

theorem poissonAux_po_e_diagR_one (S : SData F CE condη) (D : FieldData F)
    (A : AddCharData F) (x : S.R) : S.e A (S.diag (x : F)) = 1 := by
  have hx : S.diag (x : F) ∈ S.diagR := ⟨x, rfl⟩
  have hAnn : S.diag (x : F) ∈ S.annihilator A S.diagR := by
    rw [← S.diagR_eq_annihilator D A]
    exact hx
  have h1 : S.diag (1 : F) ∈ S.diagR := ⟨1, rfl⟩
  have h := hAnn (S.diag (1 : F)) h1
  simpa [SData.diag] using h

theorem poissonAux_po_chiIdealPow_six (D : FieldData F) (S : SData F CE condη)
    (I : Ideal (𝓞 F)) (y : F)
    (hy : ∀ v : FinPlace F, v.asIdeal ∣ I →
      HeightOneSpectrum.valuation F v y = 1) :
    chiIdealPow D I y 1 ^ 6 = 1 := by
  classical
  let SB := a2_bridge_SYMBOL D S
  unfold chiIdealPow
  have hprod (s : Multiset ℂ) : s.prod ^ 6 = (s.map fun z => z ^ 6).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih => simp [mul_pow, ih]
  rw [hprod]
  apply Multiset.prod_eq_one
  intro z hz
  obtain ⟨z₀, hz₀, hpow⟩ := Multiset.mem_map.mp hz
  rw [← hpow]
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hz₀
  by_cases hp : P.IsPrime ∧ P ≠ ⊥
  · simp only [dif_pos hp]
    let v : FinPlace F := ⟨P, hp.1, hp.2⟩
    have hvI : v.asIdeal ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hres : residue v y ≠ 0 :=
      (SB.residue_ne_zero v y (by rw [hy v hvI])).2 (hy v hvI)
    rw [SB.chiPow_nonzero v y 1 hres]
    simpa using SB.chi_six v y hres
  · simp [hp]

theorem poissonAux_po_chiIdealPow_sixArg (D : FieldData F) (S : SData F CE condη)
    (I : Ideal (𝓞 F)) (hI : S.IsExterior I) (y : F)
    (hy : ∀ v : FinPlace F, v.asIdeal ∣ I →
      HeightOneSpectrum.valuation F v y = 1) :
    chiIdealPow D I (y ^ 6) 1 = 1 := by
  classical
  let SB := a2_bridge_SYMBOL D S
  unfold chiIdealPow
  apply Multiset.prod_eq_one
  intro z hz
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hz
  by_cases hp : P.IsPrime ∧ P ≠ ⊥
  · simp only [dif_pos hp]
    let v : FinPlace F := ⟨P, hp.1, hp.2⟩
    have hvI : v.asIdeal ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hvS : v ∉ S.Sf := fun hv => hI.2 v hv (Ideal.le_of_dvd hvI)
    have hy1 : HeightOneSpectrum.valuation F v y = 1 := hy v hvI
    have hy_le : HeightOneSpectrum.valuation F v y ≤ 1 := hy1.le
    have hres : residue v y ≠ 0 := (SB.residue_ne_zero v y hy_le).2 hy1
    have hyPow : HeightOneSpectrum.valuation F v (y ^ 6) = 1 := by
      rw [map_pow, hy1]
      norm_num
    have hresPow : residue v (y ^ 6) ≠ 0 :=
      (SB.residue_ne_zero v (y ^ 6) hyPow.le).2 hyPow
    have hchi1 : chi D v 1 = 1 := by
      have hchi0 := SB.chi_six v y hres
      have hchiNe : chi D v y ≠ 0 := by
        intro h
        rw [h] at hchi0
        norm_num at hchi0
      have hone : HeightOneSpectrum.valuation F v (1 : F) ≤ 1 := by simp
      have hmul := SB.chi_mul v hvS y 1 hy_le hone
      have hmul' : chi D v y * chi D v 1 = chi D v y * 1 := by
        simpa using hmul.symm
      exact mul_left_cancel₀ hchiNe hmul'
    have hchiPow : ∀ n : ℕ, chi D v (y ^ n) = chi D v y ^ n := by
      intro n
      induction n with
      | zero => simp [hchi1]
      | succ n ih =>
          have hyn : HeightOneSpectrum.valuation F v (y ^ n) ≤ 1 := by
            rw [map_pow, hy1]
            simp
          calc
            chi D v (y ^ (n + 1)) = chi D v (y ^ n * y) := by rw [pow_succ]
            _ = chi D v (y ^ n) * chi D v y := SB.chi_mul v hvS (y ^ n) y hyn hy_le
            _ = chi D v y ^ (n + 1) := by rw [ih, pow_succ]
    rw [SB.chiPow_nonzero v (y ^ 6) 1 hresPow, zpow_one, hchiPow 6,
      SB.chi_six v y hres]
  · simp [hp]

theorem poissonAux_po_chiIdealPow_congr (I : Ideal (𝓞 F)) (hI : S.IsExterior I)
    (x y : F)
    (hxy : ∀ v : FinPlace F, v.asIdeal ∣ I →
      HeightOneSpectrum.valuation F v x ≤ 1 ∧
      HeightOneSpectrum.valuation F v y ≤ 1 ∧
      HeightOneSpectrum.valuation F v (x - y) < 1) :
    chiIdealPow D I x 1 = chiIdealPow D I y 1 := by
  classical
  let SB := a2_bridge_SYMBOL D S
  unfold chiIdealPow
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  by_cases hp : P.IsPrime ∧ P ≠ ⊥
  · simp only [dif_pos hp]
    let v : FinPlace F := ⟨P, hp.1, hp.2⟩
    have hvI : v.asIdeal ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hres := SB.residue_congr v x y (hxy v hvI).1 (hxy v hvI).2.1 (hxy v hvI).2.2
    simpa only [chiPow, zpow_one] using
      (show (if residue v x = 0 then (0 : ℂ) else chi D v x) =
          (if residue v y = 0 then (0 : ℂ) else chi D v y) by
        rw [hres, SB.chi_congr v x y hres])
  · simp [hp]


end Poisson

end ArtinPrimitiveRoots.A2
