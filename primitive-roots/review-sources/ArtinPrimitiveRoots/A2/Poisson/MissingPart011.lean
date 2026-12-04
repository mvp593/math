import ArtinPrimitiveRoots.A2.Poisson.MissingPart009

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
set_option maxHeartbeats 10000000 in
theorem poissonAux_po_e_residue_norm_one (I : S.ExtIdeal) (a : Fˣ)
    (ha : S.IsGen (a : F) I.1) (x : S.R)
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) :
    ‖S.e A (S.diag ((x : F) / (a : F)))‖ = 1 := by
  classical
  let Q : Type := ResidueRing R0.exterior I
  let g : S.R := R0.exterior.genR I
  let J : Ideal S.R := Ideal.span {g}
  let q : ℕ := Ideal.absNorm I.1
  letI : Fintype Q := R0.exterior.residueFinite I
  have hcard : Fintype.card Q = q := by
    dsimp [Q, q]
    exact R0.exterior.residue_card I
  let qMap : S.R →+* Q := Ideal.Quotient.mk J
  have hclass : qMap ((q : S.R) * x) = 0 := by
    have hkill : (Fintype.card Q) • qMap x = 0 := card_nsmul_eq_zero
    calc
      qMap ((q : S.R) * x) = qMap (q • x) := by simp [nsmul_eq_mul]
      _ = q • qMap x := map_nsmul qMap q x
      _ = 0 := by rw [← hcard]; exact hkill
  have hmem : (q : S.R) * x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hclass
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (by simpa [J] using hmem)
  have hgenRatio : ((R0.exterior.genR I : F) / (a : F)) ∈ S.R :=
    poissonAux_po_gen_ratio_mem_R (R := R0) I a ha
  let gdiv : S.R := ⟨((R0.exterior.genR I : S.R) : F) / (a : F), hgenRatio⟩
  let y : S.R := gdiv * r
  have hy : (y : F) = (q : F) * ((x : F) / (a : F)) := by
    dsimp [y, gdiv]
    have hrcast := congrArg (fun z : S.R => (z : F)) hr
    change (r : F) * (R0.exterior.genR I : F) = (q : F) * (x : F) at hrcast
    calc
      (R0.exterior.genR I : F) / (a : F) * (r : F) =
          ((r : F) * (R0.exterior.genR I : F)) / (a : F) := by
            field_simp [a.ne_zero] <;> ring
      _ = ((q : F) * (x : F)) / (a : F) := by rw [hrcast]
      _ = (q : F) * ((x : F) / (a : F)) := by ring
  let eDiag : AddChar F ℂ := {
    toFun := fun z => S.e A (S.diag z)
    map_zero_eq_one' := poissonAux_po_e_diagR_one S D A 0
    map_add_eq_mul' := by
      intro z₁ z₂
      calc
        S.e A (S.diag (z₁ + z₂)) = S.e A (S.diag z₁ + S.diag z₂) := by rw [map_add]
        _ = S.e A (S.diag z₁) * S.e A (S.diag z₂) := poissonAux_po_e_add S A _ _ }
  have hphasePow (n : ℕ) :
      S.e A (S.diag ((n : F) * ((x : F) / (a : F)))) =
        (S.e A (S.diag ((x : F) / (a : F)))) ^ n := by
    simpa [eDiag, nsmul_eq_mul] using
      (eDiag.map_nsmul_eq_pow n ((x : F) / (a : F)))
  have hphaseOne :
      S.e A (S.diag ((q : F) * ((x : F) / (a : F)))) = 1 := by
    rw [← hy]
    exact poissonAux_po_e_diagR_one S D A y
  have hqpos : 0 < q := by
    dsimp [q]
    have hI0 : I.1 ≠ 0 := by
      simpa only [Ideal.zero_eq_bot] using I.2.1
    exact Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  have hpow := hphasePow q
  rw [hphaseOne] at hpow
  have hfin : IsOfFinOrder (S.e A (S.diag ((x : F) / (a : F)))) :=
    (isOfFinOrder_iff_pow_eq_one).2 ⟨q, hqpos, hpow.symm⟩
  exact hfin.norm_eq_one

theorem poissonAux_po_chi_norm_one (D : FieldData F) (P : FinPlace F) (x : F)
    (hx : residue P x ≠ 0) : ‖chi D P x‖ = 1 := by
  let ζ : rootsOfUnity 6 (𝓞 F) := chiAlg P x
  have hζ : (ζ : (𝓞 F)ˣ) ^ 6 = 1 :=
    (mem_rootsOfUnity 6 (ζ : (𝓞 F)ˣ)).mp ζ.property
  let ζ0 : 𝓞 F := ((ζ : (𝓞 F)ˣ) : 𝓞 F)
  have hζOF : ζ0 ^ 6 = 1 := by
    simpa [ζ0] using congrArg Units.val hζ
  have hζC : (D.σ0 (algebraMap (𝓞 F) F ζ0)) ^ 6 = 1 := by
    calc
      _ = D.σ0 (algebraMap (𝓞 F) F (ζ0 ^ 6)) := by simp only [map_pow]
      _ = 1 := by rw [hζOF]; simp
  have hpow : (chi D P x) ^ 6 = 1 := by
    rw [chi, if_neg hx]
    exact hζC
  have hfin : IsOfFinOrder (chi D P x) :=
    (isOfFinOrder_iff_pow_eq_one).2 ⟨6, by norm_num, hpow⟩
  exact hfin.norm_eq_one

theorem poissonAux_po_chiPow_norm_le_one (D : FieldData F) (P : FinPlace F)
    (x : F) (j : ℤ) : ‖chiPow D P x j‖ ≤ 1 := by
  by_cases hx : residue P x = 0
  · simp [chiPow, hx]
  · simp [chiPow, hx, poissonAux_po_chi_norm_one D P x hx]

theorem poissonAux_po_multiset_map_prod_norm_le_one {α : Type*} (s : Multiset α)
    (f : α → ℂ) (hf : ∀ x, x ∈ s → ‖f x‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _)
        (ih fun x hx => hf x (Multiset.mem_cons_of_mem hx))

theorem poissonAux_po_chiIdealPow_norm_le_one (D : FieldData F) (I : Ideal (𝓞 F))
    (x : F) (j : ℤ) : ‖chiIdealPow D I x j‖ ≤ 1 := by
  unfold chiIdealPow
  apply poissonAux_po_multiset_map_prod_norm_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using poissonAux_po_chiPow_norm_le_one D ⟨P, h.1, h.2⟩ x j
  · simp [h]

set_option maxHeartbeats 3000000 in
theorem poissonAux_po_finiteGaussAt_norm_le (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (I : S.ExtIdeal) (a : Fˣ) (ha : S.IsGen (a : F) I.1) (k : S.R) :
    ‖finiteGaussAt R0 I a (k : F)‖ ≤ qI I.1 := by
  classical
  let Q : Type := ResidueRing R0.exterior I
  letI : Fintype Q := R0.exterior.residueFinite I
  let f (x : Q) : ℂ :=
    chiIdealPow D I.1 (x.out : F) 1 *
      S.e A (S.diag ((k : F) * (x.out : F) / (a : F)))
  have hf (x : Q) : ‖f x‖ ≤ 1 := by
    dsimp [f]
    have hchi : ‖chiIdealPow D I.1 (x.out : F) 1‖ ≤ 1 :=
      poissonAux_po_chiIdealPow_norm_le_one D (I.1) (x.out : F) 1
    have he := poissonAux_po_e_residue_norm_one I a ha (k * x.out) R0
    have harg : ((k * x.out : S.R) : F) / (a : F) =
        (k : F) * (x.out : F) / (a : F) := by simp
    rw [harg] at he
    rw [norm_mul]
    exact mul_le_one₀ hchi (norm_nonneg _) he.le
  have hsumEq : finiteGaussAt R0 I a (k : F) = ∑ x : Q, f x := by
    dsimp [finiteGaussAt, f]
    exact finsum_eq_sum_of_fintype _
  have hcard : (Fintype.card Q : ℝ) = qI I.1 := by
    change (Fintype.card Q : ℝ) = (Ideal.absNorm I.1 : ℝ)
    exact_mod_cast R0.exterior.residue_card I
  calc
    ‖finiteGaussAt R0 I a (k : F)‖ = ‖∑ x : Q, f x‖ := by rw [hsumEq]
    _ ≤ ∑ x : Q, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : Q, (1 : ℝ) := Finset.sum_le_sum fun x hx => hf x
    _ = (Fintype.card Q : ℝ) := by simp
    _ = qI I.1 := hcard


end Poisson

end ArtinPrimitiveRoots.A2
