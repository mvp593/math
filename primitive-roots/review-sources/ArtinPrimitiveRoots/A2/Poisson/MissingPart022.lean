import ArtinPrimitiveRoots.A2.Poisson.MissingPart021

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

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
lemma poissonAux_euler_addHom_fiber_card {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    Fintype.card {x : A // f x = b} = Fintype.card {x : A // f x = 0} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hf b
  let e : {x : A // f x = b} ≃ {x : A // f x = 0} := {
    toFun := fun x => ⟨x.1 - x₀, by simp [map_sub, x.2, hx₀]⟩
    invFun := fun x => ⟨x.1 + x₀, by simp [map_add, x.2, hx₀]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      simp [add_sub_cancel_right]
    right_inv := by
      intro x
      apply Subtype.ext
      simp [sub_add_cancel]
  }
  exact Fintype.card_congr e

lemma poissonAux_euler_addHom_card_eq_card_mul_fiber {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) :
    Fintype.card A = Fintype.card B * Fintype.card {x : A // f x = 0} := by
  calc
    Fintype.card A = ∑ x : A, (1 : ℕ) := Fintype.card_eq_sum_ones
    _ = ∑ b : B, ∑ x : {x : A // f x = b}, (1 : ℕ) :=
      (Fintype.sum_fiberwise (fun x : A => f x) (fun _ => (1 : ℕ))).symm
    _ = ∑ b : B, Fintype.card {x : A // f x = b} := by
      apply Finset.sum_congr rfl
      intro b hb
      exact (Fintype.card_eq_sum_ones (α := {x : A // f x = b})).symm
    _ = ∑ b : B, Fintype.card {x : A // f x = 0} := by
      apply Finset.sum_congr rfl
      intro b hb
      exact poissonAux_euler_addHom_fiber_card f hf b
    _ = Fintype.card B * Fintype.card {x : A // f x = 0} := by simp

lemma poissonAux_euler_sum_fiberwise_const {A B M : Type} [Fintype A] [Fintype B]
    [AddCommMonoid M] (rho : A → B) (hrho : Function.Surjective rho)
    (g : A → M) (hg : ∀ x y, rho x = rho y → g x = g y) :
    ∑ x : A, g x = ∑ b : B,
      Fintype.card {x : A // rho x = b} • g (Classical.choose (hrho b)) := by
  classical
  rw [← Fintype.sum_fiberwise rho g]
  apply Finset.sum_congr rfl
  intro b hb
  let x₀ := Classical.choose (hrho b)
  have hx₀ : rho x₀ = b := Classical.choose_spec (hrho b)
  calc
    (∑ x : {x : A // rho x = b}, g x.1) =
        ∑ x : {x : A // rho x = b}, g x₀ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hg x.1 x₀ (x.2.trans hx₀.symm)
    _ = Fintype.card {x : A // rho x = b} • g x₀ := by simp

lemma poissonAux_euler_residue_zero_valuation_bound (D : FieldData F)
    (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : S.R) (hx : residue v (x : F) = 0) :
    HeightOneSpectrum.valuation F v (x : F) ≤ WithZero.exp (-1 : ℤ) := by
  let SB := a2_bridge_SYMBOL D S
  have hxval : HeightOneSpectrum.valuation F v (x : F) ≤ 1 := x.property v hv
  by_cases hx0 : (x : F) = 0
  · simp [hx0]
  · have hxneVal : HeightOneSpectrum.valuation F v (x : F) ≠ 0 :=
      (v.valuation F).ne_zero_iff.mpr hx0
    have hxneOne : HeightOneSpectrum.valuation F v (x : F) ≠ 1 := by
      intro hxone
      have hresne := (SB.residue_ne_zero v (x : F) hxval).mpr hxone
      rw [hx] at hresne
      exact hresne rfl
    have hloglt : WithZero.log (HeightOneSpectrum.valuation F v (x : F)) < 0 := by
      have h := (WithZero.log_lt_log hxneVal (by simp : (1 : WithZero (Multiplicative ℤ)) ≠ 0)).2
        (lt_of_le_of_ne hxval hxneOne)
      simpa using h
    have hlogle : WithZero.log (HeightOneSpectrum.valuation F v (x : F)) ≤ -1 := by omega
    exact (WithZero.log_le_iff_le_exp hxneVal).mp hlogle

lemma poissonAux_euler_chiPow_residue_congr (D : FieldData F)
    (S : SData F CE condη) (v : FinPlace F)
    (x y : F) (e : ℤ) (hres : residue v x = residue v y) :
    chiPow D v x e = chiPow D v y e := by
  by_cases hx : residue v x = 0
  · have hy : residue v y = 0 := by rw [← hres, hx]
    simp [chiPow, hx, hy]
  · have hy : residue v y ≠ 0 := by rw [← hres]; exact hx
    rw [chiPow, if_neg hx, chiPow, if_neg hy]
    rw [(a2_bridge_SYMBOL D S).chi_congr v x y hres]

lemma poissonAux_euler_addchar_congr_integral (A : AddCharData F) (v : FinPlace F) (x y : F)
    (hxy : HeightOneSpectrum.valuation F v (x - y) ≤ 1) :
    A.ψ v (algebraMap F (v.adicCompletion F) x) =
      A.ψ v (algebraMap F (v.adicCompletion F) y) := by
  have hInt : algebraMap F (v.adicCompletion F) (x - y) ∈ v.adicCompletionIntegers F := by
    change ((x - y : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hxy
  have hψdiff := A.integral v (algebraMap F (v.adicCompletion F) (x - y)) hInt
  have hψy : A.ψ v (algebraMap F (v.adicCompletion F) y) ≠ 0 :=
    (AddChar.val_isUnit (A.ψ v) (algebraMap F (v.adicCompletion F) y)).ne_zero
  have harg : algebraMap F (v.adicCompletion F) (x - y) =
      algebraMap F (v.adicCompletion F) x - algebraMap F (v.adicCompletion F) y := by simp
  have hdiv := (A.ψ v).map_sub_eq_div
    (algebraMap F (v.adicCompletion F) x) (algebraMap F (v.adicCompletion F) y)
  calc
    A.ψ v (algebraMap F (v.adicCompletion F) x) =
        (A.ψ v (algebraMap F (v.adicCompletion F) x) /
          A.ψ v (algebraMap F (v.adicCompletion F) y)) *
            A.ψ v (algebraMap F (v.adicCompletion F) y) :=
      (div_mul_cancel₀ _ hψy).symm
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (x - y)) *
          A.ψ v (algebraMap F (v.adicCompletion F) y) := by
      rw [← hdiv, ← harg]
    _ = A.ψ v (algebraMap F (v.adicCompletion F) y) := by rw [hψdiff, one_mul]

lemma poissonAux_euler_addchar_div_residue_congr (D : FieldData F) (A : AddCharData F)
    (v : FinPlace F) (hv : v ∉ S.Sf) (p : Fˣ)
    (hpVal : HeightOneSpectrum.valuation F v (p : F) = WithZero.exp (-1 : ℤ))
    (x y : S.R) (hres : residue v (x : F) = residue v (y : F)) :
    A.ψ v (algebraMap F (v.adicCompletion F) ((x : F) / (p : F))) =
      A.ψ v (algebraMap F (v.adicCompletion F) ((y : F) / (p : F))) := by
  have hresDiff : residue v ((x : F) - (y : F)) = 0 := by
    have hadd := poissonAux_euler_residue_add_integral v
      ((x : F) - (y : F)) (y : F)
      ((x - y).property v hv) (y.property v hv)
    have hident : ((x : F) - (y : F)) + (y : F) = (x : F) := by ring
    rw [hident] at hadd
    have hcancel : residue v ((x : F) - (y : F)) + residue v (y : F) =
        0 + residue v (y : F) := by
      calc
        _ = residue v (x : F) := hadd.symm
        _ = residue v (y : F) := hres
        _ = 0 + residue v (y : F) := by simp
    exact add_right_cancel hcancel
  have hvalDiff := poissonAux_euler_residue_zero_valuation_bound D v hv (x - y) hresDiff
  have hpPos : 0 < HeightOneSpectrum.valuation F v (p : F) := by
    rw [hpVal]
    exact lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero)
  have harg : (x : F) / (p : F) - (y : F) / (p : F) =
      ((x : F) - (y : F)) / (p : F) := by field_simp [Units.ne_zero p]
  have hval : HeightOneSpectrum.valuation F v
      ((x : F) / (p : F) - (y : F) / (p : F)) ≤ 1 := by
    rw [harg, map_div₀]
    exact (div_le_one₀ hpPos).2 (by rw [hpVal]; exact hvalDiff)
  exact poissonAux_euler_addchar_congr_integral A v ((x : F) / (p : F))
    ((y : F) / (p : F)) hval

lemma poissonAux_euler_localT_norm_le (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (y : S.R) : ‖localT R v e (y : F)‖ ≤ qI v.asIdeal := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let p : Fˣ := primeGen R v
  have hp : S.IsGen (p : F) v.asIdeal := by
    have h := (bc.gen_spec (R.exterior.prime v hv)).1
    simpa [p, primeGen, hv, R.exterior.prime_val] using h
  obtain ⟨_, _, hpsi⟩ := a2_bridge_FINITE_CHAR D S A v hv p hp
  obtain ⟨ψ, hψprim, hψeval⟩ := hpsi
  let SB := a2_bridge_SYMBOL D S
  let liftResidue : (𝓞 F ⧸ v.asIdeal) → S.R := fun a =>
    ⟨algebraMap (𝓞 F) F a.out, fun w hw => w.valuation_le_one a.out⟩
  have hresLift (a : 𝓞 F ⧸ v.asIdeal) :
      residue v ((liftResidue a : S.R) : F) = a := by
    change residue v (algebraMap (𝓞 F) F a.out) = a
    calc
      _ = Ideal.Quotient.mk v.asIdeal a.out := SB.residue_algebraMap v a.out
      _ = a := Ideal.Quotient.mk_out a
  have hψnorm (a : 𝓞 F ⧸ v.asIdeal) : ‖ψ a‖ = 1 := by
    have hzero : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
    have hpow : ψ a ^ addOrderOf a = 1 := by
      rw [← ψ.map_nsmul_eq_pow]
      rw [hzero, ψ.map_zero_eq_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpow (addOrderOf_pos a).ne'
  let a : 𝓞 F ⧸ v.asIdeal := residue v (y : F)
  have hphase (x : 𝓞 F ⧸ v.asIdeal) :
      A.ψ v (algebraMap F (v.adicCompletion F)
        (-((y : F) * algebraMap (𝓞 F) F x.out / (p : F)))) =
      ψ (a * -x) := by
    let targetR : S.R := -(y * liftResidue x)
    let finiteR : S.R := liftResidue (-x) * liftResidue a
    have hresMul : residue v ((y * liftResidue x : S.R) : F) = a * x := by
      change residue v ((y : F) * (liftResidue x : F)) = a * x
      rw [SB.residue_mul v (y : F) (liftResidue x : F)
        (y.property v hv) ((liftResidue x).property v hv), hresLift]
    have hresZero : residue v (0 : F) = 0 := by
      simpa using SB.residue_algebraMap v (0 : 𝓞 F)
    have hresTarget : residue v (targetR : F) = -(a * x) := by
      have hadd := poissonAux_euler_residue_add_integral v
        (targetR : F) ((y * liftResidue x : S.R) : F)
        (targetR.property v hv) ((y * liftResidue x).property v hv)
      have hident : (targetR : F) + (y * liftResidue x : S.R) = 0 := by
        dsimp [targetR]
        ring
      rw [hident, hresZero, hresMul] at hadd
      exact eq_neg_iff_add_eq_zero.mpr hadd.symm
    have hresFinite : residue v (finiteR : F) = -(a * x) := by
      change residue v ((liftResidue (-x) : S.R) * (liftResidue a : S.R) : F) = _
      rw [SB.residue_mul v (liftResidue (-x) : F) (liftResidue a : F)
        ((liftResidue (-x)).property v hv) ((liftResidue a).property v hv),
        hresLift, hresLift]
      dsimp [a]
      ring
    have hresCompare : residue v (targetR : F) = residue v (finiteR : F) := by
      calc
        _ = -(a * x) := hresTarget
        _ = residue v (finiteR : F) := hresFinite.symm
    have hcompare := poissonAux_euler_addchar_div_residue_congr D A v hv p
      (poissonAux_euler_primeGen_valuation R v hv) targetR finiteR hresCompare
    have heval := hψeval a (-x)
    have htarget : (targetR : F) =
        -((y : F) * algebraMap (𝓞 F) F x.out) := by
      simp [targetR, liftResidue]
    have hfinite : (finiteR : F) =
        algebraMap (𝓞 F) F (-x).out * algebraMap (𝓞 F) F a.out := by
      simp [finiteR, liftResidue]
    calc
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((targetR : F) / (p : F))) := by
        congr 1
        rw [htarget]
        ring
      _ = A.ψ v (algebraMap F (v.adicCompletion F)
            ((finiteR : F) / (p : F))) := hcompare
      _ = ψ (a * -x) := by simpa [p, hfinite] using heval.symm
  have hfinite : localT R v e (y : F) =
      ∑ x : 𝓞 F ⧸ v.asIdeal,
        chiPow D v (algebraMap (𝓞 F) F x.out) e * ψ (a * -x) := by
    unfold localT
    rw [a2_bridge_FINITE_CHAR_finsum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hphase]
  have hterm (x : 𝓞 F ⧸ v.asIdeal) :
      ‖chiPow D v (algebraMap (𝓞 F) F x.out) e * ψ (a * -x)‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (SB.chiPow_norm_le v _ e)
        (hψnorm _).le (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  calc
    ‖localT R v e (y : F)‖ =
        ‖∑ x : 𝓞 F ⧸ v.asIdeal,
          chiPow D v (algebraMap (𝓞 F) F x.out) e * ψ (a * -x)‖ :=
      congrArg norm hfinite
    _ ≤ ∑ x : 𝓞 F ⧸ v.asIdeal,
          ‖chiPow D v (algebraMap (𝓞 F) F x.out) e * ψ (a * -x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : 𝓞 F ⧸ v.asIdeal, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hterm x
    _ = Ideal.absNorm v.asIdeal := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [hcard]
    _ = qI v.asIdeal := by simp [qI]


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
