import ArtinPrimitiveRoots.Theta.LocalIntFin04

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **def:jacquet**: truncated vector Jacquet integral `∫_{𝔭^{-N}} ψ(-x) f(w n(x)) dx`. -/
def jacquetTrunc (L : FinLocalCover D H v) (A : AddCharData F) (μ : LocHaar v) (N : ℕ)
    (f : L.L → V) : V :=
  ∫ x in ball v (-(N : ℤ)), A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ

/-- **def:jacquet**: the stabilized vector Jacquet functional `𝒥 f = lim_N 𝒥_N f` (10:297–329). -/
def jacquet (L : FinLocalCover D H v) (A : AddCharData F) (μ : LocHaar v) (f : L.L → V) : V :=
  limUnder atTop fun N : ℕ => jacquetTrunc L A μ N f

theorem localIntAux_jacquetKernel_integrableOn (L : FinLocalCover D H v) (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v) (s : ℂ) (f : L.L → T.V)
    (hf : IsSection L T s f) (N : ℕ) :
    IntegrableOn (fun x => A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x)))
      (ball v (-(N : ℤ))) μ.μ := by
  let K := v.adicCompletion F
  obtain ⟨d, hψ, -⟩ := psi_conductor A v
  obtain ⟨m, hm, hK⟩ := hf.2.2
  have hψball : ∀ z ∈ ball v m, A.ψ v z = 1 := by
    intro z hz
    apply hψ z
    change Valued.v z ≤ WithZero.exp (-(m : ℤ)) at hz
    change Valued.v z ≤ WithZero.exp (-(-(d : ℤ)))
    rw [Int.neg_neg]
    change Valued.v z ≤ WithZero.exp (d : ℤ)
    exact hz.trans (WithZero.exp_le_exp.mpr (by omega))
  have hψball_neg : ∀ z ∈ ball v m, A.ψ v (-z) = 1 := by
    intro z hz
    rw [AddChar.map_neg_eq_inv (A.ψ v) z]
    simp [hψball z hz]
  let kfun : K → T.V := fun x => A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))
  have hballOpen : IsOpen (ball v m) :=
    v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hkfun : IsLocallyConstant kfun := by
    apply (IsLocallyConstant.iff_exists_open kfun).mpr
    intro x
    let U := (fun x' : K => x' - x) ⁻¹' ball v m
    have hU : IsOpen U := by
      dsimp [U]
      exact hballOpen.preimage (continuous_id.sub continuous_const)
    have hxU : x ∈ U := by
      dsimp [U]
      change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
      simp
    refine ⟨U, hU, hxU, ?_⟩
    intro x' hx'
    have hdiff : x' - x ∈ ball v m := by simpa [U] using hx'
    let z := x' - x
    have hz : z ∈ ball v m := by simpa [z] using hdiff
    have hxEq : x' = x + z := by dsimp [z]; abel
    have hphase : A.ψ v (-x') = A.ψ v (-x) := by
      calc
        A.ψ v (-x') = A.ψ v (-x + -z) := by rw [hxEq, neg_add]
        _ = A.ψ v (-x) * A.ψ v (-z) := AddChar.map_add_eq_mul (A.ψ v) _ _
        _ = A.ψ v (-x) := by
          rw [AddChar.map_neg_eq_inv (A.ψ v) z, hψball z hz]
          simp
    have hgroup : L.w * L.n (Multiplicative.ofAdd x') =
        (L.w * L.n (Multiplicative.ofAdd x)) * L.n (Multiplicative.ofAdd z) := by
      rw [hxEq]
      simp [ofAdd_add, mul_assoc]
    have hsmall : L.n (Multiplicative.ofAdd z) ∈ L.Kc m := L.n_Kc m hm z hz
    have hsection : f (L.w * L.n (Multiplicative.ofAdd x')) =
        f (L.w * L.n (Multiplicative.ofAdd x)) := by
      rw [hgroup]
      exact hK (L.w * L.n (Multiplicative.ofAdd x))
        (L.n (Multiplicative.ofAdd z)) hsmall
    change A.ψ v (-x') • f (L.w * L.n (Multiplicative.ofAdd x')) =
      A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))
    rw [hphase, hsection]
  have hkcont : Continuous kfun := hkfun.continuous
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  let _ : NormedField K := inferInstance
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  letI : ProperSpace K := hproper
  let π : Kˣ := unifLoc v
  have hπval : Valued.v (π : K) = WithZero.exp (-1 : ℤ) := by
    have hπ : v.valuation F (unif (F := F) v) = WithZero.exp (-1 : ℤ) := by
      dsimp [unif]
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    have hπcoerce : (π : K) = algebraMap F K (unif (F := F) v) := by
      simpa [π, unifLoc, toLoc, K]
    rw [hπcoerce]
    change Valued.v (algebraMap F (v.adicCompletion F) (unif (F := F) v)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hπ
  let r : K := ((π⁻¹ ^ (N : ℤ) : Kˣ) : K)
  have hrval : Valued.v r = WithZero.exp (N : ℤ) := by
    simp [r, hπval]
  have hball : ball v (-(N : ℤ)) = Metric.closedBall 0 ‖r‖ := by
    ext x
    simp only [ball, Metric.mem_closedBall, dist_zero_right, Int.neg_neg]
    rw [← hrval]
    change Valued.v x ≤ Valued.v r ↔ ‖x‖ ≤ ‖r‖
    exact Valued.toNormedField.norm_le_iff.symm
  rw [hball]
  exact hkcont.continuousOn.integrableOn_compact (hproper.isCompact_closedBall 0 ‖r‖)

theorem localIntAux_jacquetTrunc_add_smul (L : FinLocalCover D H v) (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v) (s : ℂ) (f g : L.L → T.V)
    (hf : IsSection L T s f) (hg : IsSection L T s g) (c : ℂ) (N : ℕ) :
    jacquetTrunc L A μ N (f + c • g) =
      jacquetTrunc L A μ N f + c • jacquetTrunc L A μ N g := by
  let B := ball v (-(N : ℤ))
  let kf := fun x => A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))
  let kg := fun x => A.ψ v (-x) • g (L.w * L.n (Multiplicative.ofAdd x))
  have hIf : Integrable kf (μ.μ.restrict B) := localIntAux_jacquetKernel_integrableOn L T A μ s f hf N
  have hIg : Integrable kg (μ.μ.restrict B) := localIntAux_jacquetKernel_integrableOn L T A μ s g hg N
  have hpoint :
      (fun x => A.ψ v (-x) • (f + c • g) (L.w * L.n (Multiplicative.ofAdd x))) =
      fun x => kf x + c • kg x := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  unfold jacquetTrunc
  change ∫ x in B, A.ψ v (-x) • (f + c • g) (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ = _
  rw [hpoint]
  change ∫ x, kf x + c • kg x ∂(μ.μ.restrict B) =
    (∫ x, kf x ∂(μ.μ.restrict B)) + c • ∫ x, kg x ∂(μ.μ.restrict B)
  calc
    ∫ x, kf x + c • kg x ∂(μ.μ.restrict B) =
        (∫ x, kf x ∂(μ.μ.restrict B)) + ∫ x, c • kg x ∂(μ.μ.restrict B) :=
      integral_add hIf (hIg.smul c)
    _ = (∫ x, kf x ∂(μ.μ.restrict B)) + c • ∫ x, kg x ∂(μ.μ.restrict B) := by
      rw [integral_smul]

theorem localIntAux_integral_comp_addLeft_ball (μ : LocHaar v) (N : ℕ) (t : v.adicCompletion F)
    (ht : t ∈ ball v (-(N : ℤ))) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : v.adicCompletion F → E) :
    ∫ x in ball v (-(N : ℤ)), f (t + x) ∂μ.μ =
      ∫ x in ball v (-(N : ℤ)), f x ∂μ.μ := by
  let K := v.adicCompletion F
  let B := ball v (-(N : ℤ))
  let e : K ≃ᵐ K := MeasurableEquiv.addLeft t
  have hadd {x y : K} (hx : x ∈ B) (hy : y ∈ B) : x + y ∈ B := by
    change x ∈ ball v (-(N : ℤ)) at hx
    change y ∈ ball v (-(N : ℤ)) at hy
    simp only [ball] at hx hy ⊢
    exact (Valued.v.map_add_le_max' x y).trans (max_le hx hy)
  have hneg {x : K} (hx : x ∈ B) : -x ∈ B := by
    change x ∈ ball v (-(N : ℤ)) at hx
    change -x ∈ ball v (-(N : ℤ))
    simp only [ball] at hx ⊢
    change Valued.v (-x) ≤ WithZero.exp (-(-(N : ℤ)))
    rw [Valuation.map_neg]
    exact hx
  have hpre : e ⁻¹' B = B := by
    ext x
    change t + x ∈ B ↔ x ∈ B
    constructor
    · intro hx
      have hsum := hadd (hneg ht) hx
      simpa using hsum
    · intro hx
      exact hadd ht hx
  have hmap := e.restrict_map μ.μ B
  have htrans : Measure.map e μ.μ = μ.μ := by
    simpa [e] using Measure.IsAddLeftInvariant.map_add_left_eq_self t
  rw [htrans, hpre] at hmap
  have hpres : MeasurePreserving e (μ.μ.restrict B) (μ.μ.restrict B) :=
    ⟨e.measurable, hmap.symm⟩
  change ∫ x, f (e x) ∂(μ.μ.restrict B) = ∫ x, f x ∂(μ.μ.restrict B)
  exact MeasurePreserving.integral_comp' hpres f


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
