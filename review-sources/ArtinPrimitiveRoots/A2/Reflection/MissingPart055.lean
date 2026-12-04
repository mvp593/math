import ArtinPrimitiveRoots.A2.Reflection.MissingPart052
import ArtinPrimitiveRoots.A2.Reflection.MissingPart054

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
variable {R}
variable (R)
def reflectionAux_rf_pairing_active_coefficient
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (f : S.ExtIdeal) (ν : Fˣ) : ℂ :=
  inactiveScalar R r.h f *
    (∏ v ∈ R.exterior.support r.d,
      localR R v 1 0 (toLoc v ν * toLoc v (primeGen R v) ^ 2)) *
    (∏ v ∈ R.exterior.support f,
      localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
        (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)))) *
    ∏ᶠ v : FinPlace F,
      if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f then
        R.T.Wv v (R.C.a v (toLoc v ν)) else 1

theorem reflectionAux_rf_pairing_digit_active_partition
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) (y : S.FSˣ) :
    (∑ᶠ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)) =
      sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
        rotated R (rowClass R r) (S.diagU ν / y) *
        ∑ᶠ f : {f : S.ExtIdeal // activeFactor R r.h f},
          reflectionAux_rf_pairing_active_coefficient R r f.1 ν := by
  classical
  let AF := {f : S.ExtIdeal // activeFactor R r.h f}
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  let rowLocal (v : FinPlace F) : ℂ :=
    ∑ᶠ x : 𝓞 F ⧸ v.asIdeal,
      maskAlpha D A v (primeGen R v) (digitExponent r v) x *
        R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
          R.C.n v (Multiplicative.ofAdd (algebraMap F _
            (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))
  let hLocal (v : FinPlace F) : ℂ :=
    localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
      (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν))) +
    (if digitExponent r v = 0 then (1 - (qI v.asIdeal : ℂ)⁻¹) *
      R.T.Wv v (R.C.a v (toLoc v ν)) else 0)
  let dProd : ℂ := ∏ v ∈ R.exterior.support r.d,
    localR R v 1 0 (toLoc v ν * toLoc v (primeGen R v) ^ 2)
  let tail : ℂ := ∏ᶠ v : FinPlace F,
    if v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal then
      R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  let sPart : ℂ := sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
    rotated R (rowClass R r) (S.diagU ν / y)
  let activeTerm (f : AF) : ℂ :=
    inactiveScalar R r.h f.1 *
      (∏ v ∈ R.exterior.support f.1,
        localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
          (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)))) *
      ∏ᶠ v : FinPlace F,
        if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f.1 then
          R.T.Wv v (R.C.a v (toLoc v ν)) else 1
  obtain ⟨hrow, hdis, hdigit, _⟩ := reflectionAux_rf_pairing_row_support R r
  have hD (v : FinPlace F) (hv : v ∈ R.exterior.support r.d) :
      rowLocal v = localR R v 1 0 (toLoc v ν * toLoc v (primeGen R v) ^ 2) := by
    have h := reflectionAux_rf_pairing_local_mask_split R v
      (R.exterior.support_exterior r.d v hv) (digitExponent r v) ν 0
    simpa [rowLocal, hdigit v hv] using h
  have hH (v : FinPlace F) (hv : v ∈ R.exterior.support r.h) :
      rowLocal v = hLocal v := by
    have h := reflectionAux_rf_pairing_local_mask_split R v
      (R.exterior.support_exterior r.h v hv) (digitExponent r v) ν
      (ordv v (toLoc v ν) + 2)
    have he : 2 - (ordv v (toLoc v ν) + 2) = -ordv v (toLoc v ν) := by ring
    simpa only [rowLocal, hLocal, he] using h
  have hProd : (∏ v ∈ R.exterior.support r.ideal, rowLocal v) =
      dProd * ∏ v ∈ R.exterior.support r.h, hLocal v := by
    rw [hrow, Finset.prod_union hdis]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      exact hD
    · apply Finset.prod_congr rfl
      exact hH
  have hmasked := reflectionAux_rf_pairing_masked_factorization R r ν y
  simp_rw [finprod_eq_if] at hmasked
  change (∑ᶠ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d)) =
      sPart * (∏ v ∈ R.exterior.support r.ideal, rowLocal v) * tail at hmasked
  have hpartition := reflectionAux_rf_pairing_active_product_partition R r ν
  change (∏ v ∈ R.exterior.support r.h, hLocal v) * tail =
    ∑ᶠ f : AF, activeTerm f at hpartition
  have hsum : dProd * (∑ᶠ f : AF, activeTerm f) =
      ∑ᶠ f : AF, reflectionAux_rf_pairing_active_coefficient R r f.1 ν := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    dsimp only [activeTerm, dProd, reflectionAux_rf_pairing_active_coefficient]
    ring
  change _ = sPart * ∑ᶠ f : AF, reflectionAux_rf_pairing_active_coefficient R r f.1 ν
  rw [hmasked, hProd]
  calc
    sPart * (dProd * ∏ v ∈ R.exterior.support r.h, hLocal v) * tail =
        sPart * (dProd * ((∏ v ∈ R.exterior.support r.h, hLocal v) * tail)) := by ring
    _ = _ := by rw [hpartition, hsum]

theorem reflectionAux_rf_pairing_active_coefficient_gamma
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (f : S.ExtIdeal) (γ : Gamma S) (ν : Fˣ) :
    reflectionAux_rf_pairing_active_coefficient R r f ((γ.1 : Fˣ) * ν) =
      reflectionAux_rf_pairing_active_coefficient R r f ν := by
  classical
  have localVal (v : FinPlace F) (hv : v ∉ S.Sf) :
      Valued.v (toLoc v (γ.1 : Fˣ) : v.adicCompletion F) = 1 := by
    have hglobal : HeightOneSpectrum.valuation F v ((γ.1 : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) γ.1 hv
    change Valued.v (algebraMap F (v.adicCompletion F) ((γ.1 : Fˣ) : F)) = 1
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hglobal
  have localOrd (v : FinPlace F) (hv : v ∉ S.Sf) :
      ordv v (toLoc v (γ.1 : Fˣ)) = 0 := by
    rw [reflectionAux_rf_ordv_local_log, localVal v hv]
    simp
  have ordMul (v : FinPlace F) (hv : v ∉ S.Sf) (ξ : Fˣ) :
      ordv v (toLoc v ((γ.1 : Fˣ) * ξ)) = ordv v (toLoc v ξ) := by
    rw [map_mul, reflectionAux_rf_ordv_mul, localOrd v hv, zero_add]
  have hlocal (v : FinPlace F) (hv : v ∉ S.Sf) :
      R.T.Wv v (R.C.a v (toLoc v ((γ.1 : Fˣ) * ν))) =
        R.T.Wv v (R.C.a v (toLoc v ν)) ∧
      ∀ (j : Fin 6) (e : ℤ),
        localR R v j e
          (toLoc v ((γ.1 : Fˣ) * ν) * toLoc v (primeGen R v) ^ (2 - e)) =
        localR R v j e (toLoc v ν * toLoc v (primeGen R v) ^ (2 - e)) := by
    let g : (v.adicCompletion F)ˣ := toLoc v (γ.1 : Fˣ)
    have hgval : Valued.v (g : v.adicCompletion F) = 1 := localVal v hv
    have hgord : ordv v g = 0 := localOrd v hv
    have hgchi : localChi D v g = 1 := by
      have hglobal : HeightOneSpectrum.valuation F v ((γ.1 : Fˣ) : F) = 1 :=
        Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) γ.1 hv
      rw [show g = toLoc v (γ.1 : Fˣ) by rfl,
        reflectionAux_rf_localChi_toLoc v hv (γ.1 : Fˣ) hglobal, reflectionAux_rf_gamma_chi_one D γ v hv]
    have isUnitLoc (x : (v.adicCompletion F)ˣ)
        (hx : Valued.v (x : v.adicCompletion F) = 1) :
        ArtinPrimitiveRoots.A1.Theta.IsLocUnit v x := by
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hx]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        simp only [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one, le_refl]
    have hgunit := isUnitLoc g hgval
    have hunitPart : unitPart v g = g := by simp [unitPart, hgord]
    have hcright (x : (v.adicCompletion F)ˣ) : extCocycle D v x g = 1 := by
      simp [extCocycle, hunitPart, hgchi, hgord]
    have har (x : (v.adicCompletion F)ˣ) :
        R.C.a v x * R.C.a v g = R.C.a v (x * g) := by
      obtain ⟨ζ, hζval, hmul⟩ := R.C.a_mul v hv x g
      have hζ : ζ = 1 := by
        apply Subtype.ext
        apply Units.ext
        exact hζval.trans (hcright x)
      simpa [hζ] using hmul
    constructor
    · have hK : R.C.a v g ∈ R.C.Kext :=
        R.C.a_Kext v hv g hgunit.1 hgunit.2
      calc
        R.T.Wv v (R.C.a v (toLoc v ((γ.1 : Fˣ) * ν))) =
            R.T.Wv v (R.C.a v (toLoc v ν) * R.C.a v g) := by
              rw [map_mul, mul_comm g (toLoc v ν)]
              exact congrArg (R.T.Wv v) (har (toLoc v ν)).symm
        _ = R.T.Wv v (R.C.a v (toLoc v ν)) :=
          R.T.Wv_right v hv (R.C.a v (toLoc v ν)) (R.C.a v g) hK (R.C.a_mem v g)
    · intro j e
      have hnormal (ξ : Fˣ) (k : ℤ) :
          localR R v j k (toLoc v ξ * toLoc v (primeGen R v) ^ (2 - k)) =
            localR R v j (ordv v (toLoc v ξ) + 2)
              (toLoc v ξ * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ξ))) := by
        have ha := reflectionAux_rf_pairing_local_mask_split R v hv j ξ k
        have hb := reflectionAux_rf_pairing_local_mask_split R v hv j ξ (ordv v (toLoc v ξ) + 2)
        have he : 2 - (ordv v (toLoc v ξ) + 2) = -ordv v (toLoc v ξ) := by ring
        rw [he] at hb
        exact add_right_cancel (ha.symm.trans hb)
      have hpgen : S.IsGen (primeGen R v : F) (R.exterior.prime v hv).1 := by
        simpa [primeGen, hv] using (bc.gen_spec (R.exterior.prime v hv)).1
      have hpsq : Squarefree (R.exterior.prime v hv).1 := by
        rw [R.exterior.prime_val]
        exact v.prime.squarefree
      have hpmem : v ∈ R.exterior.support (R.exterior.prime v hv) := by
        apply (R.exterior.mem_support (R.exterior.prime v hv) v).mpr
        simpa only [R.exterior.prime_val] using (dvd_refl v.asIdeal)
      have hpord : ordv v (toLoc v (primeGen R v)) = 1 :=
        (reflectionAux_rf_ordv_toLoc_ofGen v hv (R.exterior.prime v hv) (primeGen R v) hpgen).trans
          (congrArg (fun n : ℕ => (n : ℤ))
            (reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v (R.exterior.prime v hv) hpsq hpmem))
      let x : (v.adicCompletion F)ˣ :=
        toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν))
      have hxord : ordv v x = 0 := by
        dsimp only [x]
        rw [reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_zpow, hpord]
        ring
      have hxval := reflectionAux_rf_localVal_one_of_ordv_zero v x hxord
      have hgxval : Valued.v ((g * x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
        simp only [Units.val_mul, map_mul, hgval, hxval, one_mul]
      have hxunit := isUnitLoc x hxval
      have hgxunit := isUnitLoc (g * x) hgxval
      have hv6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (S.over6 v h)
      have hχgx : localChi D v (g * x) = localChi D v x := by
        rw [(ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) hv6).2.2.1
          g x hgunit hxunit, hgchi, one_mul]
      have harg : toLoc v ((γ.1 : Fˣ) * ν) *
          toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)) = g * x := by
        simp only [map_mul, g, x, mul_assoc]
      rw [hnormal ((γ.1 : Fˣ) * ν) e, hnormal ν e, ordMul v hv ν, harg]
      change localR R v j (ordv v (toLoc v ν) + 2) (g * x) =
        localR R v j (ordv v (toLoc v ν) + 2) x
      obtain ⟨hnegx, _, _, _, _, _, _, hscalex, _, _⟩ :=
        lem_reflection_local_Weyl R v hv j (ordv v (toLoc v ν) + 2) x hxunit.1 hxunit.2
      obtain ⟨hneggx, _, _, _, _, _, _, hscalegx, _, _⟩ :=
        lem_reflection_local_Weyl R v hv j (ordv v (toLoc v ν) + 2) (g * x)
          hgxunit.1 hgxunit.2
      by_cases hn : ordv v (toLoc v ν) + 2 < 0
      · rw [hnegx hn, hneggx hn]
      · have he : 0 ≤ ordv v (toLoc v ν) + 2 := by omega
        rw [hscalex he, hscalegx he, hχgx]
  have hD : (∏ v ∈ R.exterior.support r.d,
      localR R v 1 0 (toLoc v ((γ.1 : Fˣ) * ν) * toLoc v (primeGen R v) ^ 2)) =
      ∏ v ∈ R.exterior.support r.d,
        localR R v 1 0 (toLoc v ν * toLoc v (primeGen R v) ^ 2) := by
    apply Finset.prod_congr rfl
    intro v hv
    simpa using (hlocal v (R.exterior.support_exterior r.d v hv)).2 1 0
  have hF : (∏ v ∈ R.exterior.support f,
      localR R v (digitExponent r v) (ordv v (toLoc v ((γ.1 : Fˣ) * ν)) + 2)
        (toLoc v ((γ.1 : Fˣ) * ν) *
          toLoc v (primeGen R v) ^ (-ordv v (toLoc v ((γ.1 : Fˣ) * ν))))) =
      ∏ v ∈ R.exterior.support f,
        localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
          (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν))) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hvS := R.exterior.support_exterior f v hv
    rw [ordMul v hvS ν]
    have he : 2 - (ordv v (toLoc v ν) + 2) = -ordv v (toLoc v ν) := by ring
    simpa only [he] using (hlocal v hvS).2 (digitExponent r v) (ordv v (toLoc v ν) + 2)
  have hTail : (∏ᶠ v : FinPlace F,
      if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f then
        R.T.Wv v (R.C.a v (toLoc v ((γ.1 : Fˣ) * ν))) else 1) =
      ∏ᶠ v : FinPlace F,
        if v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f then
          R.T.Wv v (R.C.a v (toLoc v ν)) else 1 := by
    apply finprod_congr
    intro v
    by_cases hv : v ∉ S.Sf ∧ v ∉ R.exterior.support r.d ∧ v ∉ R.exterior.support f
    · simp only [if_pos hv, (hlocal v hv.1).1]
    · simp only [if_neg hv]
  unfold reflectionAux_rf_pairing_active_coefficient
  rw [hD, hF, hTail]


end Reflection

end ArtinPrimitiveRoots.A2
