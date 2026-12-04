import ArtinPrimitiveRoots.Theta.LocalIntFin28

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

set_option maxHeartbeats 5000000

attribute [local instance] localResidueMaximal localResidueField

theorem localIntAux_completionResidueFiber_eq_translate (r : 𝓞 F ⧸ v.asIdeal) :
    localIntAux_completionResidueFiber (v := v) r =
      (fun x : v.adicCompletion F => x + (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F)) ''
        ball v 1 := by
  rw [localIntAux_completionResidueFiber_eq]
  ext x
  constructor
  · rintro ⟨hx, hball⟩
    refine ⟨x - (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F), hball, ?_⟩
    simp
  · rintro ⟨d, hd, rfl⟩
    constructor
    · have hdO := localIntAux_localPrimeBall_subset_integer (v := v) hd
      have hsum := (v.adicCompletionIntegers F).add_mem d
        (localIntAux_completionResidueCenter (v := v) r) hdO
        (localIntAux_completionResidueCenter (v := v) r).property
      change d + (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ∈
        (v.adicCompletionIntegers F : Set (v.adicCompletion F))
      exact hsum
    · simpa using hd

theorem localIntAux_completionResidueFiber_realMeasure (μ : LocHaar v)
    (r : 𝓞 F ⧸ v.asIdeal) :
    μ.μ.real (localIntAux_completionResidueFiber (v := v) r) = (qv v)⁻¹ := by
  rw [localIntAux_completionResidueFiber_eq_translate]
  let c : v.adicCompletion F := localIntAux_completionResidueCenter (v := v) r
  have himage : (fun x : v.adicCompletion F => x + c) '' ball v 1 =
      (fun x : v.adicCompletion F => x - c) ⁻¹' ball v 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      refine ⟨x - c, hx, ?_⟩
      simp
  have hmeasure : μ.μ ((fun x : v.adicCompletion F => x + c) '' ball v 1) =
      μ.μ (ball v 1) := by
    rw [himage]
    simpa only [sub_eq_add_neg] using
      MeasureTheory.measure_preimage_add_right μ.μ (-c) (ball v 1)
  have hreal : ENNReal.toReal (μ.μ ((fun x : v.adicCompletion F => x + c) '' ball v 1)) =
      (qv v)⁻¹ := by
    have h := congrArg ENNReal.toReal hmeasure
    rw [localIntAux_locHaar_ball_one μ] at h
    simpa [qv] using h
  exact hreal

theorem localIntAux_completionResidueFiber_measurable (r : 𝓞 F ⧸ v.asIdeal) :
    MeasurableSet (localIntAux_completionResidueFiber (v := v) r) := by
  rw [localIntAux_completionResidueFiber_eq]
  have hO : MeasurableSet (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    (localIntAux_localInteger_compact v).measurableSet
  have hball : IsOpen {x : v.adicCompletion F |
      x - (localIntAux_completionResidueCenter (v := v) r : v.adicCompletion F) ∈ ball v 1} := by
    have ho : IsOpen (ball v 1) := v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
    exact ho.preimage (continuous_id.sub continuous_const)
  exact hO.inter hball.measurableSet

theorem localIntAux_completionResidueFiber_pairwise :
    Pairwise fun a b => Disjoint (localIntAux_completionResidueFiber (v := v) a)
      (localIntAux_completionResidueFiber (v := v) b) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  rcases hxa with ⟨hOa, ha⟩
  rcases hxb with ⟨hOb, hb⟩
  have hclassa : localIntAux_completionResidueClass (v := v) ⟨x, hOa⟩ = a := by
    simpa [localIntAux_completionResidueClassOf, hOa] using ha
  have hclassb : localIntAux_completionResidueClass (v := v) ⟨x, hOb⟩ = b := by
    simpa [localIntAux_completionResidueClassOf, hOb] using hb
  have hsub : (⟨x, hOa⟩ : v.adicCompletionIntegers F) = ⟨x, hOb⟩ := by
    apply Subtype.ext
    rfl
  have hclass := congrArg (localIntAux_completionResidueClass (v := v)) hsub
  exact hab (hclassa.symm.trans (hclass.trans hclassb))

theorem localIntAux_completionResidueFiber_iUnion :
    (⋃ r : 𝓞 F ⧸ v.asIdeal, localIntAux_completionResidueFiber (v := v) r) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨r, hr⟩
    exact hr.1
  · intro hx
    let xO : v.adicCompletionIntegers F := ⟨x, hx⟩
    refine Set.mem_iUnion.mpr ⟨localIntAux_completionResidueClass (v := v) xO, ?_⟩
    exact ⟨hx, (localIntAux_completionResidueClassOf_eq (v := v) x hx).trans (by rfl)⟩

theorem localIntAux_exists_localChi_primitive_unit (D : FieldData F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) :
    ∃ u : (v.adicCompletion F)ˣ, IsLocUnit v u ∧
      Valued.v (u : v.adicCompletion F) = 1 ∧ IsPrimitiveRoot (localChi D v u) 6 := by
  classical
  let R := 𝓞 F ⧸ v.asIdeal
  let N := Ideal.absNorm v.asIdeal
  letI : Field R := Ideal.Quotient.field v.asIdeal
  letI : Finite R := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype R := Fintype.ofFinite R
  have hcard : Fintype.card R = N := by
    dsimp [R, N]
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hNone : 1 < N := by
    dsimp [N]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hcop : N.Coprime 6 := by
    dsimp [N]
    exact (coprime_six_of_not_mem_six v hv).1
  have hNsub : 6 ∣ N - 1 := by
    dsimp [N]
    exact six_dvd_absNorm_sub_one D v hv
  let e : ℕ := (N - 1) / 6
  have hN : N - 1 = 6 * e := by
    dsimp [e]
    have h := Nat.mul_div_cancel' hNsub
    omega
  have hunitCard : Fintype.card Rˣ = N - 1 := by
    rw [Fintype.card_units, hcard]
  have hunitCard' : Nat.card Rˣ = N - 1 := by
    rw [Nat.card_eq_fintype_card, hunitCard]
  letI : NeZero 6 := ⟨by decide⟩
  let hζ6 := D.hζ12.pow_of_dvd (p := 2) (by decide) (by decide)
  let ζ6 : rootsOfUnity 6 (𝓞 F) := hζ6.toInteger_isPrimitiveRoot.toRootsOfUnity
  have hζ6Order : orderOf ζ6 = 6 := by
    refine Eq.trans ?_ hζ6.toInteger_isPrimitiveRoot.eq_orderOf.symm
    rw [← hζ6.toInteger_isPrimitiveRoot.val_toRootsOfUnity_coe,
      orderOf_units, Subgroup.orderOf_coe]
  have hrootsMapInj : Function.Injective (Ideal.rootsOfUnityMapQuot v.asIdeal 6) :=
    Ideal.rootsOfUnityMapQuot_injective 6 (ne_of_gt hNone) hcop
  have hrootsMapOrder : orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6) = 6 := by
    apply Nat.dvd_antisymm
    · calc
        orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6) ∣ orderOf ζ6 :=
          orderOf_map_dvd _ _
        _ = 6 := hζ6Order
    · have hpow := pow_orderOf_eq_one (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6)
      have hmap : Ideal.rootsOfUnityMapQuot v.asIdeal 6
          (ζ6 ^ orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6)) =
            Ideal.rootsOfUnityMapQuot v.asIdeal 6 1 := by
        rw [map_pow, hpow, map_one]
      have hpow' : ζ6 ^ orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6) = 1 :=
        hrootsMapInj hmap
      simpa [hζ6Order] using orderOf_dvd_of_pow_eq_one hpow'
  obtain ⟨g, hgOrder⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Rˣ)
  have hgOrder' : orderOf g = N - 1 := hgOrder.trans hunitCard'
  have hNpos : 0 < N - 1 := by omega
  have hepos : 0 < e := Nat.div_pos (Nat.le_of_dvd hNpos hNsub) (by decide)
  have he_dvd : e ∣ N - 1 := by
    refine ⟨6, ?_⟩
    rw [hN]
    ring
  have horderPow : orderOf (g ^ e) = 6 := by
    rw [orderOf_pow, hgOrder', Nat.gcd_eq_right he_dvd, hN]
    simpa [Nat.mul_comm] using Nat.mul_div_cancel_left 6 hepos
  have hrootsMapPrimUnits : IsPrimitiveRoot (Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6) 6 :=
    IsPrimitiveRoot.iff_orderOf.mpr hrootsMapOrder
  have hrootsMapPrim : IsPrimitiveRoot
      ((Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζ6 : Rˣ) : R) 6 :=
    IsPrimitiveRoot.coe_units_iff.mpr hrootsMapPrimUnits
  have hresAlg (a : 𝓞 F) :
      residue v (algebraMap (𝓞 F) F a) = Ideal.Quotient.mk v.asIdeal a :=
    localIntAux_localResidue_algebraMap (v := v) a
  have hchiAlgRed :
      Ideal.rootsOfUnityMapQuot v.asIdeal 6
        (chiAlg v (algebraMap (𝓞 F) F (g : R).out)) = g ^ e := by
    have hpowCard : g ^ (N - 1) = 1 := by
      calc
        g ^ (N - 1) = g ^ Nat.card Rˣ := by rw [hunitCard']
        _ = 1 := pow_card_eq_one'
    have hpowUnit : (g ^ e) ^ 6 = 1 := by
      calc
        (g ^ e) ^ 6 = g ^ (e * 6) := by rw [← pow_mul]
        _ = g ^ (N - 1) := by rw [Nat.mul_comm, hN]
        _ = 1 := hpowCard
    have hpowR : (((g ^ e : Rˣ) : R) ^ 6) = 1 := by
      simpa using congrArg (fun z : Rˣ => (z : R)) hpowUnit
    obtain ⟨i, hi, hrootpow⟩ := hrootsMapPrim.eq_pow_of_pow_eq_one hpowR
    let ζpre : rootsOfUnity 6 (𝓞 F) := ζ6 ^ i
    have hrootpreMap : Ideal.rootsOfUnityMapQuot v.asIdeal 6 ζpre = g ^ e := by
      apply Units.ext
      simpa [ζpre, map_pow, Units.val_pow_eq_pow_val] using hrootpow
    have hquotPre : Ideal.Quotient.mk v.asIdeal ((ζpre : (𝓞 F)ˣ) : 𝓞 F) =
        ((g ^ e : Rˣ) : R) := by
      have h := congrArg (fun u : Rˣ => (u : R)) hrootpreMap
      rw [Ideal.rootsOfUnityMapQuot_apply] at h
      simpa [ζpre, Units.val_pow_eq_pow_val] using h
    have hres : residue v (algebraMap (𝓞 F) F (g : R).out) = (g : R) := by
      simpa [R] using hresAlg (g : R).out
    have hchiAlgExists : ∃ ζ : rootsOfUnity 6 (𝓞 F),
        Ideal.Quotient.mk v.asIdeal ((ζ : (𝓞 F)ˣ) : 𝓞 F) =
          residue v (algebraMap (𝓞 F) F (g : R).out) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) := by
      refine ⟨ζpre, ?_⟩
      rw [hres]
      simpa [e, N] using hquotPre
    unfold chiAlg
    split
    · rename_i h
      apply Units.ext
      rw [Ideal.rootsOfUnityMapQuot_apply]
      have hs := h.choose_spec
      rw [hs, hres]
      simp [e, N]
    · rename_i h
      exact (h hchiAlgExists).elim
  let χroot : rootsOfUnity 6 (𝓞 F) := chiAlg v (algebraMap (𝓞 F) F (g : R).out)
  have hmapChiOrder : orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot) = 6 := by
    rw [show χroot = chiAlg v (algebraMap (𝓞 F) F (g : R).out) from rfl,
      hchiAlgRed]
    exact horderPow
  have hχrootOrder : orderOf χroot = 6 := by
    apply Nat.dvd_antisymm
    · have hpow := pow_orderOf_eq_one (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot)
      have hmap : Ideal.rootsOfUnityMapQuot v.asIdeal 6 (χroot ^
          orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot)) =
          Ideal.rootsOfUnityMapQuot v.asIdeal 6 1 := by
        rw [map_pow, hpow, map_one]
      have hpow' : χroot ^ orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot) = 1 :=
        hrootsMapInj hmap
      calc
        orderOf χroot ∣ orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot) :=
          orderOf_dvd_of_pow_eq_one hpow'
        _ = 6 := hmapChiOrder
    · calc
        6 = orderOf (Ideal.rootsOfUnityMapQuot v.asIdeal 6 χroot) := hmapChiOrder.symm
        _ ∣ orderOf χroot := orderOf_map_dvd (Ideal.rootsOfUnityMapQuot v.asIdeal 6) χroot
  have hχrootPrim : IsPrimitiveRoot χroot 6 := IsPrimitiveRoot.iff_orderOf.mpr hχrootOrder
  let evalRoot : rootsOfUnity 6 (𝓞 F) →* ℂˣ :=
    (Units.map (D.σ0.comp (algebraMap (𝓞 F) F))).comp
      (rootsOfUnity 6 (𝓞 F)).subtype
  have hcompInj : Function.Injective (D.σ0.comp (algebraMap (𝓞 F) F)) :=
    (RingHom.injective D.σ0).comp (IsFractionRing.injective (𝓞 F) F)
  have hevalInj : Function.Injective evalRoot := by
    intro ζ ζ' h
    apply Subtype.ext
    apply Units.ext
    apply hcompInj
    simpa [evalRoot] using congrArg (fun z : ℂˣ => (z : ℂ)) h
  have hevalPrim : IsPrimitiveRoot (evalRoot χroot) 6 :=
    hχrootPrim.map_of_injective (f := evalRoot) hevalInj
  let a : 𝓞 F := (g : R).out
  have hmk : Ideal.Quotient.mk v.asIdeal a = (g : R) := by simp [a]
  have ha : a ∉ v.asIdeal := by
    intro ha
    have hzero : Ideal.Quotient.mk v.asIdeal a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ha
    apply g.ne_zero
    rw [hmk] at hzero
    exact hzero
  have haFne : (a : F) ≠ 0 := by
    intro hzero
    have ha0 : a = 0 := (IsFractionRing.injective (𝓞 F) F) hzero
    apply g.ne_zero
    have hzero' : Ideal.Quotient.mk v.asIdeal a = 0 := by simp [ha0]
    rw [hmk] at hzero'
    exact hzero'
  let aF : Fˣ := Units.mk0 (a : F) haFne
  have hvalle : HeightOneSpectrum.valuation F v (a : F) ≤ 1 := v.valuation_le_one a
  have hresne : residue v (a : F) ≠ 0 := by
    have hres : residue v (a : F) = (g : R) := by
      calc
        residue v (a : F) = Ideal.Quotient.mk v.asIdeal a := by
          simpa using localIntAux_localResidue_algebraMap (v := v) a
        _ = (g : R) := hmk
    rw [hres]
    exact g.ne_zero
  have hvalone := (localIntAux_localResidue_ne_zero_local (v := v) (a : F) hvalle).mp hresne
  let u := toLoc v aF
  have hu : IsLocUnit v u := localIntAux_localToLoc_isLocUnit (v := v) aF hvalone
  have huVal : Valued.v (u : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hvalone]
  have hlocal : localChi D v u = chi D v (a : F) :=
    localIntAux_localChi_toLoc_integer_eq (v := v) D a ha aF rfl
  have hchiEval : chi D v (a : F) = ((evalRoot χroot : ℂˣ) : ℂ) := by
    unfold chi
    rw [if_neg hresne]
    rfl
  refine ⟨u, hu, huVal, ?_⟩
  rw [hlocal, hchiEval]
  exact IsPrimitiveRoot.coe_units_iff.mpr hevalPrim


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
