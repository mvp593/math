import ArtinPrimitiveRoots.A2.Reflection.MissingPart045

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
theorem reflectionAux_rf_sqf_pairing_product
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (d : S.ExtIdeal) (c : S.SqfExtIdeal)
    (hd : Squarefree d.1) (hdc : IsCoprime d.1 c.1) :
    (∏ v ∈ R.exterior.support d, chi D v (cgen R c)) *
      (∏ w ∈ R.exterior.support (R.exterior.ofSqf c),
        chi D w (bc.gen d : F) ^ (-4 : ℤ)) =
      chiIdealPow D d.1 (cgen R c) 3 := by
  classical
  let dSqf : S.SqfExtIdeal := ⟨d.1, d.property, hd⟩
  have hdExt : R.exterior.ofSqf dSqf = d := by
    apply Subtype.ext
    exact R.exterior.ofSqf_val dSqf
  have hgenD : cgen R dSqf = (bc.gen d : F) := by
    simp only [cgen, hdExt]
  let ds := R.exterior.support d
  let cs := R.exterior.support (R.exterior.ofSqf c)
  have hnotC (v : FinPlace F) (hvd : v ∈ ds) : v ∉ cs := by
    intro hvc
    exact reflectionAux_rf_no_common_prime v d.1 c.1 hdc
      ((R.exterior.mem_support d v).1 hvd)
      (by simpa only [R.exterior.ofSqf_val] using
        (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvc)
  have hnotD (w : FinPlace F) (hwc : w ∈ cs) : w ∉ ds := by
    intro hwd
    exact hnotC w hwd hwc
  have hleft : (∏ v ∈ ds, chi D v (cgen R c)) =
      ∏ v ∈ ds, ∏ w ∈ cs, chi D v (primeGen R w : F) := by
    apply Finset.prod_congr rfl
    intro v hvd
    simpa using reflectionAux_rf_chi_sqf_gen_product R c v
      (R.exterior.support_exterior d v hvd) (hnotC v hvd) (1 : ℤ)
  have hright : (∏ w ∈ cs, chi D w (bc.gen d : F) ^ (-4 : ℤ)) =
      ∏ w ∈ cs, ∏ v ∈ ds, chi D w (primeGen R v : F) ^ (-4 : ℤ) := by
    apply Finset.prod_congr rfl
    intro w hwc
    have hwNot : w ∉ R.exterior.support (R.exterior.ofSqf dSqf) := by
      rw [hdExt]
      exact hnotD w hwc
    have h := reflectionAux_rf_chi_sqf_gen_product R dSqf w
      (R.exterior.support_exterior (R.exterior.ofSqf c) w hwc) hwNot (-4 : ℤ)
    simpa only [hgenD, hdExt] using h
  have hrightSwap :
      (∏ w ∈ cs, ∏ v ∈ ds, chi D w (primeGen R v : F) ^ (-4 : ℤ)) =
        ∏ v ∈ ds, ∏ w ∈ cs, chi D w (primeGen R v : F) ^ (-4 : ℤ) :=
    Finset.prod_comm
  have hfactorD : d.1 = ∏ v ∈ ds, v.asIdeal := by
    simpa only [hdExt] using reflectionAux_rf_sqfIdeal_factorization R dSqf
  have hunit : ∀ v ∈ ds, residue v (cgen R c) ≠ 0 := by
    intro v hvd
    have hvS := R.exterior.support_exterior d v hvd
    have hOrd : ordv v (toLoc v (bc.gen (R.exterior.ofSqf c))) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hvS (R.exterior.ofSqf c)
        (bc.gen (R.exterior.ofSqf c)) (bc.gen_spec (R.exterior.ofSqf c)).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) (hnotC v hvd)]
      norm_num
    have hval : HeightOneSpectrum.valuation F v (cgen R c) = 1 :=
      reflectionAux_rf_globalVal_one_of_ordv_zero v (bc.gen (R.exterior.ofSqf c)) hOrd
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v (cgen R c) hval.le).mpr hval
  calc
    (∏ v ∈ ds, chi D v (cgen R c)) *
        (∏ w ∈ cs, chi D w (bc.gen d : F) ^ (-4 : ℤ)) =
      (∏ v ∈ ds, ∏ w ∈ cs, chi D v (primeGen R w : F)) *
        (∏ v ∈ ds, ∏ w ∈ cs, chi D w (primeGen R v : F) ^ (-4 : ℤ)) := by
      rw [hleft, hright, hrightSwap]
    _ = ∏ v ∈ ds, ∏ w ∈ cs,
        chi D v (primeGen R w : F) * chi D w (primeGen R v : F) ^ (-4 : ℤ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hvd
      rw [Finset.prod_mul_distrib]
    _ = ∏ v ∈ ds, ∏ w ∈ cs, chi D v (primeGen R w : F) ^ (3 : ℤ) := by
      apply Finset.prod_congr rfl
      intro v hvd
      apply Finset.prod_congr rfl
      intro w hwc
      have hvw : v ≠ w := by
        intro heq
        subst w
        exact hnotC v hvd hwc
      simpa using reflectionAux_rf_prime_pairing_identity R v w
        (R.exterior.support_exterior d v hvd)
        (R.exterior.support_exterior (R.exterior.ofSqf c) w hwc) hvw
    _ = ∏ v ∈ ds, chi D v (cgen R c) ^ (3 : ℤ) := by
      apply Finset.prod_congr rfl
      intro v hvd
      exact (reflectionAux_rf_chi_sqf_gen_product R c v
        (R.exterior.support_exterior d v hvd) (hnotC v hvd) (3 : ℤ)).symm
    _ = chiIdealPow D (∏ v ∈ ds, v.asIdeal) (cgen R c) 3 :=
      (reflectionAux_rf_chiIdealPow_primeProduct (D := D) ds (cgen R c) 3 hunit).symm
    _ = chiIdealPow D d.1 (cgen R c) 3 := by rw [← hfactorD]

theorem rf_exterior_factorization :
  (∀ υ h (t : FrozenIndex R h), ‖frozenOmega R υ t‖ ≤ betaIdeal R t.f t.a ∧
    (∀ sd d, ‖frozenRho R υ t sd d‖ ≤ 1) ∧ (∀ sc c, ‖frozenLambda R υ t sc c‖ ≤ 1)) ∧
  ∀ υ h (t : FrozenIndex R h) sd sc d c,
    Squarefree d.1 → IsCoprime d.1 (h.1 * t.n.1) → IsCoprime c.1 t.f.1 → IsCoprime d.1 c.1 →
    cls (S.diagU (bc.gen d)) = sd.1 → cls (S.diagU (bc.gen (R.exterior.ofSqf c))) = sc.1 →
    groupedExterior R t d (frozenFrequency R t d c) *
        (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ =
      frozenOmega R υ t * frozenRho R υ t sd d * frozenLambda R υ t sc c *
        (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) * chiIdealPow D d.1 (cgen R c) 3 := by
  constructor
  · exact reflectionAux_rf_exterior_factor_bounds R
  · intro υ h t sd sc d c hd hdh hcf hdc hsd hsc
    let I := Aideal R c t.n
    have hgenA : S.IsGen (Agen R c t.n : F) I.1 := by
      have hcgen := (bc.gen_spec (R.exterior.ofSqf c)).1
      have hngen := (bc.gen_spec t.n).1
      have hngen3 := reflectionAux_rf_isGen_extPow R t.n (bc.gen t.n) hngen 3
      have hmul := reflectionAux_rf_isGen_extMul R (R.exterior.ofSqf c) (R.exterior.pow t.n 3)
        (bc.gen (R.exterior.ofSqf c)) (bc.gen t.n ^ 3) hcgen hngen3
      change S.IsGen ((bc.gen (R.exterior.ofSqf c) : F) * (bc.gen t.n : F) ^ 3)
        (R.exterior.mul (R.exterior.ofSqf c) (R.exterior.pow t.n 3)).1
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hmul
    have hAallowed : Bd.Allowed (Agen R c t.n) := by
      have hcAllowed := (bc.gen_spec (R.exterior.ofSqf c)).2
      have hnAllowed := (bc.gen_spec t.n).2
      change (cls (S.diagU (bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3)) : S.V) ∈ Bd.B
      rw [map_mul, map_pow]
      exact Bd.B.mul_mem hcAllowed (Bd.B.pow_mem hnAllowed 3)
    have hdecomp : I.1 = c.1 * t.n.1 ^ 3 := by
      dsimp [I, Aideal]
      rw [R.exterior.mul_val, R.exterior.ofSqf_val, R.exterior.pow_val]
    have hcgenC : S.IsGen (bc.gen (R.exterior.ofSqf c) : F) c.1 ∧
        Bd.Allowed (bc.gen (R.exterior.ofSqf c)) := by
      simpa only [R.exterior.ofSqf_val] using
        (bc.gen_spec (R.exterior.ofSqf c))
    have htableData :=
      ArtinPrimitiveRoots.A1.Theta.sphericalTable_product D S A H Bd I.1 I.property
        (Agen R c t.n) ⟨hgenA, hAallowed⟩
    have htableFinite := htableData.1
    have htable := htableData.2.1 c.1 t.n.1
      (bc.gen (R.exterior.ofSqf c)) c.property.2 hdecomp hcgenC
    let ρ : Fˣ := (R.sheets.eps t.u : Fˣ) * bc.gen t.a /
      (bc.gen d * bc.gen t.f) ^ (2 : ℕ)
    have hνfactor : frozenFrequency R t d c = ρ * Agen R c t.n := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        frozenFrequency, Agen, ρ]
      field_simp
    have hExpA (v : FinPlace F) :
        idealExp v I.1 = idealExp v c.1 + 3 * idealExp v t.n.1 := by
      rw [hdecomp, reflectionAux_rf_idealExp_mul v c.1 (t.n.1 ^ 3)
        (by simpa only [Ideal.zero_eq_bot] using c.property.1.1)
        (pow_ne_zero _ (by simpa only [Ideal.zero_eq_bot] using t.n.property.1))]
      rw [reflectionAux_rf_idealExp_pow v t.n.1
        (by simpa only [Ideal.zero_eq_bot] using t.n.property.1) 3]
    have hcop_dn : IsCoprime d.1 t.n.1 := hdh.of_mul_right_right
    have hcop_dh : IsCoprime d.1 h.1 := hdh.of_mul_right_left
    have hnotA (v : FinPlace F) (hvf : v ∉ R.exterior.support t.f) :
        v ∉ R.exterior.support t.a := by
      intro hva
      exact hvf (t.numerator.1 v hva)
    have hgenAOrd0 (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∉ R.exterior.support t.f) :
        ordv v (toLoc v (bc.gen t.a)) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv t.a (bc.gen t.a)
        (bc.gen_spec t.a).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v t.a (hnotA v hvf)]
      norm_num
    have hgenDOrd0 (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) :
        ordv v (toLoc v (bc.gen d)) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv d (bc.gen d) (bc.gen_spec d).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v d hvd]
      norm_num
    have hgenFOrd0 (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∉ R.exterior.support t.f) :
        ordv v (toLoc v (bc.gen t.f)) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv t.f (bc.gen t.f) (bc.gen_spec t.f).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v t.f hvf]
      norm_num
    have hεOrd0 (v : FinPlace F) (hv : v ∉ S.Sf) :
        ordv v (toLoc v (R.sheets.eps t.u : Fˣ)) = 0 := by
      have hval : HeightOneSpectrum.valuation F v
          ((R.sheets.eps t.u : Fˣ) : F) = 1 :=
        Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
          (R.sheets.eps t.u) hv
      have hloc : Valued.v (toLoc v (R.sheets.eps t.u : Fˣ) : v.adicCompletion F) = 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F)
          ((R.sheets.eps t.u : Fˣ) : F)) = 1
        simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hval]
      rw [reflectionAux_rf_ordv_local_log, hloc]
      simp
    have hcop_nf : IsCoprime t.n.1 t.f.1 := t.coprime
    have hno_d_c (v : FinPlace F) (hvd : v ∈ R.exterior.support d) :
        v ∉ R.exterior.support (R.exterior.ofSqf c) := by
      intro hvc
      apply reflectionAux_rf_no_common_prime v d.1 c.1 hdc
        ((R.exterior.mem_support d v).1 hvd)
      simpa only [R.exterior.ofSqf_val] using (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvc
    have hno_d_n (v : FinPlace F) (hvd : v ∈ R.exterior.support d) :
        v ∉ R.exterior.support t.n := by
      intro hvn
      exact reflectionAux_rf_no_common_prime v d.1 t.n.1 hcop_dn
        ((R.exterior.mem_support d v).1 hvd) ((R.exterior.mem_support t.n v).1 hvn)
    have hno_d_f (v : FinPlace F) (hvd : v ∈ R.exterior.support d) :
        v ∉ R.exterior.support t.f := by
      intro hvf
      have hvh : v ∈ R.exterior.support h := t.active.2.1 v hvf
      exact reflectionAux_rf_no_common_prime v d.1 h.1 hcop_dh
        ((R.exterior.mem_support d v).1 hvd) ((R.exterior.mem_support h v).1 hvh)
    have hno_f_c (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
        v ∉ R.exterior.support (R.exterior.ofSqf c) := by
      intro hvc
      exact reflectionAux_rf_no_common_prime v c.1 t.f.1 hcf
        (by simpa only [R.exterior.ofSqf_val] using
          (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvc)
        ((R.exterior.mem_support t.f v).1 hvf)
    have hno_f_n (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
        v ∉ R.exterior.support t.n := by
      intro hvn
      exact reflectionAux_rf_no_common_prime v t.f.1 t.n.1 t.coprime.symm
        ((R.exterior.mem_support t.f v).1 hvf) ((R.exterior.mem_support t.n v).1 hvn)
    have hno_f_d (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
        v ∉ R.exterior.support d := by
      intro hvd
      have hvh : v ∈ R.exterior.support h := t.active.2.1 v hvf
      exact reflectionAux_rf_no_common_prime v h.1 d.1 hcop_dh.symm
        ((R.exterior.mem_support h v).1 hvh) ((R.exterior.mem_support d v).1 hvd)
    have hI_support : ∀ v : FinPlace F, v ∈ R.exterior.support I →
        v ∈ R.exterior.support (R.exterior.ofSqf c) ∨ v ∈ R.exterior.support t.n := by
      intro v hvI
      by_contra hn
      have hnotc : v ∉ R.exterior.support (R.exterior.ofSqf c) := by
        intro hc
        exact hn (Or.inl hc)
      have hnotn : v ∉ R.exterior.support t.n := by
        intro hn'
        exact hn (Or.inr hn')
      have hc0' := reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) hnotc
      have hc0 : idealExp v c.1 = 0 := by
        simpa only [R.exterior.ofSqf_val] using hc0'
      have hn0 := reflectionAux_rf_idealExp_zero_of_not_support R v t.n hnotn
      have hI0 : idealExp v I.1 = 0 := by rw [hExpA v, hc0, hn0]
      exact ((reflectionAux_rf_idealExp_ne_zero_iff_support R v I).mpr hvI) hI0
    have hOrdInv (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
        ordv v x⁻¹ = -ordv v x := by
      have hm := reflectionAux_rf_ordv_mul v x x⁻¹
      have hone : ordv v (1 : (v.adicCompletion F)ˣ) = 0 := by
        simp [ordv]
        rfl
      rw [mul_inv_cancel, hone] at hm
      linarith
    have hOrdDiv (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
        ordv v (x / y) = ordv v x - ordv v y := by
      rw [div_eq_mul_inv, reflectionAux_rf_ordv_mul, hOrdInv]
      ring
    have hOrdPow2 (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
        ordv v (x ^ (2 : ℕ)) = 2 * ordv v x := by
      calc
        ordv v (x ^ (2 : ℕ)) = ordv v (x * x) := by rw [pow_two]
        _ = ordv v x + ordv v x := reflectionAux_rf_ordv_mul v x x
        _ = 2 * ordv v x := by ring
    have hρmap (v : FinPlace F) : toLoc v ρ =
        (toLoc v (R.sheets.eps t.u : Fˣ) * toLoc v (bc.gen t.a)) /
          (toLoc v (bc.gen d) * toLoc v (bc.gen t.f)) ^ (2 : ℕ) := by
      dsimp [ρ]
      simp [map_mul, map_div, div_eq_mul_inv, map_pow]
    have hρord (v : FinPlace F) :
        ordv v (toLoc v ρ) =
          ordv v (toLoc v (R.sheets.eps t.u : Fˣ)) +
            ordv v (toLoc v (bc.gen t.a)) -
              2 * (ordv v (toLoc v (bc.gen d)) + ordv v (toLoc v (bc.gen t.f))) := by
      rw [hρmap, hOrdDiv, reflectionAux_rf_ordv_mul, hOrdPow2, reflectionAux_rf_ordv_mul]
    have hρord_d (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) : ordv v (toLoc v ρ) = -2 := by
      have ha0 : ordv v (toLoc v (bc.gen t.a)) = 0 := by
        rw [reflectionAux_rf_ordv_toLoc_ofGen v hv t.a (bc.gen t.a) (bc.gen_spec t.a).1,
          reflectionAux_rf_idealExp_zero_of_not_support R v t.a (hnotA v (hno_d_f v hvd))]
        rfl
      have hd1 : ordv v (toLoc v (bc.gen d)) = 1 := by
        rw [reflectionAux_rf_ordv_toLoc_ofGen v hv d (bc.gen d) (bc.gen_spec d).1,
          reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v d hd hvd]
        rfl
      have hf0 : ordv v (toLoc v (bc.gen t.f)) = 0 := hgenFOrd0 v hv (hno_d_f v hvd)
      rw [hρord, hεOrd0 v hv, ha0, hd1, hf0]
      norm_num
    have hρord_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v ρ) = idealExp v t.a.1 - 2 := by
      have ha : ordv v (toLoc v (bc.gen t.a)) = idealExp v t.a.1 :=
        reflectionAux_rf_ordv_toLoc_ofGen v hv t.a (bc.gen t.a) (bc.gen_spec t.a).1
      have hd0 : ordv v (toLoc v (bc.gen d)) = 0 := hgenDOrd0 v hv (hno_f_d v hvf)
      have hf1 : ordv v (toLoc v (bc.gen t.f)) = 1 := by
        rw [reflectionAux_rf_ordv_toLoc_ofGen v hv t.f (bc.gen t.f) (bc.gen_spec t.f).1,
          reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v t.f t.active.1 hvf]
        rfl
      rw [hρord, hεOrd0 v hv, ha, hd0, hf1]
      ring
    have hρord_out (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) (hvf : v ∉ R.exterior.support t.f) :
        ordv v (toLoc v ρ) = 0 := by
      rw [hρord, hεOrd0 v hv, hgenAOrd0 v hv hvf,
        hgenDOrd0 v hv hvd, hgenFOrd0 v hv hvf]
      ring
    have hνord (v : FinPlace F) (hv : v ∉ S.Sf) :
        ordv v (toLoc v (frozenFrequency R t d c)) =
          ordv v (toLoc v ρ) + ordv v (toLoc v (Agen R c t.n)) := by
      have hmapν : toLoc v (frozenFrequency R t d c) =
          toLoc v ρ * toLoc v (Agen R c t.n) := by
        rw [← map_mul, hνfactor]
      calc
        ordv v (toLoc v (frozenFrequency R t d c)) =
            ordv v (toLoc v ρ * toLoc v (Agen R c t.n)) := by rw [hmapν]
        _ = ordv v (toLoc v ρ) + ordv v (toLoc v (Agen R c t.n)) :=
          reflectionAux_rf_ordv_mul v _ _
    have hνord_d (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        ordv v (toLoc v (frozenFrequency R t d c)) = -2 := by
      have hInot : v ∉ R.exterior.support I := by
        intro hvI
        rcases hI_support v hvI with hc | hn
        · exact hno_d_c v hvd hc
        · exact hno_d_n v hvd hn
      rw [hνord v hv, hρord_d v hv hvd,
        reflectionAux_rf_ordv_toLoc_ofGen v hv I (Agen R c t.n) hgenA,
        reflectionAux_rf_idealExp_zero_of_not_support R v I hInot]
      norm_num
    have hνord_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v (frozenFrequency R t d c)) = idealExp v t.a.1 - 2 := by
      have hInot : v ∉ R.exterior.support I := by
        intro hvI
        rcases hI_support v hvI with hc | hn
        · exact hno_f_c v hvf hc
        · exact hno_f_n v hvf hn
      rw [hνord v hv, hρord_f v hv hvf,
        reflectionAux_rf_ordv_toLoc_ofGen v hv I (Agen R c t.n) hgenA,
        reflectionAux_rf_idealExp_zero_of_not_support R v I hInot]
      ring
    have hρval (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) (hvf : v ∉ R.exterior.support t.f) :
        Valued.v ((toLoc v ρ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      exact reflectionAux_rf_localVal_one_of_ordv_zero v (toLoc v ρ)
        (hρord_out v hv hvd hvf)
    have hνunitPart (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) (hvf : v ∉ R.exterior.support t.f) :
        unitPart v (toLoc v (frozenFrequency R t d c)) =
          toLoc v ρ * unitPart v (toLoc v (Agen R c t.n)) := by
      have hmapν : toLoc v (frozenFrequency R t d c) =
          toLoc v ρ * toLoc v (Agen R c t.n) := by
        rw [← map_mul, hνfactor]
      rw [hmapν]
      exact reflectionAux_rf_unitPart_mul_of_ord_zero v (toLoc v ρ) (toLoc v (Agen R c t.n))
        (hρord_out v hv hvd hvf)
    have hρLocUnit (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) (hvf : v ∉ R.exterior.support t.f) :
        ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (toLoc v ρ) := by
      simpa [unitPart, hρord_out v hv hvd hvf] using
        (ArtinPrimitiveRoots.A1.Theta.thFactorB_unitPart_isLocUnit v (toLoc v ρ))
    have hWν (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∉ R.exterior.support d) (hvf : v ∉ R.exterior.support t.f) :
        R.T.Wv v (R.C.a v (toLoc v (frozenFrequency R t d c))) =
          localChi D v (toLoc v ρ) ^ (2 * ordv v (toLoc v (Agen R c t.n))) *
            R.T.Wv v (R.C.a v (toLoc v (Agen R c t.n))) := by
      rw [reflectionAux_rf_Wv_sphericalTable R v hv (toLoc v (frozenFrequency R t d c)),
        reflectionAux_rf_Wv_sphericalTable R v hv (toLoc v (Agen R c t.n)),
        hνord v hv, hρord_out v hv hvd hvf, zero_add,
        hνunitPart v hv hvd hvf]
      exact reflectionAux_rf_sphericalTable_unit_mul v hv (ordv v (toLoc v (Agen R c t.n)))
        (toLoc v ρ) (unitPart v (toLoc v (Agen R c t.n)))
        (hρLocUnit v hv hvd hvf)
        (ArtinPrimitiveRoots.A1.Theta.thFactorB_unitPart_isLocUnit v
          (toLoc v (Agen R c t.n)))
    have hprimeGen (v : FinPlace F) (hv : v ∉ S.Sf) :
        S.IsGen (primeGen R v : F) (R.exterior.prime v hv).1 := by
      simpa [primeGen, hv, R.exterior.prime_val v hv] using
        (bc.gen_spec (R.exterior.prime v hv)).1
    have hprimeExp (v : FinPlace F) (hv : v ∉ S.Sf) :
        idealExp v (R.exterior.prime v hv).1 = 1 := by
      rw [R.exterior.prime_val]
      unfold idealExp
      exact Associates.count_self v.associates_irreducible
    have hprimeOrd (v : FinPlace F) (hv : v ∉ S.Sf) :
        ordv v (toLoc v (primeGen R v)) = 1 := by
      calc
        ordv v (toLoc v (primeGen R v)) = idealExp v (R.exterior.prime v hv).1 :=
          reflectionAux_rf_ordv_toLoc_ofGen v hv (R.exterior.prime v hv) (primeGen R v)
            (hprimeGen v hv)
        _ = 1 := by exact_mod_cast hprimeExp v hv
    let τd (v : FinPlace F) :=
      toLoc v (frozenFrequency R t d c) * toLoc v (primeGen R v) ^ (2 : ℕ)
    have hτdOrd (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) : ordv v (τd v) = 0 := by
      dsimp [τd]
      rw [reflectionAux_rf_ordv_mul, hOrdPow2, hνord_d v hv hvd, hprimeOrd v hv]
      norm_num
    have hτdLocUnit (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (τd v) := by
      have hval := reflectionAux_rf_localVal_one_of_ordv_zero v (τd v) (hτdOrd v hv hvd)
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        have hinv : Valued.v (((τd v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
          simp [hval]
        rw [hinv]
    have hlocal_d (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        localR R v 1 0 (toLoc v (frozenFrequency R t d c) *
          toLoc v (primeGen R v) ^ 2) =
            localOmega R v * localChi D v (τd v) := by
      have hw := lem_reflection_local_Weyl R v hv 1 0 (τd v)
        (hτdLocUnit v hv hvd).1 (hτdLocUnit v hv hvd).2
      change localR R v 1 0 (τd v) = _
      exact hw.2.2.2.1 rfl rfl
    let τf (v : FinPlace F) := toLoc v (frozenFrequency R t d c) *
      toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ))
    have hτfOrd (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) : ordv v (τf v) = 0 := by
      dsimp [τf]
      rw [reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_zpow, hνord_f v hv hvf, hprimeOrd v hv]
      ring
    have hτfLocUnit (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (τf v) := by
      have hval := reflectionAux_rf_localVal_one_of_ordv_zero v (τf v) (hτfOrd v hv hvf)
      constructor
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
      · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        have hinv : Valued.v (((τf v)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
          simp [hval]
        rw [hinv]
    have hlocal_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        localR R v (frozenJ t v) (idealExp v t.a.1)
          (toLoc v (frozenFrequency R t d c) *
            toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ))) =
          localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
            localChi D v (τf v) ^ frozenB t v := by
      have hw := lem_reflection_local_Weyl R v hv (frozenJ t v)
        (idealExp v t.a.1) (τf v)
        (hτfLocUnit v hv hvf).1 (hτfLocUnit v hv hvf).2
      obtain ⟨_, _, _, _, _, _, _, hpow, _, _⟩ := hw
      have he : (0 : ℤ) ≤ idealExp v t.a.1 := Int.natCast_nonneg _
      change localR R v (frozenJ t v) (idealExp v t.a.1) (τf v) = _
      exact hpow he
    let δd (v : FinPlace F) : Fˣ :=
      frozenFrequency R t d c * primeGen R v ^ (2 : ℕ)
    have hτdMap (v : FinPlace F) : toLoc v (δd v) = τd v := by
      dsimp [δd, τd]
      simp [map_mul, map_pow]
    have hτdChi (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        localChi D v (τd v) = chi D v (δd v : F) := by
      rw [← hτdMap v]
      apply reflectionAux_rf_localChi_toLoc v hv (δd v)
      exact reflectionAux_rf_globalVal_one_of_ordv_zero v (δd v) (by
        rw [hτdMap v]
        exact hτdOrd v hv hvd)
    let θd (v : FinPlace F) : Fˣ :=
      (R.sheets.eps t.u : Fˣ) * bc.gen t.a * bc.gen t.n ^ (3 : ℕ) *
        (bc.gen d / primeGen R v) ^ (-2 : ℤ) * (bc.gen t.f) ^ (-2 : ℤ)
    have hδdFactor (v : FinPlace F) :
        δd v = θd v * bc.gen (R.exterior.ofSqf c) := by
      apply Units.ext
      simp only [δd, θd, frozenFrequency, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
      field_simp
    have hgenCOrd_d (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        ordv v (toLoc v (bc.gen (R.exterior.ofSqf c))) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv (R.exterior.ofSqf c)
          (bc.gen (R.exterior.ofSqf c)) (bc.gen_spec _).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) (hno_d_c v hvd)]
      norm_num
    have hθdOrd (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) : ordv v (toLoc v (θd v)) = 0 := by
      have hδ : ordv v (toLoc v (δd v)) = 0 := by
        rw [hτdMap v]
        exact hτdOrd v hv hvd
      have hmap : toLoc v (δd v) =
          toLoc v (θd v) * toLoc v (bc.gen (R.exterior.ofSqf c)) := by
        rw [← map_mul, hδdFactor]
      rw [hmap, reflectionAux_rf_ordv_mul, hgenCOrd_d v hv hvd] at hδ
      linarith
    have hχdSplit (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvd : v ∈ R.exterior.support d) :
        chi D v (δd v : F) =
          chi D v (θd v : F) * chi D v (bc.gen (R.exterior.ofSqf c) : F) := by
      have hfield : (δd v : F) = (θd v : F) * (bc.gen (R.exterior.ofSqf c) : F) :=
        congrArg (fun z : Fˣ => (z : F)) (hδdFactor v)
      have htVal := reflectionAux_rf_globalVal_one_of_ordv_zero v (θd v) (hθdOrd v hv hvd)
      have hcVal := reflectionAux_rf_globalVal_one_of_ordv_zero v
        (bc.gen (R.exterior.ofSqf c)) (hgenCOrd_d v hv hvd)
      have htLe : HeightOneSpectrum.valuation F v (θd v : F) ≤ 1 := by
        rw [htVal]
      have hcLe : HeightOneSpectrum.valuation F v
          (bc.gen (R.exterior.ofSqf c) : F) ≤ 1 := by rw [hcVal]
      have htRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v (θd v : F) htLe).mpr htVal
      have hcRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v
        (bc.gen (R.exterior.ofSqf c) : F) hcLe).mpr hcVal
      have hmul := reflectionAux_rf_chi_zpow_mul (D := D) (S := S) v hv (θd v : F)
        (bc.gen (R.exterior.ofSqf c) : F) htRes hcRes htLe hcLe 1
      calc
        chi D v (δd v : F) = chi D v ((θd v : F) * (bc.gen (R.exterior.ofSqf c) : F)) := by
          rw [hfield]
        _ = chi D v (θd v : F) * chi D v (bc.gen (R.exterior.ofSqf c) : F) := by
          simpa using hmul
    let δf (v : FinPlace F) : Fˣ :=
      frozenFrequency R t d c * primeGen R v ^ (2 - (idealExp v t.a.1 : ℤ))
    have hτfMap (v : FinPlace F) : toLoc v (δf v) = τf v := by
      dsimp [δf, τf]
      simp [map_mul, map_zpow]
    have hτfChi (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        localChi D v (τf v) = chi D v (δf v : F) := by
      rw [← hτfMap v]
      apply reflectionAux_rf_localChi_toLoc v hv (δf v)
      exact reflectionAux_rf_globalVal_one_of_ordv_zero v (δf v) (by
        rw [hτfMap v]
        exact hτfOrd v hv hvf)
    let θf (v : FinPlace F) : Fˣ :=
      (R.sheets.eps t.u : Fˣ) * bc.gen t.a /
        (primeGen R v) ^ (idealExp v t.a.1) * bc.gen t.n ^ (3 : ℕ) *
          (bc.gen t.f / primeGen R v) ^ (-2 : ℤ)
    have hδfFactor (v : FinPlace F) :
        δf v = θf v * bc.gen (R.exterior.ofSqf c) * (bc.gen d) ^ (-2 : ℤ) := by
      apply Units.ext
      simp only [δf, θf, frozenFrequency, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
      field_simp
      rw [← zpow_natCast]
      rw [← zpow_add₀ (Units.ne_zero (primeGen R v))]
      rw [← zpow_natCast]
      congr 1
      ring
    have hgenCOrd_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v (bc.gen (R.exterior.ofSqf c))) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv (R.exterior.ofSqf c)
          (bc.gen (R.exterior.ofSqf c)) (bc.gen_spec _).1,
        reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) (hno_f_c v hvf)]
      norm_num
    have hgenDOrd_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v (bc.gen d)) = 0 := hgenDOrd0 v hv (hno_f_d v hvf)
    have hDpowOrd_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v ((bc.gen d) ^ (-2 : ℤ))) = 0 := by
      rw [show toLoc v ((bc.gen d) ^ (-2 : ℤ)) =
          (toLoc v (bc.gen d)) ^ (-2 : ℤ) by simp [map_zpow],
        reflectionAux_rf_ordv_zpow, hgenDOrd_f v hv hvf]
      norm_num
    have hθfOrd (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) : ordv v (toLoc v (θf v)) = 0 := by
      have hδ : ordv v (toLoc v (δf v)) = 0 := by
        rw [hτfMap v]
        exact hτfOrd v hv hvf
      have hmap : toLoc v (δf v) =
          toLoc v (θf v) * toLoc v (bc.gen (R.exterior.ofSqf c)) *
            toLoc v ((bc.gen d) ^ (-2 : ℤ)) := by
        simpa [map_mul, map_zpow] using congrArg (toLoc v) (hδfFactor v)
      rw [hmap, reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, hgenCOrd_f v hv hvf,
        hDpowOrd_f v hv hvf] at hδ
      linarith
    have hmapθgc (v : FinPlace F) : toLoc v (θf v * bc.gen (R.exterior.ofSqf c)) =
        toLoc v (θf v) * toLoc v (bc.gen (R.exterior.ofSqf c)) := by simp [map_mul]
    have hθgcOrd_f (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        ordv v (toLoc v (θf v * bc.gen (R.exterior.ofSqf c))) = 0 := by
      rw [hmapθgc v, reflectionAux_rf_ordv_mul, hθfOrd v hv hvf, hgenCOrd_f v hv hvf]
      norm_num
    have hθfChiSplit (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvf : v ∈ R.exterior.support t.f) :
        chi D v (δf v : F) ^ frozenB t v =
          chi D v (θf v : F) ^ frozenB t v *
            chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v *
              chi D v (bc.gen d : F) ^ (-2 * frozenB t v) := by
      have hfield : (δf v : F) =
          (θf v : F) * (bc.gen (R.exterior.ofSqf c) : F) *
            (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F) :=
        congrArg (fun z : Fˣ => (z : F)) (hδfFactor v)
      have htVal := reflectionAux_rf_globalVal_one_of_ordv_zero v (θf v) (hθfOrd v hv hvf)
      have hcVal := reflectionAux_rf_globalVal_one_of_ordv_zero v
        (bc.gen (R.exterior.ofSqf c)) (hgenCOrd_f v hv hvf)
      have htcVal := reflectionAux_rf_globalVal_one_of_ordv_zero v
        (θf v * bc.gen (R.exterior.ofSqf c)) (hθgcOrd_f v hv hvf)
      have hdVal := reflectionAux_rf_globalVal_one_of_ordv_zero v (bc.gen d)
        (hgenDOrd_f v hv hvf)
      have hd2Val := reflectionAux_rf_globalVal_one_of_ordv_zero v ((bc.gen d) ^ (-2 : ℤ))
        (hDpowOrd_f v hv hvf)
      have htLe : HeightOneSpectrum.valuation F v (θf v : F) ≤ 1 := by rw [htVal]
      have hcLe : HeightOneSpectrum.valuation F v
          (bc.gen (R.exterior.ofSqf c) : F) ≤ 1 := by rw [hcVal]
      have htcLe : HeightOneSpectrum.valuation F v
          ((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F) ≤ 1 := by rw [htcVal]
      have hd2Le : HeightOneSpectrum.valuation F v
          (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F) ≤ 1 := by rw [hd2Val]
      have htRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v (θf v : F) htLe).mpr htVal
      have hcRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v
        (bc.gen (R.exterior.ofSqf c) : F) hcLe).mpr hcVal
      have htcRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v
        ((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F) htcLe).mpr htcVal
      have hd2Res := ((a2_bridge_SYMBOL D S).residue_ne_zero v
        (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F) hd2Le).mpr hd2Val
      have hmul₂ := reflectionAux_rf_chi_zpow_mul (D := D) (S := S) v hv
        ((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F)
        (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F)
        htcRes hd2Res htcLe hd2Le (frozenB t v)
      have hmul₁ := reflectionAux_rf_chi_zpow_mul (D := D) (S := S) v hv
        (θf v : F) (bc.gen (R.exterior.ofSqf c) : F)
        htRes hcRes htLe hcLe (frozenB t v)
      have hmul₁' :
          chi D v ((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F) ^ frozenB t v =
            chi D v (θf v : F) ^ frozenB t v *
              chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v := by
        simpa only [Units.val_mul] using hmul₁
      have hchiDVal := reflectionAux_rf_globalVal_one_of_ordv_zero v (bc.gen d)
        (hgenDOrd_f v hv hvf)
      have hchiDRes := ((a2_bridge_SYMBOL D S).residue_ne_zero v
        (bc.gen d : F) (by rw [hchiDVal])).mpr hchiDVal
      have hchiDpow := reflectionAux_rf_chi_argument_zpow (D := D) (S := S) v hv (bc.gen d)
        hchiDVal (-2 : ℤ)
      calc
        chi D v (δf v : F) ^ frozenB t v =
            chi D v (((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F) *
              (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F)) ^ frozenB t v := by
                rw [hfield]
                simp only [Units.val_mul, mul_assoc]
        _ = chi D v ((θf v * bc.gen (R.exterior.ofSqf c) : Fˣ) : F) ^ frozenB t v *
              chi D v (((bc.gen d) ^ (-2 : ℤ) : Fˣ) : F) ^ frozenB t v := by
                simpa using hmul₂
        _ = chi D v (θf v : F) ^ frozenB t v *
                chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v *
                chi D v (bc.gen d : F) ^ (-2 * frozenB t v) := by
                  rw [hmul₁', hchiDpow, zpow_mul]
    have hnotI_d (v : FinPlace F) (hvd : v ∈ R.exterior.support d) :
        v ∉ R.exterior.support I := by
      intro hvI
      rcases hI_support v hvI with hc | hn
      · exact hno_d_c v hvd hc
      · exact hno_d_n v hvd hn
    have hnotI_f (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
        v ∉ R.exterior.support I := by
      intro hvI
      rcases hI_support v hvI with hc | hn
      · exact hno_f_c v hvf hc
      · exact hno_f_n v hvf hn
    have hIExpZero (v : FinPlace F) (hvI : v ∉ R.exterior.support I) :
        idealExp v I.1 = 0 := reflectionAux_rf_idealExp_zero_of_not_support R v I hvI
    have hAordZero (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvI : v ∉ R.exterior.support I) :
        ordv v (toLoc v (Agen R c t.n)) = 0 := by
      rw [reflectionAux_rf_ordv_toLoc_ofGen v hv I (Agen R c t.n) hgenA,
        hIExpZero v hvI]
      norm_num
    have hAtableOne (v : FinPlace F) (hv : v ∉ S.Sf)
        (hvI : v ∉ R.exterior.support I) :
        sphericalTable D A v (ordv v (toLoc v (Agen R c t.n)))
          (unitPart v (toLoc v (Agen R c t.n))) = 1 := by
      rw [hAordZero v hv hvI]
      simp [sphericalTable]
    let alphaGlobal (v : FinPlace F) : ℂ :=
      if hv : v ∉ S.Sf then
        sphericalTable D A v (ordv v (toLoc v (Agen R c t.n)))
          (unitPart v (toLoc v (Agen R c t.n))) else 1
    let phaseGlobal (v : FinPlace F) : ℂ :=
      if hv : v ∉ S.Sf then
        localChi D v (toLoc v ρ) ^ (2 * ordv v (toLoc v (Agen R c t.n))) else 1
    let outsideGlobal (v : FinPlace F) : ℂ :=
      if hv : v ∉ S.Sf ∧ v ∉ R.exterior.support d ∧
          v ∉ R.exterior.support t.f then
        R.T.Wv v (R.C.a v (toLoc v (frozenFrequency R t d c))) else 1
    have hAlphaSupport : Function.mulSupport alphaGlobal ⊆ R.exterior.support I := by
      intro v hvα
      by_cases hv : v ∉ S.Sf
      · by_contra hvI
        have hone := hAtableOne v hv hvI
        apply hvα
        simp [alphaGlobal, hv, hone]
      · simp [alphaGlobal, hv] at hvα
    have hPhaseSupport : Function.mulSupport phaseGlobal ⊆ R.exterior.support I := by
      intro v hvφ
      by_cases hv : v ∉ S.Sf
      · by_contra hvI
        have hzero := hAordZero v hv hvI
        apply hvφ
        simp [phaseGlobal, hv, hzero]
      · simp [phaseGlobal, hv] at hvφ
    have hAlphaFinite : Function.HasFiniteMulSupport alphaGlobal := by
      change (Function.mulSupport alphaGlobal).Finite
      exact (R.exterior.support I).finite_toSet.subset hAlphaSupport
    have hPhaseFinite : Function.HasFiniteMulSupport phaseGlobal := by
      change (Function.mulSupport phaseGlobal).Finite
      exact (R.exterior.support I).finite_toSet.subset hPhaseSupport
    have hAlphaGlobalProd : (∏ᶠ v : FinPlace F, alphaGlobal v) =
        ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
          sphericalTable D A v.1 (ordv v.1 (toLoc v.1 (Agen R c t.n)))
            (unitPart v.1 (toLoc v.1 (Agen R c t.n))) := by
      have hcond : (∏ᶠ v : FinPlace F, alphaGlobal v) =
          ∏ᶠ v : FinPlace F, ∏ᶠ (_ : v ∉ S.Sf),
            sphericalTable D A v (ordv v (toLoc v (Agen R c t.n)))
              (unitPart v (toLoc v (Agen R c t.n))) := by
        apply finprod_congr
        intro v
        by_cases hv : v ∉ S.Sf
        · simp [alphaGlobal, hv, finprod_eq_if]
        · simp [alphaGlobal, hv, finprod_eq_if]
      rw [hcond, ← finprod_subtype_eq_finprod_cond (p := fun v : FinPlace F => v ∉ S.Sf)]
    have hAlphaTableProd : (∏ᶠ v : FinPlace F, alphaGlobal v) =
        gamma D S A 2 c.1 (bc.gen (R.exterior.ofSqf c) : F) *
          (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) := by
      rw [hAlphaGlobalProd, htable]
      simp only [qI, Complex.ofReal_div, Complex.ofReal_inv]
      ring_nf
    have houtsidePoint (v : FinPlace F) :
        outsideGlobal v = alphaGlobal v * phaseGlobal v := by
      by_cases hv : v ∉ S.Sf
      · by_cases hvd : v ∈ R.exterior.support d
        · have hnotI := hnotI_d v hvd
          have hAone := hAtableOne v hv hnotI
          have hAord := hAordZero v hv hnotI
          rw [hAord] at hAone
          simp [outsideGlobal, alphaGlobal, phaseGlobal, hv, hvd, hAone, hAord]
        · by_cases hvf : v ∈ R.exterior.support t.f
          · have hnotI := hnotI_f v hvf
            have hAone := hAtableOne v hv hnotI
            have hAord := hAordZero v hv hnotI
            rw [hAord] at hAone
            simp [outsideGlobal, alphaGlobal, phaseGlobal, hv, hvd, hvf, hAone, hAord]
          · have hW := hWν v hv hvd hvf
            have hA := reflectionAux_rf_Wv_sphericalTable R v hv (toLoc v (Agen R c t.n))
            calc
              outsideGlobal v =
                  R.T.Wv v (R.C.a v (toLoc v (frozenFrequency R t d c))) := by
                    simp [outsideGlobal, hv, hvd, hvf]
              _ = localChi D v (toLoc v ρ) ^
                    (2 * ordv v (toLoc v (Agen R c t.n))) *
                    sphericalTable D A v (ordv v (toLoc v (Agen R c t.n)))
                      (unitPart v (toLoc v (Agen R c t.n))) := by
                    rw [hW, hA]
              _ = alphaGlobal v * phaseGlobal v := by
                    simp [alphaGlobal, phaseGlobal, hv, mul_comm]
      · have hvS : v ∈ S.Sf := by
          by_contra hnot
          exact hv hnot
        simp [outsideGlobal, alphaGlobal, phaseGlobal, hvS]
    have hOutsideProd : (∏ᶠ v : FinPlace F, outsideGlobal v) =
        gamma D S A 2 c.1 (bc.gen (R.exterior.ofSqf c) : F) *
          (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) *
            ∏ v ∈ R.exterior.support I, phaseGlobal v := by
      calc
        (∏ᶠ v : FinPlace F, outsideGlobal v) =
            ∏ᶠ v : FinPlace F, alphaGlobal v * phaseGlobal v := by
              apply finprod_congr
              exact houtsidePoint
        _ = (∏ᶠ v : FinPlace F, alphaGlobal v) *
            ∏ᶠ v : FinPlace F, phaseGlobal v :=
              finprod_mul_distrib hAlphaFinite hPhaseFinite
        _ = gamma D S A 2 c.1 (bc.gen (R.exterior.ofSqf c) : F) *
            (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) *
              ∏ v ∈ R.exterior.support I, phaseGlobal v := by
              rw [hAlphaTableProd,
                finprod_eq_prod_of_mulSupport_subset phaseGlobal hPhaseSupport]
    have hsupportCsubI : R.exterior.support (R.exterior.ofSqf c) ⊆
        R.exterior.support I := by
      intro v hvC
      have hdivC : v.asIdeal ∣ c.1 := by
        simpa only [R.exterior.ofSqf_val] using
          (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvC
      have hdivI : v.asIdeal ∣ I.1 := by
        rw [hdecomp]
        exact dvd_mul_of_dvd_left hdivC _
      exact (R.exterior.mem_support I v).2 hdivI
    have hphaseC (v : FinPlace F) (hvI : v ∈ R.exterior.support I) :
        phaseGlobal v = if v ∈ R.exterior.support (R.exterior.ofSqf c) then
          localChi D v (toLoc v ρ) ^ (2 : ℤ) else 1 := by
      have hvS := R.exterior.support_exterior I v hvI
      have hvd : v ∉ R.exterior.support d := by
        intro hdv
        exact hnotI_d v hdv hvI
      have hvf : v ∉ R.exterior.support t.f := by
        intro hvf
        exact hnotI_f v hvf hvI
      have hρloc := hρLocUnit v hvS hvd hvf
      have hρsix := (a2_bridge_SYMBOL D S).localChi_six v hvS (toLoc v ρ) hρloc
      have hρsixInt : localChi D v (toLoc v ρ) ^ (6 : ℤ) = 1 := by simpa using hρsix
      have hρne : localChi D v (toLoc v ρ) ≠ 0 := by
        intro hz
        rw [hz] at hρsix
        norm_num at hρsix
      have hAord : ordv v (toLoc v (Agen R c t.n)) =
          (idealExp v c.1 : ℤ) + 3 * (idealExp v t.n.1 : ℤ) := by
        calc
          ordv v (toLoc v (Agen R c t.n)) = (idealExp v I.1 : ℤ) :=
            reflectionAux_rf_ordv_toLoc_ofGen v hvS I (Agen R c t.n) hgenA
          _ = (idealExp v c.1 : ℤ) + 3 * (idealExp v t.n.1 : ℤ) := by
            exact_mod_cast hExpA v
      have hphaseExpr : phaseGlobal v =
          localChi D v (toLoc v ρ) ^ (2 * ordv v (toLoc v (Agen R c t.n))) := by
        simp [phaseGlobal, hvS]
      by_cases hvC : v ∈ R.exterior.support (R.exterior.ofSqf c)
      · have hcExp : idealExp v c.1 = 1 := by
          have hsq : Squarefree (R.exterior.ofSqf c).1 := by
            simpa only [R.exterior.ofSqf_val] using c.property.2
          have h := reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v
            (R.exterior.ofSqf c) hsq hvC
          simpa only [R.exterior.ofSqf_val] using h
        have hpow6 (k : ℤ) : localChi D v (toLoc v ρ) ^ (6 * k) = 1 := by
          rw [zpow_mul, hρsixInt, one_zpow]
        rw [hphaseExpr, hAord, hcExp, if_pos hvC]
        calc
          localChi D v (toLoc v ρ) ^ (2 * (1 + 3 * (idealExp v t.n.1 : ℤ))) =
              localChi D v (toLoc v ρ) ^ (2 + 6 * (idealExp v t.n.1 : ℤ)) := by
                congr 1
                ring
          _ = localChi D v (toLoc v ρ) ^ (2 : ℤ) *
                localChi D v (toLoc v ρ) ^ (6 * (idealExp v t.n.1 : ℤ)) :=
              zpow_add₀ hρne _ _
          _ = localChi D v (toLoc v ρ) ^ (2 : ℤ) := by rw [hpow6, mul_one]
      · have hcExp : idealExp v c.1 = 0 := by
          have h := reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) hvC
          simpa only [R.exterior.ofSqf_val] using h
        have hpow6 (k : ℤ) : localChi D v (toLoc v ρ) ^ (6 * k) = 1 := by
          rw [zpow_mul, hρsixInt, one_zpow]
        rw [hphaseExpr, hAord, hcExp, if_neg hvC]
        have he : 2 * ((0 : ℕ) + 3 * idealExp v t.n.1 : ℤ) =
            6 * (idealExp v t.n.1 : ℤ) := by ring
        rw [he, hpow6]
    have hphaseProduct :
        ∏ v ∈ R.exterior.support I, phaseGlobal v =
          ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            localChi D v (toLoc v ρ) ^ (2 : ℤ) := by
      have hfilter : (R.exterior.support I).filter
          (fun v => v ∈ R.exterior.support (R.exterior.ofSqf c)) =
            R.exterior.support (R.exterior.ofSqf c) := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · exact And.right
        · intro hvC
          exact ⟨hsupportCsubI hvC, hvC⟩
      calc
        ∏ v ∈ R.exterior.support I, phaseGlobal v =
            ∏ v ∈ R.exterior.support I,
              if v ∈ R.exterior.support (R.exterior.ofSqf c) then
                localChi D v (toLoc v ρ) ^ (2 : ℤ) else 1 := by
                  apply Finset.prod_congr rfl
                  intro v hvI
                  exact hphaseC v hvI
        _ = ∏ v ∈ (R.exterior.support I).filter
              (fun v => v ∈ R.exterior.support (R.exterior.ofSqf c)),
              localChi D v (toLoc v ρ) ^ (2 : ℤ) := by rw [← Finset.prod_filter]
        _ = ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
              localChi D v (toLoc v ρ) ^ (2 : ℤ) := by rw [hfilter]
    have hno_c_d (v : FinPlace F)
        (hvC : v ∈ R.exterior.support (R.exterior.ofSqf c)) :
        v ∉ R.exterior.support d := by
      intro hvd
      exact reflectionAux_rf_no_common_prime v d.1 c.1 hdc
        ((R.exterior.mem_support d v).1 hvd)
        (by simpa only [R.exterior.ofSqf_val] using
          (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvC)
    have hno_c_f (v : FinPlace F)
        (hvC : v ∈ R.exterior.support (R.exterior.ofSqf c)) :
        v ∉ R.exterior.support t.f := by
      intro hvf
      exact reflectionAux_rf_no_common_prime v c.1 t.f.1 hcf
        (by simpa only [R.exterior.ofSqf_val] using
          (R.exterior.mem_support (R.exterior.ofSqf c) v).1 hvC)
        ((R.exterior.mem_support t.f v).1 hvf)
    have hphaseGlobalChi :
        ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
          localChi D v (toLoc v ρ) ^ (2 : ℤ) =
        ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
          chi D v (ρ : F) ^ (2 : ℤ) := by
      apply Finset.prod_congr rfl
      intro v hvC
      have hvS := R.exterior.support_exterior (R.exterior.ofSqf c) v hvC
      have hval := reflectionAux_rf_globalVal_one_of_ordv_zero v ρ
        (hρord_out v hvS (hno_c_d v hvC) (hno_c_f v hvC))
      rw [reflectionAux_rf_localChi_toLoc v hvS ρ hval]
    have hlocalDfactor (v : FinPlace F) (hvd : v ∈ R.exterior.support d) :
        localR R v 1 0 (toLoc v (frozenFrequency R t d c) *
          toLoc v (primeGen R v) ^ (2 : ℕ)) =
          localOmega R v * chi D v (θd v : F) *
            chi D v (bc.gen (R.exterior.ofSqf c) : F) := by
      have hv := R.exterior.support_exterior d v hvd
      have hloc := hlocal_d v hv hvd
      rw [hτdChi v hv hvd, hχdSplit v hv hvd] at hloc
      simpa [τd, mul_assoc] using hloc
    have hlocalFfactor (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
        localR R v (frozenJ t v) (idealExp v t.a.1)
          (toLoc v (frozenFrequency R t d c) *
            toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ))) =
          localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
            chi D v (θf v : F) ^ frozenB t v *
              chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v *
                chi D v (bc.gen d : F) ^ (-2 * frozenB t v) := by
      have hv := R.exterior.support_exterior t.f v hvf
      have hloc := hlocal_f v hv hvf
      rw [hτfChi v hv hvf, hθfChiSplit v hv hvf] at hloc
      simpa [τf, mul_assoc] using hloc
    have hdProduct :
        (∏ v ∈ R.exterior.support d,
          localR R v 1 0 (toLoc v (frozenFrequency R t d c) *
            toLoc v (primeGen R v) ^ 2)) =
          ∏ v ∈ R.exterior.support d,
            localOmega R v * chi D v (θd v : F) *
              chi D v (bc.gen (R.exterior.ofSqf c) : F) := by
      apply Finset.prod_congr rfl
      intro v hvd
      exact hlocalDfactor v hvd
    have hfProduct :
        (∏ v ∈ R.exterior.support t.f,
          localR R v (frozenJ t v) (idealExp v t.a.1)
            (toLoc v (frozenFrequency R t d c) *
              toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ)))) =
          ∏ v ∈ R.exterior.support t.f,
            localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
              chi D v (θf v : F) ^ frozenB t v *
              chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v *
                chi D v (bc.gen d : F) ^ (-2 * frozenB t v) := by
      apply Finset.prod_congr rfl
      intro v hvf
      exact hlocalFfactor v hvf
    have hgroupBase :
        groupedExterior R t d (frozenFrequency R t d c) *
            (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ =
          inactiveScalar R h t.f *
            (∏ v ∈ R.exterior.support d,
              localOmega R v * chi D v (θd v : F) *
                chi D v (bc.gen (R.exterior.ofSqf c) : F)) *
            (∏ v ∈ R.exterior.support t.f,
              localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
                chi D v (θf v : F) ^ frozenB t v *
                chi D v (bc.gen (R.exterior.ofSqf c) : F) ^ frozenB t v *
                  chi D v (bc.gen d : F) ^ (-2 * frozenB t v)) *
            (gamma D S A 2 c.1 (bc.gen (R.exterior.ofSqf c) : F) *
              (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) *
              (∏ v ∈ R.exterior.support (R.exterior.ofSqf c), chi D v (ρ : F) ^ (2 : ℤ))) *
            (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ := by
      change inactiveScalar R h t.f *
          (∏ v ∈ R.exterior.support d,
            localR R v 1 0 (toLoc v (frozenFrequency R t d c) *
              toLoc v (primeGen R v) ^ (2 : ℕ))) *
          (∏ v ∈ R.exterior.support t.f,
            localR R v (frozenJ t v) (idealExp v t.a.1)
              (toLoc v (frozenFrequency R t d c) *
                toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ)))) *
          (∏ᶠ v : FinPlace F, outsideGlobal v) *
          (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ = _
      rw [hdProduct, hfProduct, hOutsideProd, hphaseProduct, hphaseGlobalChi]
    let Lh : Fˣ →* ℂˣ := (R.chars.L υ).L.comp S.diagU
    have hLeps : Lh (R.sheets.eps t.u : Fˣ) = 1 := by
      change (R.chars.L υ).L (S.diagU (R.sheets.eps t.u)) = 1
      exact (R.chars.L υ).trivial_US (R.sheets.eps t.u) (R.sheets.eps t.u).property
    have hLimageν : Lh (frozenFrequency R t d c) =
        Lh (R.sheets.eps t.u : Fˣ) * Lh (bc.gen t.a) *
          Lh (bc.gen (R.exterior.ofSqf c)) * Lh (bc.gen t.n) ^ (3 : ℕ) /
            (Lh (bc.gen d) * Lh (bc.gen t.f)) ^ (2 : ℕ) := by
      simp [Lh, frozenFrequency, map_mul, map_div, map_pow]
    have hLunitEq : (Lh (frozenFrequency R t d c))⁻¹ =
        (Lh (bc.gen t.a))⁻¹ * (Lh (bc.gen t.n)) ^ (-3 : ℤ) *
          (Lh (bc.gen t.f)) ^ (2 : ℤ) * (Lh (bc.gen d)) ^ (2 : ℤ) *
            (Lh (bc.gen (R.exterior.ofSqf c)))⁻¹ := by
      apply Units.ext
      have hνval : ((Lh (frozenFrequency R t d c) : ℂˣ) : ℂ) =
          ((Lh (R.sheets.eps t.u : Fˣ) : ℂˣ) : ℂ) *
            ((Lh (bc.gen t.a) : ℂˣ) : ℂ) *
            ((Lh (bc.gen (R.exterior.ofSqf c)) : ℂˣ) : ℂ) *
              ((Lh (bc.gen t.n) : ℂˣ) : ℂ) ^ (3 : ℕ) /
                (((Lh (bc.gen d) : ℂˣ) : ℂ) *
                  ((Lh (bc.gen t.f) : ℂˣ) : ℂ)) ^ (2 : ℕ) := by
        simpa only [Units.val_mul, Units.val_div_eq_div_val,
          Units.val_pow_eq_pow_val] using congrArg (fun z : ℂˣ => (z : ℂ)) hLimageν
      have hna : ((Lh (bc.gen t.a) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hnc : ((Lh (bc.gen (R.exterior.ofSqf c)) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hnn : ((Lh (bc.gen t.n) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hnd : ((Lh (bc.gen d) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hnf : ((Lh (bc.gen t.f) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
      rw [hνval, hLeps]
      rw [mul_pow, zpow_neg]
      field_simp [hna, hnc, hnn, hnd, hnf]
      ring
      norm_num
    have hLcomplexEq :
        (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ =
          (Lvalue R υ (S.diagU (bc.gen t.a)))⁻¹ *
            Lvalue R υ (S.diagU (bc.gen t.n)) ^ (-3 : ℤ) *
            Lvalue R υ (S.diagU (bc.gen t.f)) ^ (2 : ℤ) *
            Lvalue R υ (S.diagU (bc.gen d)) ^ (2 : ℤ) *
            (Lvalue R υ (S.diagU (bc.gen (R.exterior.ofSqf c))))⁻¹ := by
      have h := congrArg (fun z : ℂˣ => (z : ℂ)) hLunitEq
      simpa [Lvalue, Lh, Units.val_zpow_eq_zpow_val] using h
    let τc (v : FinPlace F) : Fˣ := bc.gen (R.exterior.ofSqf c) / primeGen R v
    let θc (v : FinPlace F) : Fˣ := τc v * ρ * bc.gen d ^ (2 : ℕ)
    have hθcDef (v : FinPlace F) : θc v =
        (R.sheets.eps t.u : Fˣ) * bc.gen t.a * τc v * bc.gen t.f ^ (-2 : ℤ) := by
      apply Units.ext
      simp only [θc, ρ, Units.val_mul, Units.val_div_eq_div_val,
        Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
      simp only [zpow_neg]
      norm_num
      field_simp <;> ring
    have hχcPhase (v : FinPlace F)
        (hvC : v ∈ R.exterior.support (R.exterior.ofSqf c)) :
        chi D v (τc v : F) ^ (2 : ℤ) * chi D v (ρ : F) ^ (2 : ℤ) =
          chi D v (θc v : F) ^ (2 : ℕ) * chi D v (bc.gen d : F) ^ (-4 : ℤ) := by
      have hvS := R.exterior.support_exterior (R.exterior.ofSqf c) v hvC
      have hDord := hgenDOrd0 v hvS (hno_c_d v hvC)
      have hρordC := hρord_out v hvS (hno_c_d v hvC) (hno_c_f v hvC)
      have hτord : ordv v (toLoc v (τc v)) = 0 := by
        have hsq : Squarefree (R.exterior.ofSqf c).1 := by
          simpa only [R.exterior.ofSqf_val] using c.property.2
        have hcExp := reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v
          (R.exterior.ofSqf c) hsq hvC
        simp only [τc, map_div]
        rw [hOrdDiv, reflectionAux_rf_ordv_toLoc_ofGen v hvS (R.exterior.ofSqf c)
          (bc.gen (R.exterior.ofSqf c)) (bc.gen_spec _).1, hcExp, hprimeOrd v hvS]
        norm_num
      have hθord : ordv v (toLoc v (θc v)) = 0 := by
        simp only [θc, map_mul, map_pow]
        rw [reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, hOrdPow2, hτord, hρordC, hDord]
        norm_num
      have hτval := reflectionAux_rf_globalVal_one_of_ordv_zero v (τc v) hτord
      have hρvalC := reflectionAux_rf_globalVal_one_of_ordv_zero v ρ hρordC
      have hθval := reflectionAux_rf_globalVal_one_of_ordv_zero v (θc v) hθord
      have hDval := reflectionAux_rf_globalVal_one_of_ordv_zero v (bc.gen d) hDord
      have hDnegVal : HeightOneSpectrum.valuation F v
          ((bc.gen d ^ (-2 : ℤ) : Fˣ) : F) = 1 := by
        simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hDval, one_zpow]
      have hargs : τc v * ρ = θc v * bc.gen d ^ (-2 : ℤ) := by
        simp [θc, zpow_neg, mul_assoc]
      have hmul1 := (a2_bridge_SYMBOL D S).chi_mul v hvS
        (τc v : F) (ρ : F) hτval.le hρvalC.le
      have hmul2 := (a2_bridge_SYMBOL D S).chi_mul v hvS
        (θc v : F) ((bc.gen d ^ (-2 : ℤ) : Fˣ) : F) hθval.le hDnegVal.le
      have hDchar := reflectionAux_rf_chi_argument_zpow (D := D) (S := S) v hvS
        (bc.gen d) hDval (-2 : ℤ)
      have hchar : chi D v (τc v : F) * chi D v (ρ : F) =
          chi D v (θc v : F) * chi D v (bc.gen d : F) ^ (-2 : ℤ) := by
        calc
          _ = chi D v ((τc v * ρ : Fˣ) : F) := by
            simpa only [Units.val_mul] using hmul1.symm
          _ = chi D v ((θc v * bc.gen d ^ (-2 : ℤ) : Fˣ) : F) := by rw [hargs]
          _ = chi D v (θc v : F) *
              chi D v ((bc.gen d ^ (-2 : ℤ) : Fˣ) : F) := by
            simpa only [Units.val_mul] using hmul2
          _ = _ := by rw [hDchar]
      have hnegSquare : (chi D v (bc.gen d : F) ^ (-2 : ℤ)) ^ (2 : ℕ) =
          chi D v (bc.gen d : F) ^ (-4 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul]
        norm_num
      have hsq := congrArg (fun z : ℂ => z ^ (2 : ℕ)) hchar
      simp only [mul_pow, hnegSquare] at hsq
      simpa using hsq
    have hgammaC : gamma D S A 2 c.1 (cgen R c) =
        ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
          gamma D S A 2 v.asIdeal (primeGen R v : F) * chi D v (τc v : F) ^ (2 : ℤ) := by
      simpa only [τc, cgen, Units.val_div_eq_div_val] using reflectionAux_rf_gamma_sqf_factorization R c
    have hgammaPhase :
        gamma D S A 2 c.1 (cgen R c) *
          (∏ v ∈ R.exterior.support (R.exterior.ofSqf c), chi D v (ρ : F) ^ (2 : ℤ)) =
        (∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
          gamma D S A 2 v.asIdeal (primeGen R v : F) * chi D v (θc v : F) ^ (2 : ℕ)) *
          (∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            chi D v (bc.gen d : F) ^ (-4 : ℤ)) := by
      rw [hgammaC, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hvC
      calc
        _ = gamma D S A 2 v.asIdeal (primeGen R v : F) *
            (chi D v (τc v : F) ^ (2 : ℤ) * chi D v (ρ : F) ^ (2 : ℤ)) := by ring
        _ = _ := by rw [hχcPhase v hvC]; ring
    have hgammaQ :
        gamma D S A 2 c.1 (bc.gen (R.exterior.ofSqf c) : F) *
          (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) *
          (∏ v ∈ R.exterior.support (R.exterior.ofSqf c), chi D v (ρ : F) ^ (2 : ℤ)) =
        (∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
          gamma D S A 2 v.asIdeal (primeGen R v : F) * chi D v (θc v : F) ^ (2 : ℕ)) *
          (∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            chi D v (bc.gen d : F) ^ (-4 : ℤ)) *
          (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) := by
      calc
        _ = (gamma D S A 2 c.1 (cgen R c) *
            (∏ v ∈ R.exterior.support (R.exterior.ofSqf c), chi D v (ρ : F) ^ (2 : ℤ))) *
            (qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1 : ℝ) := by unfold cgen; ring
        _ = _ := by rw [hgammaPhase]
    have hOmegaEq : frozenOmega R υ t =
        inactiveScalar R h t.f * (Lvalue R υ (S.diagU (bc.gen t.a)))⁻¹ *
          Lvalue R υ (S.diagU (bc.gen t.n)) ^ (-3 : ℤ) *
          Lvalue R υ (S.diagU (bc.gen t.f)) ^ (2 : ℕ) *
          (∏ v ∈ R.exterior.support t.f,
            localR R v (frozenJ t v) (idealExp v t.a.1) 1 *
              chi D v (θf v : F) ^ frozenB t v) := by
      simp only [frozenOmega, θf, Units.val_mul, Units.val_div_eq_div_val,
        Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    have hRhoEq : frozenRho R υ t sd d =
        Lvalue R υ (S.diagU (bc.gen d)) ^ (2 : ℕ) *
          (∏ v ∈ R.exterior.support d, localOmega R v * chi D v (θd v : F)) *
          (∏ v ∈ R.exterior.support t.f, chi D v (bc.gen d : F) ^ (-2 * frozenB t v)) := by
      rw [frozenRho, if_pos ⟨hd, hdh, hsd⟩]
      simp only [θd, Units.val_mul, Units.val_div_eq_div_val,
        Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    have hLambdaEq : frozenLambda R υ t sc c =
        (Lvalue R υ (S.diagU (bc.gen (R.exterior.ofSqf c))))⁻¹ *
          (∏ v ∈ R.exterior.support t.f, chi D v (cgen R c) ^ frozenB t v) *
          (∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
            gamma D S A 2 v.asIdeal (primeGen R v : F) * chi D v (θc v : F) ^ (2 : ℕ)) := by
      rw [frozenLambda, if_pos ⟨hcf, hsc⟩]
      congr 1
      apply Finset.prod_congr rfl
      intro v hvC
      rw [hθcDef v]
      simp only [τc, cgen, Units.val_mul, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val]
    have hLnatEq :
        (Lvalue R υ (S.diagU (frozenFrequency R t d c)))⁻¹ =
          (Lvalue R υ (S.diagU (bc.gen t.a)))⁻¹ *
            Lvalue R υ (S.diagU (bc.gen t.n)) ^ (-3 : ℤ) *
            Lvalue R υ (S.diagU (bc.gen t.f)) ^ (2 : ℕ) *
            Lvalue R υ (S.diagU (bc.gen d)) ^ (2 : ℕ) *
            (Lvalue R υ (S.diagU (bc.gen (R.exterior.ofSqf c))))⁻¹ := by
      simpa using hLcomplexEq
    have hPair := reflectionAux_rf_sqf_pairing_product R d c hd hdc
    rw [hgroupBase, hLnatEq, hgammaQ, hOmegaEq, hRhoEq, hLambdaEq, ← hPair]
    simp only [Finset.prod_mul_distrib, cgen]
    ring

end Reflection

end ArtinPrimitiveRoots.A2
