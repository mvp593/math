import ArtinPrimitiveRoots.A2.Reflection.MissingPart055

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
theorem reflectionAux_rf_pairing_active_coefficient_frozen
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (t : FrozenIndex R r.h) (c : S.SqfExtIdeal)
    (hcf : IsCoprime c.1 t.f.1) :
    reflectionAux_rf_pairing_active_coefficient R r t.f (frozenFrequency R t r.d c) =
      groupedExterior R t r.d (frozenFrequency R t r.d c) := by
  classical
  let ν : Fˣ := frozenFrequency R t r.d c
  have hrow := reflectionAux_rf_pairing_row_support R r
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
  have hOrdPow (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (n : ℕ) :
      ordv v (x ^ n) = (n : ℤ) * ordv v x := by
    simpa only [zpow_natCast] using reflectionAux_rf_ordv_zpow v x (n : ℤ)
  have horder (v : FinPlace F) (hvf : v ∈ R.exterior.support t.f) :
      ordv v (toLoc v ν) = (idealExp v t.a.1 : ℤ) - 2 := by
    have hv := R.exterior.support_exterior t.f v hvf
    have hvh := t.active.2.1 v hvf
    have hnotD : v ∉ R.exterior.support r.d := by
      intro hvd
      exact Finset.disjoint_left.mp hrow.2.1 hvd hvh
    have hnotC : v ∉ R.exterior.support (R.exterior.ofSqf c) := by
      intro hvc
      apply reflectionAux_rf_no_common_prime v c.1 t.f.1 hcf
      · simpa only [R.exterior.ofSqf_val] using
          (R.exterior.mem_support (R.exterior.ofSqf c) v).mp hvc
      · exact (R.exterior.mem_support t.f v).mp hvf
    have hnotN : v ∉ R.exterior.support t.n := by
      intro hvn
      exact reflectionAux_rf_no_common_prime v t.n.1 t.f.1 t.coprime
        ((R.exterior.mem_support t.n v).mp hvn)
        ((R.exterior.mem_support t.f v).mp hvf)
    have heps : ordv v (toLoc v (R.sheets.eps t.u : Fˣ)) = 0 := by
      have hglobal : HeightOneSpectrum.valuation F v
          ((R.sheets.eps t.u : Fˣ) : F) = 1 :=
        Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
          (R.sheets.eps t.u) hv
      have hloc : Valued.v (toLoc v (R.sheets.eps t.u : Fˣ) : v.adicCompletion F) = 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F)
          ((R.sheets.eps t.u : Fˣ) : F)) = 1
        simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hglobal
      rw [reflectionAux_rf_ordv_local_log, hloc]
      simp
    have hgen (I : S.ExtIdeal) :
        ordv v (toLoc v (bc.gen I)) = (idealExp v I.1 : ℤ) :=
      reflectionAux_rf_ordv_toLoc_ofGen v hv I (bc.gen I) (bc.gen_spec I).1
    have hc := reflectionAux_rf_idealExp_zero_of_not_support R v (R.exterior.ofSqf c) hnotC
    have hn := reflectionAux_rf_idealExp_zero_of_not_support R v t.n hnotN
    have hd := reflectionAux_rf_idealExp_zero_of_not_support R v r.d hnotD
    have hf := reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v t.f t.active.1 hvf
    dsimp only [ν, frozenFrequency]
    rw [map_div, map_mul, map_mul, map_mul, map_pow, map_pow, map_mul,
      hOrdDiv, reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, reflectionAux_rf_ordv_mul, hOrdPow, hOrdPow,
      reflectionAux_rf_ordv_mul, heps, hgen t.a, hgen (R.exterior.ofSqf c), hgen t.n,
      hgen r.d, hgen t.f, hc, hn, hd, hf]
    norm_num
  have hprod :
      (∏ v ∈ R.exterior.support t.f,
        localR R v (digitExponent r v) (ordv v (toLoc v ν) + 2)
          (toLoc v ν * toLoc v (primeGen R v) ^ (-ordv v (toLoc v ν)))) =
      ∏ v ∈ R.exterior.support t.f,
        localR R v (frozenJ t v) (idealExp v t.a.1)
          (toLoc v ν * toLoc v (primeGen R v) ^ (2 - (idealExp v t.a.1 : ℤ))) := by
    apply Finset.prod_congr rfl
    intro v hvf
    have hj : digitExponent r v = frozenJ t v := by
      apply Fin.ext
      exact hrow.2.2.2 v (t.active.2.1 v hvf)
    rw [hj, horder v hvf]
    have he : (idealExp v t.a.1 : ℤ) - 2 + 2 = (idealExp v t.a.1 : ℤ) := by ring
    have ht : -((idealExp v t.a.1 : ℤ) - 2) = 2 - (idealExp v t.a.1 : ℤ) := by ring
    rw [he, ht]
  unfold reflectionAux_rf_pairing_active_coefficient groupedExterior
  rw [hprod]

theorem reflectionAux_rf_pairing_frequency_indices
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (f : S.ExtIdeal) (hf : activeFactor R r.h f) (ν : Fˣ)
    (hν : reflectionAux_rf_pairing_active_coefficient R r f ν ≠ 0) :
    ∃! p : {t : FrozenIndex R r.h // t.f = f} × S.SqfExtIdeal × Gamma S,
      IsCoprime (p.2.1.1 * p.1.1.n.1) (r.d.1 * f.1) ∧
        ν = (p.2.2.1 : Fˣ) * frozenFrequency R p.1.1 r.d p.2.1 := by
  classical
  have hmulDiv (g ε a c n d f : Fˣ) :
      g * (ε * a * c * n ^ 3 / (d * f) ^ 2) =
        g * ε * a * c * n ^ 3 / (d * f) ^ 2 := by
    rw [← mul_div_assoc]
    congr 1
    ac_rfl
  obtain ⟨acn, hacn, hacnUnique⟩ := rf_active_support_frequencies R r f hf ν hν
  let t0 : FrozenIndex R r.h :=
    { f := f
      a := acn.1
      n := acn.2.2
      u := 1
      active := hf
      numerator := hacn.1
      coprime := hacn.2.1.of_mul_left_right.of_mul_right_right }
  obtain ⟨ug, hug, hugUnique⟩ :=
    reflectionAux_rf_pairing_unit_orbit R r.h t0 r.d acn.2.1 ν hacn.2.2
  let t : FrozenIndex R r.h := { t0 with u := ug.1 }
  refine ⟨(⟨t, rfl⟩, acn.2.1, ug.2), ⟨hacn.2.1, ?_⟩, ?_⟩
  · calc
      ν = (ug.2.1 : Fˣ) * (R.sheets.eps ug.1 : Fˣ) * bc.gen acn.1 *
          bc.gen (R.exterior.ofSqf acn.2.1) * bc.gen acn.2.2 ^ 3 /
            (bc.gen r.d * bc.gen f) ^ 2 := hug
      _ = (ug.2.1 : Fˣ) * frozenFrequency R t r.d acn.2.1 := by
        dsimp [frozenFrequency, t, t0]
        exact (hmulDiv (ug.2.1 : Fˣ) (R.sheets.eps ug.1 : Fˣ)
          (bc.gen acn.1) (bc.gen (R.exterior.ofSqf acn.2.1))
          (bc.gen acn.2.2) (bc.gen r.d) (bc.gen f)).symm
  · intro p' hp'
    rcases p' with ⟨⟨t', ht'f⟩, c', γ'⟩
    rcases hp' with ⟨hcp', hfreq'⟩
    have hdecomp' : ∃ ε : S.US,
        ν = (ε : Fˣ) * bc.gen t'.a * bc.gen (R.exterior.ofSqf c') *
          bc.gen t'.n ^ 3 / (bc.gen r.d * bc.gen f) ^ 2 := by
      refine ⟨γ'.1 * R.sheets.eps t'.u, ?_⟩
      rw [hfreq']
      dsimp [frozenFrequency]
      rw [ht'f]
      change (γ'.1 : Fˣ) *
        ((R.sheets.eps t'.u : Fˣ) * bc.gen t'.a * bc.gen (R.exterior.ofSqf c') *
          bc.gen t'.n ^ 3 / (bc.gen r.d * bc.gen f) ^ 2) =
        ((γ'.1 : Fˣ) * (R.sheets.eps t'.u : Fˣ)) * bc.gen t'.a *
          bc.gen (R.exterior.ofSqf c') * bc.gen t'.n ^ 3 /
            (bc.gen r.d * bc.gen f) ^ 2
      exact hmulDiv (γ'.1 : Fˣ) (R.sheets.eps t'.u : Fˣ)
        (bc.gen t'.a) (bc.gen (R.exterior.ofSqf c')) (bc.gen t'.n)
        (bc.gen r.d) (bc.gen f)
    have hnum' : activeNumerator R f t'.a := by
      simpa only [ht'f] using t'.numerator
    have hacn' : (t'.a, c', t'.n) = acn :=
      hacnUnique (t'.a, c', t'.n) ⟨hnum', hcp', hdecomp'⟩
    have ha' : t'.a = acn.1 := congrArg Prod.fst hacn'
    have hc' : c' = acn.2.1 := congrArg (fun q => q.2.1) hacn'
    have hn' : t'.n = acn.2.2 := congrArg (fun q => q.2.2) hacn'
    have hug' :
        ν = (γ'.1 : Fˣ) * (R.sheets.eps t'.u : Fˣ) * bc.gen t0.a *
          bc.gen (R.exterior.ofSqf acn.2.1) * bc.gen t0.n ^ 3 /
            (bc.gen r.d * bc.gen t0.f) ^ 2 := by
      rw [hfreq']
      dsimp [frozenFrequency, t0]
      rw [ha', hc', hn', ht'f]
      exact hmulDiv (γ'.1 : Fˣ) (R.sheets.eps t'.u : Fˣ)
        (bc.gen acn.1) (bc.gen (R.exterior.ofSqf acn.2.1))
        (bc.gen acn.2.2) (bc.gen r.d) (bc.gen f)
    have huγ' : (t'.u, γ') = ug := hugUnique (t'.u, γ') hug'
    have hu' : t'.u = ug.1 := congrArg Prod.fst huγ'
    have hγ' : γ' = ug.2 := congrArg Prod.snd huγ'
    have ht' : t' = t := by
      have hExt (x y : FrozenIndex R r.h)
          (hfx : x.f = y.f) (hax : x.a = y.a) (hnx : x.n = y.n) (hux : x.u = y.u) :
          x = y := by
        cases x
        cases y
        cases hfx
        cases hax
        cases hnx
        cases hux
        rfl
      exact hExt t' t ht'f ha' hn' hu'
    apply Prod.ext
    · exact Subtype.ext ht'
    · exact Prod.ext hc' hγ'


end Reflection

end ArtinPrimitiveRoots.A2
