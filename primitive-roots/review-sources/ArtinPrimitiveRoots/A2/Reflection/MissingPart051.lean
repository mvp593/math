import ArtinPrimitiveRoots.A2.Reflection.MissingPart046
import ArtinPrimitiveRoots.A2.Reflection.MissingPart050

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
theorem reflectionAux_rf_pairing_activeFactor_finite
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (h : S.ExtIdeal) :
    Set.Finite {f : S.ExtIdeal | activeFactor R h f} := by
  classical
  have hfactor (f : S.ExtIdeal) (hf : activeFactor R h f) :
      f.1 = ∏ v ∈ R.exterior.support f, v.asIdeal := by
    let c : S.SqfExtIdeal := ⟨f.1, f.property, hf.1⟩
    have hof : R.exterior.ofSqf c = f :=
      Subtype.ext (R.exterior.ofSqf_val c)
    simpa only [hof] using reflectionAux_rf_sqfIdeal_factorization R c
  have hmap : Set.MapsTo R.exterior.support {f : S.ExtIdeal | activeFactor R h f}
      (↑(R.exterior.support h).powerset : Set (Finset (FinPlace F))) := by
    intro f hf
    exact Finset.mem_powerset.mpr hf.2.1
  have hinj : Set.InjOn R.exterior.support {f : S.ExtIdeal | activeFactor R h f} := by
    intro f hf g hg hs
    apply Subtype.ext
    rw [hfactor f hf, hfactor g hg, hs]
  exact Set.Finite.of_injOn hmap hinj (R.exterior.support h).powerset.finite_toSet

theorem reflectionAux_rf_pairing_profile_inverse_bound
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u κ x, 0 < x →
      ‖profilePhi R u κ x‖ ≤ C * x ^ (-1 : ℝ) := by
  obtain ⟨α, hα, hDecay⟩ := (rf_profile_bound R).2.1
  obtain ⟨C, hC, hBound⟩ := hDecay 1 (by norm_num) 0
  refine ⟨C, hC, ?_⟩
  intro u κ x hx
  have hzero : Theta.normDerivR 0 (profilePhi R u κ) x = profilePhi R u κ x := by
    simp only [Theta.normDerivR, iteratedDeriv_zero, Real.exp_log hx]
  calc
    ‖profilePhi R u κ x‖ ≤ C * min (x ^ α) (x ^ (-1 : ℝ)) := by
      simpa only [hzero] using hBound u κ x hx
    _ ≤ C * x ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le

theorem reflectionAux_rf_pairing_reflectedTerm_majorant
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) :
    ∃ C : ℝ, 0 < C ∧ ∀ υ h (t : FrozenIndex R h) sd sc d c Z, 0 < Z →
      ‖reflectedTerm R υ h d Z (t, sd, sc, c)‖ ≤
        C * (qI d.1 ^ 2 * qI t.f.1 ^ 2 / Z) *
          reflectedDirichletTerm R t.f 1 (⟨t.a, t.numerator⟩, c, t.n) := by
  obtain ⟨C, hC, hProfile⟩ := reflectionAux_rf_pairing_profile_inverse_bound R
  refine ⟨C, hC, ?_⟩
  intro υ h t sd sc d c Z hZ
  have hpos (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < qI I := by
    unfold qI
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have ha := hpos t.a.1 t.a.property.1
  have hc := hpos c.1 c.property.1.1
  have hn := hpos t.n.1 t.n.property.1
  have hd := hpos d.1 d.property.1
  have hf := hpos t.f.1 t.f.property.1
  let w0 : ℝ := qI c.1 ^ (-(1 / 2 : ℝ)) / qI t.n.1
  let X : ℝ := Z * qI t.a.1 * qI c.1 * qI t.n.1 ^ 3 /
    (qI d.1 ^ 2 * qI t.f.1 ^ 2)
  let Q : ℝ := qI t.a.1 * qI c.1 * qI t.n.1 ^ 3
  let scale : ℝ := qI d.1 ^ 2 * qI t.f.1 ^ 2 / Z
  let coeff : ℂ := frozenOmega R υ t * frozenRho R υ t sd d *
    frozenLambda R υ t sc c * (w0 : ℂ) * chiIdealPow D d.1 (cgen R c) 3
  have hw0 : 0 ≤ w0 := div_nonneg (Real.rpow_nonneg hc.le _) hn.le
  have hX : 0 < X := div_pos
    (mul_pos (mul_pos (mul_pos hZ ha) hc) (pow_pos hn 3))
    (mul_pos (pow_pos hd 2) (pow_pos hf 2))
  have hβ : 0 ≤ betaIdeal R t.f t.a := reflectionAux_rf_betaIdeal_nonneg R t.f t.a
  have hcoeff : ‖coeff‖ ≤ betaIdeal R t.f t.a * w0 := by
    have hb := (rf_exterior_factorization R).1 υ h t
    have hχ := (a2_bridge_SYMBOL D S).ideal_norm_le d.1 (cgen R c) 3
    calc
      ‖coeff‖ = ‖frozenOmega R υ t‖ * ‖frozenRho R υ t sd d‖ *
          ‖frozenLambda R υ t sc c‖ * w0 * ‖chiIdealPow D d.1 (cgen R c) 3‖ := by
        simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      _ ≤ betaIdeal R t.f t.a * 1 * 1 * w0 * 1 := by
        gcongr
        · exact hb.1
        · exact hb.2.1 sd d
        · exact hb.2.2 sc c
      _ = betaIdeal R t.f t.a * w0 := by ring
  have hpower : X ^ (-1 : ℝ) = scale * Q ^ (-1 : ℝ) := by
    dsimp only [X, scale, Q]
    simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  calc
    ‖reflectedTerm R υ h d Z (t, sd, sc, c)‖ =
        ‖coeff‖ * ‖profilePhi R υ (kappaSix R t sd sc) X‖ := by
      change ‖coeff * profilePhi R υ (kappaSix R t sd sc) X‖ = _
      exact norm_mul _ _
    _ ≤ ‖coeff‖ * (C * X ^ (-1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hProfile υ (kappaSix R t sd sc) X hX) (norm_nonneg _)
    _ ≤ (betaIdeal R t.f t.a * w0) * (C * X ^ (-1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hC.le (Real.rpow_nonneg hX.le _))
    _ = C * (qI d.1 ^ 2 * qI t.f.1 ^ 2 / Z) *
        reflectedDirichletTerm R t.f 1 (⟨t.a, t.numerator⟩, c, t.n) := by
      rw [hpower]
      dsimp only [reflectedDirichletTerm, w0, scale, Q]
      ring

theorem reflectionAux_rf_reflected_row_summable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun p => ‖reflectedTerm R (rowClass R r) r.h r.d Z p‖) := by
  classical
  obtain ⟨C, hC, hTerm⟩ := reflectionAux_rf_pairing_reflectedTerm_majorant R
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  letI : Fintype S.V := R.sheets.classFinite
  let AF := {f : S.ExtIdeal // activeFactor R r.h f}
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  let J (f : AF) := (UnitSix S × Bd.B × Bd.B) ×
    ({a : S.ExtIdeal // activeNumerator R f.1 a} × S.SqfExtIdeal × S.ExtIdeal)
  let I := Σ f : AF, J f
  let e : (FrozenIndex R r.h × Bd.B × Bd.B × S.SqfExtIdeal) → I := fun p =>
    ⟨⟨p.1.f, p.1.active⟩,
      ((p.1.u, p.2.1, p.2.2.1), (⟨p.1.a, p.1.numerator⟩, p.2.2.2, p.1.n))⟩
  let M : I → ℝ := fun p =>
    C * (qI r.d.1 ^ 2 * qI p.1.1.1 ^ 2 / Z) *
      reflectedDirichletTerm R p.1.1 1 p.2.2
  have he : Function.Injective e := by
    intro p q hpq
    have hf : p.1.f = q.1.f := congrArg (fun z : I => z.1.1) hpq
    have ha : p.1.a = q.1.a := congrArg (fun z : I => z.2.2.1.1) hpq
    have hn : p.1.n = q.1.n := congrArg (fun z : I => z.2.2.2.2) hpq
    have hu : p.1.u = q.1.u := congrArg (fun z : I => z.2.1.1) hpq
    have hsd : p.2.1 = q.2.1 := congrArg (fun z : I => z.2.1.2.1) hpq
    have hsc : p.2.2.1 = q.2.2.1 := congrArg (fun z : I => z.2.1.2.2) hpq
    have hc : p.2.2.2 = q.2.2.2 := congrArg (fun z : I => z.2.2.2.1) hpq
    rcases p with ⟨⟨pf, pa, pn, pu, pactive, pnum, pcop⟩, psd, psc, pc⟩
    rcases q with ⟨⟨qf, qa, qn, qu, qactive, qnum, qcop⟩, qsd, qsc, qc⟩
    dsimp only at hf ha hn hu hsd hsc hc
    cases hf
    cases ha
    cases hn
    cases hu
    cases hsd
    cases hsc
    cases hc
    rfl
  have hq (I : Ideal (𝓞 F)) : 0 ≤ qI I := by
    unfold qI
    exact Nat.cast_nonneg _
  have hw (f : S.ExtIdeal)
      (p : {a : S.ExtIdeal // activeNumerator R f a} × S.SqfExtIdeal × S.ExtIdeal) :
      0 ≤ reflectedDirichletTerm R f 1 p := by
    unfold reflectedDirichletTerm
    exact mul_nonneg
      (div_nonneg
        (mul_nonneg (reflectionAux_rf_betaIdeal_nonneg R f p.1) (Real.rpow_nonneg (hq p.2.1.1) _))
        (hq p.2.2.1))
      (Real.rpow_nonneg
        (mul_nonneg (mul_nonneg (hq p.1.1.1) (hq p.2.1.1))
          (pow_nonneg (hq p.2.2.1) 3)) _)
  have hMnonneg (p : I) : 0 ≤ M p :=
    mul_nonneg
      (mul_nonneg hC.le
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hZ.le))
      (hw p.1.1 p.2.2)
  have hfiber (f : AF) : Summable (fun q : J f => M ⟨f, q⟩) := by
    apply (summable_prod_of_nonneg (fun q : J f => hMnonneg ⟨f, q⟩)).2
    refine ⟨?_, Summable.of_finite⟩
    intro k
    exact (reflectionAux_rf_reflected_dirichlet_mass R f.1 1 (by norm_num)).1.mul_left
      (C * (qI r.d.1 ^ 2 * qI f.1.1 ^ 2 / Z))
  have hM : Summable M :=
    (summable_sigma_of_nonneg hMnonneg).2 ⟨hfiber, Summable.of_finite⟩
  apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) ?_ (hM.comp_injective he)
  intro p
  exact hTerm (rowClass R r) r.h p.1 p.2.1 p.2.2.1 r.d p.2.2.2 Z hZ

theorem reflectionAux_rf_pairing_unit_orbit
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (h : S.ExtIdeal) (t : FrozenIndex R h) (d : S.ExtIdeal)
    (c : S.SqfExtIdeal) (ν : Fˣ)
    (hdecomp : ∃ ε : S.US,
      ν = (ε : Fˣ) * bc.gen t.a * bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3 /
        (bc.gen d * bc.gen t.f) ^ 2) :
    ∃! ug : UnitSix S × Gamma S,
      ν = (ug.2.1 : Fˣ) * (R.sheets.eps ug.1 : Fˣ) *
        bc.gen t.a * bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3 /
          (bc.gen d * bc.gen t.f) ^ 2 := by
  rcases hdecomp with ⟨ε, hν⟩
  let u : UnitSix S := unitSixClass S ε
  have hepsClass : unitSixClass S (R.sheets.eps u) = unitSixClass S ε := by
    simpa [u] using R.sheets.eps_class u
  have hclass : unitSixClass S ε = unitSixClass S (R.sheets.eps u) :=
    hepsClass.symm
  have hmem : ε / R.sheets.eps u ∈ Gamma S :=
    (QuotientGroup.eq_iff_div_mem).mp (by simpa [unitSixClass] using hclass)
  let γ : Gamma S := ⟨ε / R.sheets.eps u, hmem⟩
  have hεUS : ε = γ.1 * R.sheets.eps u := by
    dsimp [γ]
    exact (div_mul_cancel _ _).symm
  have hεF : (ε : Fˣ) = (γ.1 : Fˣ) * (R.sheets.eps u : Fˣ) :=
    congrArg (fun x : S.US => (x : Fˣ)) hεUS
  let tail : Fˣ :=
    (bc.gen t.a * bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3) /
      (bc.gen d * bc.gen t.f) ^ 2
  have hνtail : ν = (ε : Fˣ) * tail := by
    calc
      ν = ((ε : Fˣ) * bc.gen t.a * bc.gen (R.exterior.ofSqf c) *
          bc.gen t.n ^ 3) / (bc.gen d * bc.gen t.f) ^ 2 := hν
      _ = (ε : Fˣ) * tail := by
        dsimp [tail]
        rw [show (ε : Fˣ) * bc.gen t.a * bc.gen (R.exterior.ofSqf c) *
            bc.gen t.n ^ 3 = (ε : Fˣ) *
              (bc.gen t.a * bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3) by group]
        exact mul_div_assoc _ _ _
  refine ⟨(u, γ), ?_, ?_⟩
  · rw [hν]
    rw [hεF]
  · intro ug' hEq
    rcases ug' with ⟨u', γ'⟩
    have hEqTail : ν = ((γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ)) * tail := by
      calc
        ν = ((γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ) * bc.gen t.a *
            bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3) /
            (bc.gen d * bc.gen t.f) ^ 2 := hEq
        _ = ((γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ)) * tail := by
          dsimp [tail]
          rw [show (γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ) * bc.gen t.a *
              bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3 =
                ((γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ)) *
                  (bc.gen t.a * bc.gen (R.exterior.ofSqf c) * bc.gen t.n ^ 3) by group]
          exact mul_div_assoc _ _ _
    have hεeqF : (ε : Fˣ) = (γ'.1 : Fˣ) * (R.sheets.eps u' : Fˣ) :=
      mul_right_cancel (hνtail.symm.trans hEqTail)
    have hεeqUS : ε = γ'.1 * R.sheets.eps u' := by
      exact Subtype.ext hεeqF
    have hratio : ε / R.sheets.eps u' = γ'.1 := by
      rw [hεeqUS]
      simp
    have hclass' : unitSixClass S ε = unitSixClass S (R.sheets.eps u') := by
      apply (QuotientGroup.eq_iff_div_mem).2
      rw [hratio]
      exact γ'.property
    have hu' : u' = u := by
      dsimp [u]
      exact (hclass'.trans (R.sheets.eps_class u')).symm
    have hεeqUS' : ε = γ'.1 * R.sheets.eps u := by
      simpa [hu'] using hεeqUS
    have hγ : γ.1 = γ'.1 := mul_right_cancel (hεUS.symm.trans hεeqUS')
    apply Prod.ext
    · exact hu'
    · apply Subtype.ext
      exact hγ.symm


end Reflection

end ArtinPrimitiveRoots.A2
