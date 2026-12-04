import ArtinPrimitiveRoots.Theta.AssembleExteriorPart011
import ArtinPrimitiveRoots.A2.Reflection.MissingPart017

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
theorem reflectionAux_rf_forward_generator_shift (p : S.SqfExtIdeal × S.ExtIdeal) :
    ∃ γ : Gamma S, Agen R p.1 p.2 =
      (γ.1 : Fˣ) * bc.gen (Aideal R p.1 p.2) := by
  have hA := ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.exterior_cube_generator
    D S H Bd bc R.exterior p.1 p.2
  obtain ⟨ε, hε, hEq⟩ := Bd.allowed_unique (Aideal R p.1 p.2).1
    (Agen R p.1 p.2) (bc.gen (Aideal R p.1 p.2))
    hA (bc.gen_spec (Aideal R p.1 p.2))
  let εu : S.US := ⟨ε, hε⟩
  let γ : Gamma S := ⟨εu ^ 6, MonoidHom.mem_range.mpr ⟨εu, rfl⟩⟩
  refine ⟨γ, ?_⟩
  simpa only [γ, εu, Subgroup.coe_pow] using hEq

theorem reflectionAux_rf_forward_frequency_injective :
    Function.Injective (fun q : (S.SqfExtIdeal × S.ExtIdeal) × Gamma S =>
      (q.2.1 : Fˣ) * Agen R q.1.1 q.1.2) := by
  intro p q hpq
  obtain ⟨δp, hp⟩ := reflectionAux_rf_forward_generator_shift R p.1
  obtain ⟨δq, hq⟩ := reflectionAux_rf_forward_generator_shift R q.1
  have hCanonical :
      ((p.2 * δp).1 : Fˣ) * bc.gen (Aideal R p.1.1 p.1.2) =
        ((q.2 * δq).1 : Fˣ) * bc.gen (Aideal R q.1.1 q.1.2) := by
    simpa only [Subgroup.coe_mul, mul_assoc, ← hp, ← hq] using hpq
  have hIndex := ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.generator_orbit_injective
    D S H Bd bc
    (show (fun a : S.ExtIdeal × Gamma S => (a.2.1 : Fˣ) * bc.gen a.1)
      (Aideal R p.1.1 p.1.2, p.2 * δp) =
      (fun a : S.ExtIdeal × Gamma S => (a.2.1 : Fˣ) * bc.gen a.1)
      (Aideal R q.1.1 q.1.2, q.2 * δq) from hCanonical)
  have hCube : p.1.1.1 * p.1.2.1 ^ (3 : ℕ) =
      q.1.1.1 * q.1.2.1 ^ (3 : ℕ) := by
    have hIdeal := congrArg (fun a : S.ExtIdeal × Gamma S => a.1.1) hIndex
    simpa only [Aideal, R.exterior.mul_val, R.exterior.ofSqf_val,
      R.exterior.pow_val] using hIdeal
  have hPair : p.1 = q.1 :=
    ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.squarefree_cube_injective S hCube
  have hGamma : p.2 = q.2 := by
    apply Subtype.ext
    apply Subtype.ext
    apply mul_right_cancel (b := Agen R q.1.1 q.1.2)
    simpa only [hPair] using hpq
  exact Prod.ext hPair hGamma

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_term_factor (r : ReflectionRow S) (ν : Fˣ)
    (y : S.FSˣ) (hνR : (ν : F) ∈ S.R)
    (hFinite : (Function.mulSupport fun v : {v : FinPlace F // v ∉ S.Sf} =>
      R.T.Wv v.1 (R.C.a v.1 (toLoc v.1 ν))).Finite) :
    forwardTerm R r ν y =
      (∏ v ∈ R.exterior.support r.ideal,
        chiPow D v (ν : F) (digitExponent r v).1) *
      (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
        R.T.Wv v.1 (R.C.a v.1 (toLoc v.1 ν))) *
      (bCut (Bd := Bd) y * unrotated R (rowClass R r) (S.diagU ν * y)) := by
  classical
  let T0 := R.exterior.support r.ideal
  let V := {v : FinPlace F // v ∈ T0}
  letI : ∀ v : V, Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  let w : FinPlace F → ℂ := fun v => R.T.Wv v (R.C.a v (toLoc v ν))
  let s : Set (FinPlace F) := {v | v ∉ S.Sf}
  have hFin : (s ∩ Function.mulSupport w).Finite := by
    apply (hFinite.image (fun v : {v : FinPlace F // v ∉ S.Sf} => v.1)).subset
    intro v hv
    exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
  have hT0 : (T0 : Set (FinPlace F)) ⊆ s :=
    fun v hv => R.exterior.support_exterior r.ideal v hv
  have hSplit :
      (∏ v ∈ T0, w v) * (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), w v) =
        ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf}, w v.1 := by
    have h := finprod_mem_mul_sdiff' (f := w) hT0 hFin
    rw [finprod_mem_coe_finset] at h
    simpa only [s, Set.mem_setOf_eq, Set.mem_sdiff, Finset.mem_coe,
      ← finprod_subtype_eq_finprod_cond] using h
  let phase : Digits R r → ℂ := fun d =>
    ∏ v : V, A.ψ v.1 (algebraMap F _
      ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))
  let WS := R.T.WS (R.chars.L (rowClass R r))
    (R.C.aS (S.diagU ν) * R.C.aS y)
  let head := ∏ v ∈ T0, w v
  let tail := ∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), w v
  have hFactor (d : Digits R r) :
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * digitPoint R r y d) = WS * phase d * head * tail := by
    let x : (v : V) → v.1.adicCompletion F := fun v => algebraMap F _
      (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))
    have hPhase : (∏ v : V, A.ψ v.1 (x v * (toLoc v.1 ν : v.1.adicCompletion F))) =
        phase d := by
      apply Finset.prod_congr rfl
      intro v hv
      congr 1
      change algebraMap F (v.1.adicCompletion F)
        (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)) *
        algebraMap F (v.1.adicCompletion F) (ν : F) =
        algebraMap F (v.1.adicCompletion F)
          ((ν : F) * algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))
      rw [← map_mul]
      congr 1
      ring
    have h := ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.finite_digit_factorization
      R.T (R.chars.L (rowClass R r)) (R.mem_family (rowClass R r)) T0
      (fun v hv => R.exterior.support_exterior r.ideal v hv) ν y x
    rw [hPhase] at h
    exact h
  have hSum :
      (∑ᶠ d : Digits R r, digitAlpha R r d * R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * digitPoint R r y d)) =
        WS * (∑ᶠ d : Digits R r, digitAlpha R r d * phase d) * head * tail := by
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hFactor]
    ring
  have hDigit : (∑ᶠ d : Digits R r, digitAlpha R r d * phase d) =
      ∏ v ∈ T0, chiPow D v (ν : F) (digitExponent r v).1 :=
    (rf_forward_frequencies R).2.1 r ν hνR
  have hWS : WS = sCocycle (D := D) (H := H) (S.diagU ν) y *
      unrotated R (rowClass R r) (S.diagU ν * y) := by
    dsimp only [WS]
    rw [R.C.aS_mul, R.T.WS_genuine (R.chars.L (rowClass R r))
      (R.mem_family (rowClass R r))]
    simp [sCocycle, unrotated, muThree, map_pow]
  have hWeighted : bCut (Bd := Bd) y * WS =
      bCut (Bd := Bd) y * unrotated R (rowClass R r) (S.diagU ν * y) := by
    rw [hWS]
    by_cases hz : bCut (Bd := Bd) y *
        unrotated R (rowClass R r) (S.diagU ν * y) = 0
    · rw [mul_left_comm, hz, mul_zero]
    · rw [(rf_forward_frequencies R).2.2 (rowClass R r) ν y hz, one_mul]
  unfold forwardTerm
  rw [hSum, hDigit]
  calc
    _ = (∏ v ∈ T0, chiPow D v (ν : F) (digitExponent r v).1) *
        (head * tail) * (bCut (Bd := Bd) y * WS) := by ring
    _ = _ := by
      rw [hWeighted]
      exact congrArg
        (fun a : ℂ => (∏ v ∈ T0, chiPow D v (ν : F) (digitExponent r v).1) * a *
          (bCut (Bd := Bd) y * unrotated R (rowClass R r) (S.diagU ν * y))) hSplit

set_option maxHeartbeats 1000000 in
theorem reflectionAux_rf_forward_indexed_term (r : ReflectionRow S)
    (p : S.SqfExtIdeal × S.ExtIdeal) (γ : Gamma S) (y : S.FSˣ) :
    forwardTerm R r ((γ.1 : Fˣ) * Agen R p.1 p.2) y =
      (forwardCoeff R r p *
        (Lvalue R (rowClass R r) (S.diagU (Agen R p.1 p.2)))⁻¹) *
      (bCut (Bd := Bd) y * unrotated R (rowClass R r)
        (S.diagU ((γ.1 : Fˣ) * Agen R p.1 p.2) * y)) := by
  classical
  let a := Agen R p.1 p.2
  let ν := (γ.1 : Fˣ) * a
  let I := Aideal R p.1 p.2
  let SB := a2_bridge_SYMBOL D S
  have hA : S.IsGen (a : F) I.1 ∧ Bd.Allowed a :=
    ArtinPrimitiveRoots.Proofs.a2_rffwd_sol.exterior_cube_generator
      D S H Bd bc R.exterior p.1 p.2
  have hGen : S.IsGen (ν : F) I.1 :=
    ArtinPrimitiveRoots.Proofs.A1Generators.isGen_mul_sUnit S γ.1 a hA.1
  have hMem {b : Fˣ} {J : S.ExtIdeal} (hJ : S.IsGen (b : F) J.1) :
      (b : F) ∈ S.R := by
    intro v hv
    have hJ0 : J.1 ≠ 0 := by simpa only [Ideal.zero_eq_bot] using J.property.1
    have hNonneg : 0 ≤ FractionalIdeal.count F v
        (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [FractionalIdeal.count_coe F v hJ0]
      positivity
    have hCount := hJ.2.2 v hv
    rw [reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation v (b : F) b.ne_zero] at hCount
    have hLog : WithZero.log (HeightOneSpectrum.valuation F v (b : F)) ≤ 0 := by
      linarith
    by_contra hnot
    have hvalne : HeightOneSpectrum.valuation F v (b : F) ≠ 0 :=
      (v.valuation F).ne_zero_iff.mpr b.ne_zero
    have hgt := (WithZero.log_lt_log (x := (1 : WithZero (Multiplicative ℤ)))
      one_ne_zero hvalne).2 (lt_of_not_ge hnot)
    have hpos : 0 < WithZero.log (HeightOneSpectrum.valuation F v (b : F)) := by
      simpa only [WithZero.log_one] using hgt
    linarith
  have hνR : (ν : F) ∈ S.R := hMem hGen
  have haR : (a : F) ∈ S.R := hMem hA.1
  have hAllowed : Bd.Allowed ν := by
    obtain ⟨ε, hε⟩ := MonoidHom.mem_range.mp γ.2
    have hpow : S.diagU (γ.1 : Fˣ) = S.diagU (ε : Fˣ) ^ 6 := by
      change ε ^ 6 = γ.1 at hε
      have hε' : (γ.1 : Fˣ) = ((ε ^ 6 : S.US) : Fˣ) :=
        congrArg (fun z : S.US => (z : Fˣ)) hε.symm
      rw [hε']
      exact map_pow S.diagU (ε : Fˣ) 6
    have hdiag : cls (S.diagU (γ.1 : Fˣ)) = 1 := by
      change (QuotientGroup.mk (S.diagU (γ.1 : Fˣ)) : S.V) = 1
      rw [QuotientGroup.eq_one_iff]
      exact MonoidHom.mem_range.mpr ⟨S.diagU (ε : Fˣ), hpow.symm⟩
    change cls (S.diagU ν) ∈ Bd.B
    dsimp only [ν]
    rw [map_mul]
    change cls (S.diagU (γ.1 : Fˣ)) * cls (S.diagU a) ∈ Bd.B
    rw [hdiag]
    exact Bd.B.mul_mem Bd.B.one_mem hA.2
  have hTable := ArtinPrimitiveRoots.A1.Theta.theta_exterior_coefficient
    R.T Bd I.1 I.property ν ⟨hGen, hAllowed⟩
  have hI : I.1 = p.1.1 * p.2.1 ^ (3 : ℕ) := by
    simp only [I, Aideal, R.exterior.mul_val, R.exterior.ofSqf_val, R.exterior.pow_val]
  have hC : S.IsGen (bc.gen (R.exterior.ofSqf p.1) : F) p.1.1 ∧
      Bd.Allowed (bc.gen (R.exterior.ofSqf p.1)) := by
    simpa only [R.exterior.ofSqf_val] using bc.gen_spec (R.exterior.ofSqf p.1)
  have hExterior := hTable.2.1 p.1.1 p.2.1 (bc.gen (R.exterior.ofSqf p.1))
    p.1.property.2 hI hC
  let k : ℂ := gamma D S A 2 p.1.1 (cgen R p.1) *
    (qI p.1.1 ^ (-(1 / 2 : ℝ)) / qI p.2.1 : ℝ)
  have hExt : (∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
      R.T.Wv v.1 (R.C.a v.1 (toLoc v.1 ν))) = k := by
    rw [hExterior]
    simp only [k, cgen, qI, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hMask : (∏ v ∈ R.exterior.support r.ideal,
      chiPow D v (ν : F) (digitExponent r v).1) =
      ∏ v ∈ R.exterior.support r.ideal, chiPow D v (a : F) (digitExponent r v).1 := by
    apply Finset.prod_congr rfl
    intro v hv
    have hvS := R.exterior.support_exterior r.ideal v hv
    have hγval : HeightOneSpectrum.valuation F v ((γ.1 : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) γ.1 hvS
    have hγres : residue v ((γ.1 : Fˣ) : F) ≠ 0 :=
      (SB.residue_ne_zero v _ hγval.le).2 hγval
    have hres : residue v (ν : F) = residue v ((γ.1 : Fˣ) : F) * residue v (a : F) := by
      exact SB.residue_mul v _ _ hγval.le (haR v hvS)
    have hzero : residue v (ν : F) = 0 ↔ residue v (a : F) = 0 := by
      rw [hres]
      exact mul_eq_zero_iff_left hγres
    have hchi : chi D v (ν : F) = chi D v (a : F) := by
      rw [show (ν : F) = ((γ.1 : Fˣ) : F) * (a : F) from rfl,
        SB.chi_mul v hvS _ _ hγval.le (haR v hvS), reflectionAux_rf_gamma_chi_one D γ v hvS, one_mul]
    by_cases hz : residue v (a : F) = 0
    · simp only [chiPow, hz, hzero.mpr hz, if_true]
    · have hn : residue v (ν : F) ≠ 0 := mt hzero.mp hz
      simp only [chiPow, hz, hn, if_false, hchi]
  have hL : Lvalue R (rowClass R r) (S.diagU a) ≠ 0 :=
    Units.ne_zero ((R.chars.L (rowClass R r)).L (S.diagU a))
  have hCoeff : forwardCoeff R r p * (Lvalue R (rowClass R r) (S.diagU a))⁻¹ =
      k * ∏ v ∈ R.exterior.support r.ideal, chiPow D v (a : F) (digitExponent r v).1 := by
    calc
      _ = (k * ∏ v ∈ R.exterior.support r.ideal,
          chiPow D v (a : F) (digitExponent r v).1) *
          (Lvalue R (rowClass R r) (S.diagU a) *
            (Lvalue R (rowClass R r) (S.diagU a))⁻¹) := by
        dsimp only [forwardCoeff, k, a]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hL, mul_one]
  change forwardTerm R r ν y =
    (forwardCoeff R r p * (Lvalue R (rowClass R r) (S.diagU a))⁻¹) *
      (bCut (Bd := Bd) y * unrotated R (rowClass R r) (S.diagU ν * y))
  rw [reflectionAux_rf_forward_term_factor R r ν y hνR hTable.1, hMask, hExt, hCoeff]
  ring


end Reflection

end ArtinPrimitiveRoots.A2
