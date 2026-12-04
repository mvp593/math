import ArtinPrimitiveRoots.A2.Reflection.MissingFrequenciesSupport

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
theorem reflectionAux_rf_forward_frequencies_allowed :
  (∀ r ν y, forwardTerm R r ν y ≠ 0 →
    (ν : F) ∈ S.R ∧ Bd.Allowed ν ∧
    ∃ I : S.ExtIdeal, S.IsGen (ν : F) I.1 ∧ ∃ γ : Gamma S, ν = (γ.1 : Fˣ) * bc.gen I) := by
  intro r ν y hForward
  classical
  let T0 := R.exterior.support r.ideal
  have hcut : bCut (Bd := Bd) y ≠ 0 := by
    intro hz
    apply hForward
    simp [forwardTerm, hz]
  have hsumNZ :
      (∑ᶠ d : Digits R r, digitAlpha R r d *
        R.T.W (R.chars.L (rowClass R r))
          (R.C.rat (diagGL ν) * digitPoint R r y d)) ≠ 0 := by
    intro hz
    apply hForward
    simp [forwardTerm, hz]
  letI : ∀ v : {v : FinPlace F // v ∈ T0},
      Fintype (𝓞 F ⧸ v.1.asIdeal) := fun v => bridgeResidueFintype v.1
  letI : Fintype (Digits R r) := inferInstance
  have hsome : ∃ d : Digits R r, digitAlpha R r d *
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * digitPoint R r y d) ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hsumNZ
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_eq_zero fun d hd => hn d
  obtain ⟨d, hdNZ⟩ := hsome
  have hW : R.T.W (R.chars.L (rowClass R r))
      (R.C.rat (diagGL ν) * digitPoint R r y d) ≠ 0 := by
    intro hz
    apply hdNZ
    rw [hz]
    simp
  let hνsupp := finitePlace_mk_hasFiniteMulSupport (x := (ν : F)) (Units.ne_zero ν)
  let V := hνsupp.toFinset
  let wbase : FinPlace F → ℂ := fun v => R.T.Wv v (R.C.a v (toLoc v ν))
  have hvaluation_one (v : FinPlace F) (hvV : v ∉ V) :
      HeightOneSpectrum.valuation F v (ν : F) = 1 := by
    have hnorm : FinitePlace.mk v (ν : F) = 1 := by
      by_contra hne
      apply hvV
      exact hνsupp.mem_toFinset.mpr (by
        simpa only [Function.mem_mulSupport] using hne)
    have hnorm' : ‖FinitePlace.embedding v (ν : F)‖ = 1 := by
      simpa only [FinitePlace.mk_apply] using hnorm
    have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (HeightOneSpectrum.valuation F v (ν : F)) = 1 := by
      apply NNReal.coe_injective
      simpa only [FinitePlace.norm_embedding', NNReal.coe_one] using hnorm'
    have hq : (Ideal.absNorm v.asIdeal : NNReal) ≠ 1 := by
      intro h
      have hn : Ideal.absNorm v.asIdeal = 1 := by exact_mod_cast h
      have hlt := HeightOneSpectrum.one_lt_absNorm v
      omega
    exact (WithZeroMulInt.toNNReal_eq_one_iff _
      (HeightOneSpectrum.absNorm_ne_zero v) hq).mp hnn
  let wbaseExt : FinPlace F → ℂ := fun v => if v ∉ S.Sf then wbase v else 1
  have hwbaseFinite : (Function.mulSupport wbaseExt).Finite := by
    apply V.finite_toSet.subset
    intro v hv
    by_contra hvV
    have hnotone : wbaseExt v ≠ 1 := by
      simpa only [Function.mem_mulSupport] using hv
    by_cases hvS : v ∈ S.Sf
    · exact hnotone (by simp [wbaseExt, hvS])
    · have hwone := reflectionAux_rf_Wv_one_of_valuation_one R v hvS ν (hvaluation_one v hvV)
      exact hnotone (by simp [wbaseExt, hvS, wbase, hwone])
  have htailEq :
      (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbaseExt v) =
        ∏ v ∈ hwbaseFinite.toFinset with v ∉ S.Sf ∧ v ∉ T0, wbaseExt v := by
    simpa using
      (finprod_mem_eq_prod_filter wbaseExt
        {v : FinPlace F | v ∉ S.Sf ∧ v ∉ T0} hwbaseFinite)
  have htailW_eq :
      (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbase v) =
        ∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbaseExt v := by
    apply finprod_mem_congr rfl
    intro v hv
    simp [wbaseExt, hv.1]
  let g : FinPlace F → R.C.G := fun v =>
    if hv : v ∈ T0 then
      R.C.n v (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F)
        (algebraMap (𝓞 F) F (d ⟨v, hv⟩).out / (primeGen R v : F))))
    else 1
  have hg : ∀ v ∈ T0, g v ∈ R.C.Gloc v := by
    intro v hv
    simp [g, hv]
    exact R.C.n_mem v _
  have hT0ext : ∀ v ∈ T0, v ∉ S.Sf :=
    fun v hv => R.exterior.support_exterior r.ideal v hv
  have hmapDigit : T0.attach.toList.map (fun v =>
      R.C.n v.1 (Multiplicative.ofAdd (algebraMap F (v.1.adicCompletion F)
        (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F))))) =
      T0.attach.toList.map (fun v => g v.1) := by
    apply List.map_congr_left
    intro v hv
    simp [g, v.2]
  have hperm0 : (T0.attach.toList.map Subtype.val).Perm T0.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (T0.attach.nodup_toList).map Subtype.val_injective
    · exact T0.nodup_toList
    · ext v
      simp
  have hpermG :
      (T0.attach.toList.map (fun v => g v.1)).Perm (T0.toList.map g) := by
    change List.Perm (List.map (g ∘ Subtype.val) T0.attach.toList) (List.map g T0.toList)
    simpa only [List.map_map] using hperm0.map g
  have hpairNe : (T0.attach.toList).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp T0.attach.nodup_toList
  have hpairG : (T0.attach.toList.map (fun v => g v.1)).Pairwise Commute := by
    exact List.Pairwise.map (fun v : {v // v ∈ T0} => g v.1)
      (by
        intro v w hne
        have hplaces : v.1 ≠ w.1 := by
          intro heq
          apply hne
          exact Subtype.ext heq
        exact R.C.comm_loc v.1 w.1 hplaces (g v.1) (hg v.1 v.2)
          (g w.1) (hg w.1 w.2))
      hpairNe
  have harg : R.C.rat (diagGL ν) * digitPoint R r y d =
      (R.C.rat (diagGL ν) * R.C.aS y) * (T0.toList.map g).prod := by
    rw [digitPoint, hmapDigit]
    calc
      R.C.rat (diagGL ν) * (R.C.aS y *
          (T0.attach.toList.map (fun v => g v.1)).prod) =
          (R.C.rat (diagGL ν) * R.C.aS y) *
            (T0.attach.toList.map (fun v => g v.1)).prod := by rw [mul_assoc]
      _ = _ := by rw [List.Perm.prod_eq' hpermG hpairG]
  have hFactor := R.T.factor (R.chars.L (rowClass R r))
    (R.mem_family (rowClass R r)) ν false (R.C.aS y) (R.C.aS_mem y)
    T0 hT0ext g hg
  simp only [Bool.false_eq_true, if_false, mul_one, one_mul] at hFactor
  rw [← harg] at hFactor
  have hFactor' : R.T.W (R.chars.L (rowClass R r))
      (R.C.rat (diagGL ν) * digitPoint R r y d) =
      R.T.WS (R.chars.L (rowClass R r))
          (R.C.aS (S.diagU ν) * R.C.aS y) *
        (∏ v ∈ T0, R.T.Wv v (R.C.a v (toLoc v ν) * g v)) *
        ∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbase v := by
    simpa [wbase] using hFactor
  have hfactNZ : R.T.WS (R.chars.L (rowClass R r))
          (R.C.aS (S.diagU ν) * R.C.aS y) *
        (∏ v ∈ T0, R.T.Wv v (R.C.a v (toLoc v ν) * g v)) *
        (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbase v) ≠ 0 := by
    rw [← hFactor']
    exact hW
  have htailNZ : (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0), wbase v) ≠ 0 := by
    intro hz
    apply hfactNZ
    rw [hz]
    simp
  have hlocalProdNZ : (∏ v ∈ T0, R.T.Wv v (R.C.a v (toLoc v ν) * g v)) ≠ 0 := by
    intro hz
    apply hfactNZ
    rw [hz]
    simp
  have hlocalNZ (v : FinPlace F) (hv : v ∈ T0) :
      R.T.Wv v (R.C.a v (toLoc v ν) * g v) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hlocalProdNZ) v hv
  have hbaseNZ_of_tail (v : FinPlace F) (hvS : v ∉ S.Sf) (hvT : v ∉ T0) :
      wbase v ≠ 0 := by
    intro hz
    have hvSupp : v ∈ hwbaseFinite.toFinset := by
      apply hwbaseFinite.mem_toFinset.mpr
      change wbaseExt v ≠ 1
      simp [wbaseExt, hvS, wbase, hz]
    have hvFiltered : v ∈ hwbaseFinite.toFinset.filter
        (fun v => v ∉ S.Sf ∧ v ∉ T0) :=
      Finset.mem_filter.mpr ⟨hvSupp, ⟨hvS, hvT⟩⟩
    have hzero : (∏ v ∈ hwbaseFinite.toFinset.filter
        (fun v => v ∉ S.Sf ∧ v ∉ T0), wbaseExt v) = 0 :=
      Finset.prod_eq_zero hvFiltered (by simp [wbaseExt, hvS, wbase, hz])
    apply htailNZ
    rw [htailW_eq, htailEq]
    exact hzero
  have hbaseNZ (v : FinPlace F) (hv : v ∉ S.Sf) : wbase v ≠ 0 := by
    by_cases hvT : v ∈ T0
    · have hloc := hlocalNZ v hvT
      have hgval : g v = R.C.n v (Multiplicative.ofAdd
          (algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out / (primeGen R v : F)))) := by
        simp [g, hvT]
      have hLift : R.C.a v (toLoc v ν) * g v =
          R.C.n v (Multiplicative.ofAdd
            ((algebraMap F (v.adicCompletion F)
              (algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out / (primeGen R v : F))) *
              (toLoc v ν : v.adicCompletion F))) * R.C.a v (toLoc v ν) := by
        rw [hgval]
        have h := R.C.lift_na v
          (algebraMap F (v.adicCompletion F)
            (algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out / (primeGen R v : F)) *
              (toLoc v ν : v.adicCompletion F)) (toLoc v ν)
        simpa [mul_assoc] using h.symm
      have hargLocal : algebraMap F (v.adicCompletion F)
          ((ν : F) * algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out /
            (primeGen R v : F)) =
          (algebraMap F (v.adicCompletion F)
              (algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out /
                (primeGen R v : F))) * (toLoc v ν : v.adicCompletion F) := by
        let a : F := algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out
        let p : F := (primeGen R v : F)
        have hmapDiv : algebraMap F (v.adicCompletion F) (a / p) =
            algebraMap F (v.adicCompletion F) a /
              algebraMap F (v.adicCompletion F) p := map_div₀ _ _ _
        change algebraMap F (v.adicCompletion F) ((ν : F) * a / p) =
          algebraMap F (v.adicCompletion F) (a / p) *
            (toLoc v ν : v.adicCompletion F)
        calc
          algebraMap F (v.adicCompletion F) ((ν : F) * a / p) =
              algebraMap F (v.adicCompletion F) ((ν : F) * a) /
                algebraMap F (v.adicCompletion F) p := map_div₀ _ _ _
          _ = (algebraMap F (v.adicCompletion F) (ν : F) *
                algebraMap F (v.adicCompletion F) a) /
                algebraMap F (v.adicCompletion F) p := by rw [map_mul]
          _ = algebraMap F (v.adicCompletion F) (ν : F) *
                (algebraMap F (v.adicCompletion F) a /
                  algebraMap F (v.adicCompletion F) p) := by ring
          _ = _ := by
            rw [← hmapDiv, show (toLoc v ν : v.adicCompletion F) =
              algebraMap F (v.adicCompletion F) (ν : F) by rfl]
            ac_rfl
      have hlocEq : R.T.Wv v (R.C.a v (toLoc v ν) * g v) =
          A.ψ v (algebraMap F (v.adicCompletion F)
            ((ν : F) * algebraMap (𝓞 F) F (d ⟨v, hvT⟩).out / (primeGen R v : F))) *
            wbase v := by
        rw [hLift, ← hargLocal, R.T.Wv_equiv v hv]
      intro hz
      apply hloc
      rw [hlocEq, hz]
      simp
    · exact hbaseNZ_of_tail v hv hvT
  have hvalOutside : ∀ v : FinPlace F, v ∉ S.Sf →
      HeightOneSpectrum.valuation F v (ν : F) ≤ 1 := by
    intro v hv
    exact reflectionAux_rf_Wv_nonzero_implies_integral R v hv ν (by simpa [wbase] using hbaseNZ v hv)
  have hR : (ν : F) ∈ S.R := by
    change ∀ v : FinPlace F, v ∉ S.Sf →
      HeightOneSpectrum.valuation F v (ν : F) ≤ 1
    exact hvalOutside
  have hWSprod : R.T.WS (R.chars.L (rowClass R r))
        (R.C.aS (S.diagU ν) * R.C.aS y) ≠ 0 := by
    intro hz
    apply hfactNZ
    rw [hz]
    simp
  let z : S.FSˣ := S.diagU ν * y
  have hWSbase : R.T.WS (R.chars.L (rowClass R r)) (R.C.aS z) ≠ 0 := by
    have hmul := R.C.aS_mul (S.diagU ν) y
    have hgen := R.T.WS_genuine (R.chars.L (rowClass R r))
      (R.mem_family (rowClass R r)) (muThree D (S.HS H (S.diagU ν) y))
      (R.C.aS z)
    rw [hmul, hgen] at hWSprod
    intro hz
    apply hWSprod
    rw [hz]
    simp
  have hT5 := R.T.T5 (R.chars.L (rowClass R r))
    (R.mem_family (rowClass R r)) z
  have hzU : z.val.1 ∈ R.T.U := by
    by_contra hout
    have hz0 : R.T.WS (R.chars.L (rowClass R r)) (R.C.aS z) = 0 := by
      rw [hT5]
      simp [hout]
    exact hWSbase (by simpa [z] using hz0)
  have hzClass := reflectionAux_rf_class_eq_one_of_T5_support R z hzU
  have hyB : cls y ∈ Bd.B := by
    by_contra hnot
    apply hcut
    simp [bCut, hnot]
  have hclassProd : cls (S.diagU ν) * cls y = 1 := by
    simpa [cls, z] using hzClass
  have hνB : cls (S.diagU ν) ∈ Bd.B := by
    rw [mul_eq_one_iff_eq_inv.mp hclassProd]
    exact Bd.B.inv_mem hyB
  have hAllowed : Bd.Allowed ν := by
    change (QuotientGroup.mk (S.diagU ν) : S.V) ∈ Bd.B
    exact hνB
  refine ⟨hR, hAllowed, ?_⟩
  let principalCount : FinPlace F → ℤ := fun v =>
    FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (ν : F))
  have hcountZero (v : FinPlace F) (hvV : v ∉ V) : principalCount v = 0 := by
    dsimp [principalCount]
    rw [reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation v (ν : F) (Units.ne_zero ν),
      hvaluation_one v hvV]
    simp
  let exponentFun : FinPlace F → ℤ := fun v => if v ∉ S.Sf then principalCount v else 0
  have hexponentSupport : ∀ v, exponentFun v ≠ 0 → v ∈ V := by
    intro v hv
    by_cases hvS : v ∈ S.Sf
    · simp [exponentFun, hvS] at hv
    · by_contra hvV
      have hzero := hcountZero v hvV
      simp [exponentFun, hvS, hzero] at hv
  let exponent : FinPlace F →₀ ℤ := Finsupp.onFinset V exponentFun hexponentSupport
  have hexponent_nonneg (v : FinPlace F) : 0 ≤ exponent v := by
    rw [Finsupp.onFinset_apply]
    by_cases hvS : v ∈ S.Sf
    · simp [exponentFun, hvS]
    · have hlog : WithZero.log (HeightOneSpectrum.valuation F v (ν : F)) ≤ 0 := by
        apply (WithZero.log_le_iff_le_exp
          ((v.valuation F).ne_zero_iff.mpr (Units.ne_zero ν))).2
        simpa using hvalOutside v hvS
      change 0 ≤ exponentFun v
      simp only [exponentFun, if_pos hvS]
      dsimp [principalCount]
      rw [reflectionAux_rf_count_spanSingleton_eq_neg_log_valuation v (ν : F) (Units.ne_zero ν)]
      linarith
  let Jfrac : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    exponent.prod (HeightOneSpectrum.asIdeal · ^ ·)
  have hJle : Jfrac ≤ 1 := by
    dsimp [Jfrac]
    rw [Finsupp.prod]
    apply Finset.prod_le_one
    intro v hv
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hexponent_nonneg v)
    rw [hn, zpow_natCast]
    exact Left.pow_le_one_of_le FractionalIdeal.coeIdeal_le_one _
  have hJne : Jfrac ≠ 0 := by
    dsimp [Jfrac]
    rw [Finsupp.prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  have hcountJ (v : FinPlace F) : FractionalIdeal.count F v Jfrac = exponent v := by
    simpa [Jfrac] using FractionalIdeal.count_finsuppProd F v exponent
  obtain ⟨I, hIco⟩ := (FractionalIdeal.le_one_iff_exists_coeIdeal).mp hJle
  have hIne : I ≠ ⊥ := by
    intro h
    apply hJne
    rw [← hIco, h, FractionalIdeal.coeIdeal_bot]
  have hIexterior : S.IsExterior I := by
    refine ⟨hIne, ?_⟩
    intro v hvS hle
    have hleFrac : Jfrac ≤ (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [← hIco]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal F).2 hle
    have hmono := FractionalIdeal.count_mono (K := F) (v := v) hJne hleFrac
    have hexpZero : exponent v = 0 := by
      simp [exponent, exponentFun, hvS]
    have hbad : (1 : ℤ) ≤ 0 := by
      calc
        1 = FractionalIdeal.count F v
            (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
          (FractionalIdeal.count_self F v).symm
        _ ≤ FractionalIdeal.count F v Jfrac := hmono
        _ = exponent v := hcountJ v
        _ = 0 := hexpZero
    norm_num at hbad
  have hgenI : S.IsGen (ν : F) I := by
    refine ⟨hIexterior, Units.ne_zero ν, ?_⟩
    intro v hvS
    have hexp : exponent v = principalCount v := by
      simp [exponent, exponentFun, hvS]
    calc
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (ν : F)) =
          principalCount v := rfl
      _ = exponent v := hexp.symm
      _ = FractionalIdeal.count F v Jfrac := (hcountJ v).symm
      _ = FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
        rw [← hIco]
  let Iext : S.ExtIdeal := ⟨I, hIexterior⟩
  have hgenChoice := bc.gen_spec Iext
  obtain ⟨ε, hε, hEq⟩ := Bd.allowed_unique I (ν : Fˣ) (bc.gen Iext)
    ⟨hgenI, hνB⟩ hgenChoice
  let εUS : S.US := ⟨ε, hε⟩
  have hγmem : εUS ^ 6 ∈ Gamma S := by
    change εUS ^ 6 ∈ (sixthPowerOnUS S).range
    exact MonoidHom.mem_range.mpr ⟨εUS, rfl⟩
  let γ : Gamma S := ⟨εUS ^ 6, hγmem⟩
  refine ⟨Iext, hgenI, γ, ?_⟩
  simpa [γ] using hEq

end Reflection

end ArtinPrimitiveRoots.A2
