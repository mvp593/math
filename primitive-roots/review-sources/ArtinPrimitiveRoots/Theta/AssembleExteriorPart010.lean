import ArtinPrimitiveRoots.Theta.AssembleExteriorPart009

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open Module

variable {F : Type} [Field F] [NumberField F]


/-! ## P-ASSEMBLE -/

section Assemble

open MeasureTheory Filter Topology

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

attribute [local instance] thetaExterior_residue_maximal thetaExterior_residue_field

lemma assembleAux_thetaExterior_nNorm_finite (S : SData F CE condη)
    (n : Ideal (𝓞 F)) (hn : S.IsExterior n) :
    Function.HasFiniteMulSupport (fun w : {v : FinPlace F // v ∉ S.Sf} =>
      (((Ideal.absNorm w.1.asIdeal : ℝ) ^
        (-(FractionalIdeal.count F w.1
          (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ)) := by
  classical
  let fN : {v : FinPlace F // v ∉ S.Sf} → ℂ := fun w =>
    (((Ideal.absNorm w.1.asIdeal : ℝ) ^
      (-(FractionalIdeal.count F w.1
        (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ)
  have hdivFinite : {w : {v : FinPlace F // v ∉ S.Sf} | w.1.asIdeal ∣ n}.Finite :=
    Set.Finite.preimage
      (f := Subtype.val)
      (by
        intro x _ y _ hxy
        exact Subtype.ext hxy)
      (Ideal.finite_factors hn.1)
  have hsub : Function.mulSupport fN ⊆
      {w : {v : FinPlace F // v ∉ S.Sf} | w.1.asIdeal ∣ n} := by
    intro w hw
    by_contra hnotdiv
    have hcountAssoc : (Associates.mk w.1.asIdeal).count
        (Associates.mk n).factors = 0 := by
      by_contra hne
      exact hnotdiv ((Associates.count_ne_zero_iff_dvd hn.1 w.1.irreducible).mp hne)
    have hcount : FractionalIdeal.count F w.1
        (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
      rw [FractionalIdeal.count_coe F w.1 hn.1]
      exact_mod_cast hcountAssoc
    have hone : fN w = 1 := by simp [fN, hcount]
    exact (Function.mem_mulSupport.mp hw) hone
  change (Function.mulSupport fN).Finite
  exact Set.Finite.subset hdivFinite hsub

lemma assembleAux_thetaExterior_finset_rpow_prod {α : Type*}
    (T : Finset α) (q : α → ℝ) (r : ℝ) (hq : ∀ v ∈ T, 0 < q v) :
    ∏ v ∈ T, q v ^ r = (∏ v ∈ T, q v) ^ r := by
  classical
  revert hq
  induction T using Finset.induction_on with
  | empty => intro hq; simp
  | @insert v T hv ih =>
      intro hq
      have hqv : 0 < q v := hq v (by simp)
      have hqT : ∀ w ∈ T, 0 < q w := by
        intro w hw
        exact hq w (by simp [hw])
      have hprodT : 0 < ∏ w ∈ T, q w := Finset.prod_pos hqT
      calc
        ∏ w ∈ insert v T, q w ^ r = q v ^ r * ∏ w ∈ T, q w ^ r :=
          Finset.prod_insert hv
        _ = q v ^ r * (∏ w ∈ T, q w) ^ r := by rw [ih hqT]
        _ = (q v * ∏ w ∈ T, q w) ^ r :=
          (Real.mul_rpow hqv.le hprodT.le).symm
        _ = (∏ w ∈ insert v T, q w) ^ r := by rw [Finset.prod_insert hv]

lemma assembleAux_thetaExterior_cubeDecomp_of_no_residue_two
    (S : SData F CE condη) (I : Ideal (𝓞 F)) (hI : S.IsExterior I)
    (hres : ∀ v : FinPlace F, v ∉ S.Sf →
      (Associates.mk v.asIdeal).count (Associates.mk I).factors % 3 ≠ 2) :
    ∃ c n : Ideal (𝓞 F), Squarefree c ∧ I = c * n ^ 3 := by
  classical
  have hIne : I ≠ 0 := by simpa [Ideal.zero_eq_bot] using hI.1
  let T : Finset (FinPlace F) := (Ideal.finite_factors hIne).toFinset
  let exp (v : FinPlace F) : ℕ :=
    (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let c : Ideal (𝓞 F) := ∏ v ∈ T, (if exp v % 3 = 1 then v.asIdeal else ⊤)
  let n : Ideal (𝓞 F) := ∏ v ∈ T, v.asIdeal ^ (exp v / 3)
  have hresAll (v : FinPlace F) : exp v % 3 ≠ 2 := by
    by_cases hv : v ∈ S.Sf
    · have hnotdiv : ¬ v.asIdeal ∣ I := by
        rw [Ideal.dvd_iff_le]
        exact hI.2 v hv
      have hz : exp v = 0 := by
        by_contra hne
        exact hnotdiv
          ((Associates.count_ne_zero_iff_dvd hIne v.irreducible).mp (by simpa [exp] using hne))
      simp [exp, hz]
    · exact hres v hv
  have hfinSupport : Function.mulSupport (fun v : FinPlace F => v.asIdeal ^ exp v) ⊆
      {v : FinPlace F | v.asIdeal ∣ I} := by
    intro v hv
    have hz : exp v ≠ 0 := by
      intro hz
      simp [hz] at hv
    exact (Associates.count_ne_zero_iff_dvd hIne v.irreducible).mp (by simpa [exp] using hz)
  have hfac : (∏ᶠ v : FinPlace F, v.asIdeal ^ exp v) =
      ∏ v ∈ T, v.asIdeal ^ exp v := by
    rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hfinSupport
      (Ideal.finite_factors hIne)]
  have hIprod : I = ∏ v ∈ T, v.asIdeal ^ exp v := by
    calc
      I = ∏ᶠ v : FinPlace F, v.maxPowDividing I :=
        (Ideal.finprod_heightOneSpectrum_factorization hIne).symm
      _ = ∏ᶠ v : FinPlace F, v.asIdeal ^ exp v := by
        rfl
      _ = ∏ v ∈ T, v.asIdeal ^ exp v := hfac
  have hpoint (v : FinPlace F) (hv : v ∈ T) :
      v.asIdeal ^ exp v = (if exp v % 3 = 1 then v.asIdeal else ⊤) *
        (v.asIdeal ^ (exp v / 3)) ^ 3 := by
    have hm := hresAll v
    have hcases : exp v % 3 = 0 ∨ exp v % 3 = 1 := by omega
    rcases hcases with hzero | hone
    · calc
        v.asIdeal ^ exp v = v.asIdeal ^ ((exp v / 3) * 3) :=
          congrArg (fun k : ℕ => v.asIdeal ^ k) (by omega)
        _ = (v.asIdeal ^ (exp v / 3)) ^ 3 := by rw [pow_mul]
        _ = (if exp v % 3 = 1 then v.asIdeal else ⊤) *
              (v.asIdeal ^ (exp v / 3)) ^ 3 := by simp [hzero, Ideal.one_eq_top]
    · calc
        v.asIdeal ^ exp v = v.asIdeal ^ ((exp v / 3) * 3 + 1) :=
          congrArg (fun k : ℕ => v.asIdeal ^ k) (by omega)
        _ = v.asIdeal ^ ((exp v / 3) * 3) * v.asIdeal ^ 1 := by rw [pow_add]
        _ = (v.asIdeal ^ (exp v / 3)) ^ 3 * v.asIdeal ^ 1 := by rw [pow_mul]
        _ = v.asIdeal * (v.asIdeal ^ (exp v / 3)) ^ 3 := by rw [pow_one, mul_comm]
        _ = (if exp v % 3 = 1 then v.asIdeal else ⊤) *
              (v.asIdeal ^ (exp v / 3)) ^ 3 := by simp [hone]
  have hprodpoint : (∏ v ∈ T, v.asIdeal ^ exp v) = c * n ^ 3 := by
    change (∏ v ∈ T, v.asIdeal ^ exp v) =
      (∏ v ∈ T, (if exp v % 3 = 1 then v.asIdeal else ⊤)) *
        (∏ v ∈ T, v.asIdeal ^ (exp v / 3)) ^ 3
    calc
      (∏ v ∈ T, v.asIdeal ^ exp v) =
          ∏ v ∈ T, (if exp v % 3 = 1 then v.asIdeal else ⊤) *
            (v.asIdeal ^ (exp v / 3)) ^ 3 := by
        refine Finset.prod_congr rfl ?_
        intro v hv
        exact hpoint v hv
      _ = (∏ v ∈ T, (if exp v % 3 = 1 then v.asIdeal else ⊤)) *
            (∏ v ∈ T, v.asIdeal ^ (exp v / 3)) ^ 3 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have hsq : Squarefree c := by
    rw [show c = ∏ v ∈ T, (if exp v % 3 = 1 then v.asIdeal else ⊤) by rfl]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro v hv w hw hvw
      change IsRelPrime (if exp v % 3 = 1 then v.asIdeal else ⊤)
        (if exp w % 3 = 1 then w.asIdeal else ⊤)
      have htop : IsUnit (⊤ : Ideal (𝓞 F)) := by
        simpa [Ideal.one_eq_top] using (isUnit_one : IsUnit (1 : Ideal (𝓞 F)))
      by_cases hvc : exp v % 3 = 1
      · by_cases hwc : exp w % 3 = 1
        · have hvm : v.asIdeal.IsMaximal := v.isMaximal
          have hwm : w.asIdeal.IsMaximal := w.isMaximal
          have hne : v.asIdeal ≠ w.asIdeal := by
            intro heq
            exact hvw (HeightOneSpectrum.ext heq)
          letI := hvm
          letI := hwm
          simpa [hvc, hwc] using (Ideal.isCoprime_of_isMaximal hne).isRelPrime
        · simpa [hvc, hwc] using htop.isRelPrime_right
      · simpa [hvc] using htop.isRelPrime_left
    · intro v hv
      by_cases hvmod : exp v % 3 = 1
      · simpa [hvmod] using (irreducible_iff_prime.mp v.irreducible).squarefree
      · simp [hvmod]
  exact ⟨c, n, hsq, hIprod.trans hprodpoint⟩

/-- **cor:theta-exterior-coefficient** (03:186–222; A2 request), table form. -/
theorem sphericalTable_product (D : FieldData F) (S : SData F CE condη) (A : AddCharData F)
    (H : HilbertData F) (Bd : BData S H) (𝔄 : Ideal (𝓞 F)) (h𝔄 : S.IsExterior 𝔄) (a : Fˣ)
    (ha : S.IsGen (a : F) 𝔄 ∧ Bd.Allowed a) :
    (Function.mulSupport fun v : {v : FinPlace F // v ∉ S.Sf} =>
      sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a)) (unitPart v.1 (toLoc v.1 a))).Finite ∧
    (∀ (c n : Ideal (𝓞 F)) (cg : Fˣ), Squarefree c → 𝔄 = c * n ^ 3 →
      S.IsGen (cg : F) c ∧ Bd.Allowed cg →
      ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
          sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a)) (unitPart v.1 (toLoc v.1 a)) =
        gamma D S A 2 c (cg : F) * ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) *
          (((Ideal.absNorm n : ℝ))⁻¹ : ℝ)) ∧
    ((∀ c n : Ideal (𝓞 F), Squarefree c → 𝔄 ≠ c * n ^ 3) →
      ∏ᶠ v : {v : FinPlace F // v ∉ S.Sf},
          sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a)) (unitPart v.1 (toLoc v.1 a)) = 0) := by
  classical
  have hfinite : (Function.mulSupport fun v : {v : FinPlace F // v ∉ S.Sf} =>
      sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a))
        (unitPart v.1 (toLoc v.1 a))).Finite := by
    have hdivFinite : {v : {v : FinPlace F // v ∉ S.Sf} | v.1.asIdeal ∣ 𝔄}.Finite :=
      Set.Finite.preimage (f := Subtype.val)
        (by
          intro x hx y hy hxy
          exact Subtype.ext hxy)
        (Ideal.finite_factors ha.1.1.1)
    have hsub : Function.mulSupport (fun v : {v : FinPlace F // v ∉ S.Sf} =>
        sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a))
          (unitPart v.1 (toLoc v.1 a))) ⊆
        {v : {v : FinPlace F // v ∉ S.Sf} | v.1.asIdeal ∣ 𝔄} := by
      intro v hv
      by_contra hvnot
      have hnotdiv : ¬ v.1.asIdeal ∣ 𝔄 := by
        intro hdiv
        apply hvnot
        exact hdiv
      have hval : ¬ 𝔄 ≤ v.1.asIdeal := by
        intro hle
        exact hnotdiv (Ideal.dvd_iff_le.mpr hle)
      have hcountA : FractionalIdeal.count F v.1
          (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
        rw [FractionalIdeal.count_coe F v.1 ha.1.1.1]
        have hfac : (Associates.mk v.1.asIdeal).count
            (Associates.mk 𝔄).factors = 0 := by
          by_contra hne
          have hdvd := (Associates.count_ne_zero_iff_dvd ha.1.1.1 v.1.irreducible).mp hne
          rw [Ideal.dvd_iff_le] at hdvd
          exact hval hdvd
        exact_mod_cast hfac
      have hcounta := ha.1.2.2 v.1 v.2
      have he : ordv v.1 (toLoc v.1 a) = 0 := by
        rw [← assembleAux_thetaExterior_count_principal_eq_ordv v.1 a, hcounta, hcountA]
      have htable : sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a))
          (unitPart v.1 (toLoc v.1 a)) = 1 := by
        rw [he]
        simp [sphericalTable]
      exact (Function.mem_mulSupport.mp hv) htable
    exact Set.Finite.subset hdivFinite hsub
  refine ⟨hfinite, ?_⟩
  constructor
  · intro c n cg hsq hfactor hcg
    have hcnext : S.IsExterior c ∧ S.IsExterior n :=
      assembleAux_thetaExterior_cubeFactorsExterior 𝔄 c n h𝔄 hfactor
    have hAext : S.IsExterior (c * n ^ 3) := by
      rw [← hfactor]
      exact h𝔄
    obtain ⟨ng, hnggen, hngAllowed⟩ := Bd.exists_allowed n hcnext.2
    have hprodGen : S.IsGen ((cg * ng ^ 3 : Fˣ) : F) (c * n ^ 3) :=
      assembleAux_thetaExterior_gen_mul_cube c n cg ng hAext hcg.1 hnggen
    have hprodGen' : S.IsGen ((cg * ng ^ 3 : Fˣ) : F) 𝔄 := by
      rw [hfactor]
      exact hprodGen
    have hprodAllowed : Bd.Allowed (cg * ng ^ 3) :=
      assembleAux_thetaExterior_allowed_mul_cube Bd cg ng hcg.2 hngAllowed
    obtain ⟨ε, hε, haeq⟩ :=
      Bd.allowed_unique 𝔄 a (cg * ng ^ 3) ha ⟨hprodGen', hprodAllowed⟩
    let fN : {v : FinPlace F // v ∉ S.Sf} → ℂ := fun w =>
      (((Ideal.absNorm w.1.asIdeal : ℝ) ^
        (-(FractionalIdeal.count F w.1
          (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ)
    let fC : {v : FinPlace F // v ∉ S.Sf} → ℂ := fun w =>
      if w.1.asIdeal ∣ c then
        (((Ideal.absNorm w.1.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          g2 D A w.1 * chi D w.1 ((cg : F) / unif w.1) ^ 2
      else 1
    have hpoint (w : {v : FinPlace F // v ∉ S.Sf}) :
        sphericalTable D A w.1 (ordv w.1 (toLoc w.1 a)) (unitPart w.1 (toLoc w.1 a)) =
          fN w * fC w := by
      rw [assembleAux_thetaExterior_sphericalTable_local_factor D S A 𝔄 c n a cg ng ε
        hfactor ha.1 hcg.1 hnggen hε haeq hsq w.1 w.2]
    have hfNfinite : Function.HasFiniteMulSupport fN := by
      simpa [fN] using assembleAux_thetaExterior_nNorm_finite S n hcnext.2
    have hfCfinite : Function.HasFiniteMulSupport fC := by
      classical
      have hdivFinite :
          {w : {v : FinPlace F // v ∉ S.Sf} | w.1.asIdeal ∣ c}.Finite :=
        Set.Finite.preimage
          (f := Subtype.val)
          (by
            intro x _ y _ hxy
            exact Subtype.ext hxy)
          (Ideal.finite_factors hcnext.1.1)
      have hsub : Function.mulSupport fC ⊆
          {w : {v : FinPlace F // v ∉ S.Sf} | w.1.asIdeal ∣ c} := by
        intro w hw
        by_contra hnot
        have hdiv : ¬ w.1.asIdeal ∣ c := hnot
        have hone : fC w = 1 := by simp [fC, hdiv]
        exact (Function.mem_mulSupport.mp hw) hone
      change (Function.mulSupport fC).Finite
      exact Set.Finite.subset hdivFinite hsub
    have hprodSplit :
        (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf},
          sphericalTable D A w.1 (ordv w.1 (toLoc w.1 a)) (unitPart w.1 (toLoc w.1 a))) =
          (∏ᶠ w, fN w) * (∏ᶠ w, fC w) := by
      calc
        _ = ∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fN w * fC w := by
          apply finprod_congr
          intro w
          exact hpoint w
        _ = _ := finprod_mul_distrib hfNfinite hfCfinite
    have hNvalue : (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fN w) =
        (((Ideal.absNorm n : ℝ)⁻¹ : ℝ) : ℂ) := by
      simpa [fN] using assembleAux_thetaExterior_nNorm_finprod S n hcnext.2
    obtain ⟨T, hcfactor, hcmem, hTc⟩ :=
      assembleAux_thetaExterior_squarefree_factorization S c hcnext.1 hsq
    let U := assembleAux_thetaExterior_placeFinset S T hTc
    let gC : FinPlace F → ℂ := fun v =>
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        g2 D A v * chi D v ((cg : F) / unif v) ^ 2
    have hCsub : Function.mulSupport fC ⊆ (U : Set {v : FinPlace F // v ∉ S.Sf}) := by
      intro w hw
      by_cases hdiv : w.1.asIdeal ∣ c
      · exact (assembleAux_thetaExterior_mem_placeFinset S T hTc w.1 w.2).2 ((hcmem w.1).mp hdiv)
      · have hone : fC w = 1 := by simp [fC, hdiv]
        exact ((Function.mem_mulSupport.mp hw) hone).elim
    have hCprod : (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fC w) =
        (((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          gamma D S A 2 c (cg : F) := by
      have hcgT : S.IsGen (cg : F) (∏ v ∈ T, v.asIdeal) := by
        rw [← hcfactor]
        exact hcg.1
      have hgamma := assembleAux_thetaExterior_gamma_finset D S A H Bd T hTc cg
        ⟨hcgT, hcg.2⟩
      have hcnormNat : Ideal.absNorm c = ∏ v ∈ T, Ideal.absNorm v.asIdeal := by
        simpa only [map_prod] using congrArg Ideal.absNorm hcfactor
      have hcnorm : (Ideal.absNorm c : ℝ) =
          ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast hcnormNat
      have hqpos (v : FinPlace F) (hv : v ∈ T) :
          0 < (Ideal.absNorm v.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors
          ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)
      have hplace : (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fC w) =
          ∏ w ∈ U, fC w := by
        rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hCsub U.finite_toSet]
        simp
      calc
        _ = ∏ w ∈ U, fC w := hplace
        _ = ∏ v ∈ T, gC v := by
          calc
            _ = ∏ w ∈ U, gC w.1 := by
              refine Finset.prod_congr rfl ?_
              intro w hw
              have hvT : w.1 ∈ T :=
                (assembleAux_thetaExterior_mem_placeFinset S T hTc w.1 w.2).mp hw
              have hdiv : w.1.asIdeal ∣ c := (hcmem w.1).2 hvT
              simp [fC, gC, hdiv]
            _ = ∏ v ∈ T, gC v := assembleAux_thetaExterior_prod_placeFinset S T hTc gC
        _ = (((∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ) *
              (∏ v ∈ T, g2 D A v * chi D v ((cg : F) / unif v) ^ 2) := by
          calc
            _ = ∏ v ∈ T,
                (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  (g2 D A v * chi D v ((cg : F) / unif v) ^ 2) := by
              refine Finset.prod_congr rfl ?_
              intro v hv
              simp [gC]
              ac_rfl
            _ = _ := by rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
        _ = (((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              gamma D S A 2 c (cg : F) := by
          rw [assembleAux_thetaExterior_finset_rpow_prod T
            (fun v => (Ideal.absNorm v.asIdeal : ℝ)) (-(1 / 2 : ℝ)) hqpos,
            ← hcnorm, hgamma.symm, hcfactor]
    calc
      _ = (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fN w) *
            (∏ᶠ w : {v : FinPlace F // v ∉ S.Sf}, fC w) := hprodSplit
      _ = (((Ideal.absNorm n : ℝ)⁻¹ : ℝ) : ℂ) *
            ((((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              gamma D S A 2 c (cg : F)) := by rw [hNvalue, hCprod]
      _ = gamma D S A 2 c (cg : F) *
            ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) *
            (((Ideal.absNorm n : ℝ))⁻¹ : ℝ) := by ac_rfl
  · intro hnot
    by_contra hprod
    have hAn : 𝔄 ≠ 0 := by simpa [Ideal.zero_eq_bot] using h𝔄.1
    have hres : ∀ v : FinPlace F, v ∉ S.Sf →
        (Associates.mk v.asIdeal).count (Associates.mk 𝔄).factors % 3 ≠ 2 := by
      intro v hv hmod
      have hordeq : ordv v (toLoc v a) =
          (Associates.mk v.asIdeal).count (Associates.mk 𝔄).factors := by
        rw [← assembleAux_thetaExterior_count_principal_eq_ordv v a, ha.1.2.2 v hv,
          FractionalIdeal.count_coe F v hAn]
      have hmod' : ordv v (toLoc v a) % 3 = 2 := by
        rw [hordeq]
        have hmodCast :
            (((Associates.mk v.asIdeal).count (Associates.mk 𝔄).factors % 3 : ℕ) : ℤ) = 2 := by
          exact_mod_cast hmod
        rw [Int.natCast_mod] at hmodCast
        norm_num at hmodCast
        exact hmodCast
      let f : {v : FinPlace F // v ∉ S.Sf} → ℂ := fun v =>
        sphericalTable D A v.1 (ordv v.1 (toLoc v.1 a)) (unitPart v.1 (toLoc v.1 a))
      have hz : f ⟨v, hv⟩ = 0 := by
        dsimp [f]
        by_cases hneg : ordv v (toLoc v a) < 0
        · simp [sphericalTable, hneg]
        · simp [sphericalTable, hneg, hmod']
      have hmem : (⟨v, hv⟩ : {v : FinPlace F // v ∉ S.Sf}) ∈ Function.mulSupport f := by
        exact Function.mem_mulSupport.mpr (by rw [hz]; exact zero_ne_one)
      rw [finprod_eq_prod_of_mulSupport_subset_of_finite f (Set.Subset.rfl) hfinite] at hprod
      have hzeroProd := Finset.prod_eq_zero (hfinite.mem_toFinset.mpr hmem) hz
      exact hprod hzeroProd
    obtain ⟨c, n, hsq, heq⟩ := assembleAux_thetaExterior_cubeDecomp_of_no_residue_two S 𝔄 h𝔄 hres
    exact (hnot c n hsq) heq


end Assemble

end ArtinPrimitiveRoots.A1.Theta
