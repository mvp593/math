import ArtinPrimitiveRoots.Theta.AssembleExteriorPart007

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

lemma assembleAux_thetaExterior_sphericalTable_local_factor
    (D : FieldData F) (S : SData F CE condη) (A : AddCharData F)
    (I c n : Ideal (𝓞 F)) (a cg ng ε : Fˣ)
    (hfactor : I = c * n ^ 3) (hA : S.IsGen (a : F) I)
    (hcg : S.IsGen (cg : F) c) (hng : S.IsGen (ng : F) n)
    (hε : ε ∈ S.US) (hdecomp : a = ε ^ 6 * (cg * ng ^ 3))
    (hsq : Squarefree c) (v : FinPlace F) (hv : v ∉ S.Sf) :
    sphericalTable D A v (ordv v (toLoc v a)) (unitPart v (toLoc v a)) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^
        (-(FractionalIdeal.count F v
          (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ)) : ℝ) : ℂ) *
        (if v.asIdeal ∣ c then
          (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            g2 D A v * chi D v ((cg : F) / unif v) ^ 2
         else 1) := by
  classical
  let i : ℕ := (Associates.mk v.asIdeal).count (Associates.mk c).factors
  let j : ℕ := (Associates.mk v.asIdeal).count (Associates.mk n).factors
  let e : ℤ := ordv v (toLoc v a)
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hcountc : FractionalIdeal.count F v
      (c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (i : ℤ) := by
    rw [FractionalIdeal.count_coe F v hcg.1.1]
  have hcountn : FractionalIdeal.count F v
      (n : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (j : ℤ) := by
    rw [FractionalIdeal.count_coe F v hng.1.1]
  have hcountProd : FractionalIdeal.count F v
      ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (i : ℤ) + 3 * (j : ℤ) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
      FractionalIdeal.count_mul F v
        (FractionalIdeal.coeIdeal_ne_zero.mpr hcg.1.1)
        (pow_ne_zero 3 (FractionalIdeal.coeIdeal_ne_zero.mpr hng.1.1)),
      FractionalIdeal.count_pow, hcountc, hcountn]
    ring
  have hcountA : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) =
      (i : ℤ) + 3 * (j : ℤ) := by
    calc
      _ = FractionalIdeal.count F v
          (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hA.2.2 v hv
      _ = FractionalIdeal.count F v
          ((c * n ^ 3 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
            rw [hfactor]
      _ = _ := hcountProd
  have he : e = (i : ℤ) + 3 * (j : ℤ) := by
    dsimp [e]
    calc
      ordv v (toLoc v a) =
          FractionalIdeal.count F v
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) :=
        (assembleAux_thetaExterior_count_principal_eq_ordv v a).symm
      _ = _ := hcountA
  have hile : i ≤ 1 :=
    assembleAux_thetaExterior_count_le_one_of_squarefree v c hcg.1.1 hsq
  have hdivIff : v.asIdeal ∣ c ↔ i = 1 := by
    constructor
    · exact assembleAux_thetaExterior_count_eq_one_of_dvd_squarefree v c hcg.1.1 hsq
    · intro hi
      have hne : i ≠ 0 := by omega
      exact (Associates.count_ne_zero_iff_dvd hcg.1.1 v.irreducible).mp
        (by simpa [i] using hne)
  have heord : ordv v (toLoc v a) = (i : ℤ) + 3 * (j : ℤ) := by
    simpa [e] using he
  have hnonneg : ¬ ordv v (toLoc v a) < 0 := by
    rw [heord]
    omega
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.cast_pos.mpr
      (Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)
  have hsymbol := assembleAux_thetaExterior_localSymbol_factor D S I c n a cg ng ε
    hfactor hA hcg hng hε hdecomp hsq v hv
  by_cases hdiv : v.asIdeal ∣ c
  · have hi : i = 1 := hdivIff.mp hdiv
    have heval : ordv v (toLoc v a) = 3 * (j : ℤ) + 1 := by rw [heord, hi]; ring
    have hmod : ordv v (toLoc v a) % 3 = 1 := by rw [heval]; omega
    have hquot : ordv v (toLoc v a) / 3 = (j : ℤ) := by rw [heval]; omega
    have hqsplit : q ^ (-(j : ℝ) - 1 / 2) =
        q ^ (-(j : ℝ)) * q ^ (-(1 / 2 : ℝ)) := by
      rw [show -(j : ℝ) - (1 / 2 : ℝ) =
        (-(j : ℝ)) + (-(1 / 2 : ℝ)) by ring, Real.rpow_add hqpos]
    calc
      _ = (((q ^ (-(j : ℝ) - 1 / 2) : ℝ) : ℝ) : ℂ) *
            g2 D A v * chi D v ((cg : F) / unif v) ^ 2 := by
        simp [sphericalTable, q, hsymbol, hdiv, hnonneg, hmod, hquot] <;> ac_rfl
      _ = _ := by
        rw [hqsplit, Complex.ofReal_mul]
        simp [q, hcountn, hdiv] <;> ac_rfl
  · have hi : i = 0 := by
      by_contra hne
      have hone : i = 1 := by omega
      exact hdiv (hdivIff.mpr hone)
    have heval : ordv v (toLoc v a) = 3 * (j : ℤ) := by
      rw [heord, hi]
      simp
    have hmod : ordv v (toLoc v a) % 3 = 0 := by rw [heval]; omega
    have hquot : ordv v (toLoc v a) / 3 = (j : ℤ) := by rw [heval]; omega
    simpa [sphericalTable, q, hsymbol, hdiv, hnonneg, hmod, hquot, hi, hcountn]

lemma assembleAux_thetaExterior_gamma_finset
    (D : FieldData F) (S : SData F CE condη) (A : AddCharData F)
    (H : HilbertData F) (Bd : BData S H) (T : Finset (FinPlace F)) :
    ∀ (hT : ∀ v ∈ T, v ∉ S.Sf),
    ∀ cg : Fˣ,
      S.IsGen (cg : F) (∏ v ∈ T, v.asIdeal) ∧ Bd.Allowed cg →
      gamma D S A 2 (∏ v ∈ T, v.asIdeal) (cg : F) =
        ∏ v ∈ T, g2 D A v * chi D v ((cg : F) / unif v) ^ 2 := by
  classical
  intro hT
  revert hT
  induction T using Finset.induction_on with
  | empty =>
      intro hT cg hcg
      simp only [Finset.prod_empty] at hcg ⊢
      letI : Unique (𝓞 F ⧸ (1 : Ideal (𝓞 F))) := by
        rw [Ideal.one_eq_top]
        infer_instance
      let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
      let f : (𝓞 F ⧸ (1 : Ideal (𝓞 F))) → ℂ := fun x =>
        chiIdealPow D ⊤ (algebraMap (𝓞 F) F x.out) 2 *
          S.e A (S.diag ((algebraMap (𝓞 F) F x.out) / (cg : F)))
      let x0 : 𝓞 F := Quotient.out (0 : 𝓞 F ⧸ (1 : Ideal (𝓞 F)))
      let z0 : F := (algebraMap (𝓞 F) F x0) / (cg : F)
      have htopne : (1 : Ideal (𝓞 F)) ≠ ⊥ := by simp
      have hfzero : f 0 = 1 := by
        have hχ0 : chiIdealPow D ⊤ (algebraMap (𝓞 F) F x0) 2 = 1 :=
          SB.ideal_one _ _
        have hout : ∀ w : FinPlace F, w ∉ S.Sf →
            HeightOneSpectrum.valuation F w z0 ≤ 1 := by
          intro w hw
          have hcountTop : FractionalIdeal.count F w
              ((1 : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
            simpa using FractionalIdeal.count_one F w
          have hvalCg : HeightOneSpectrum.valuation F w (cg : F) = 1 := by
            have hval := assembleAux_thetaExterior_genVal S (1 : Ideal (𝓞 F)) cg hcg.1 w hw
            rw [hcountTop] at hval
            simpa using hval
          have hvalNum : HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x0) ≤ 1 :=
            w.valuation_le_one x0
          change HeightOneSpectrum.valuation F w
            ((algebraMap (𝓞 F) F x0) / (cg : F)) ≤ 1
          rw [map_div₀, hvalCg, div_one]
          exact hvalNum
        have he := assembleAux_thetaExterior_e_integralOutside D S A z0 hout
        change chiIdealPow D ⊤ (algebraMap (𝓞 F) F x0) 2 *
          S.e A (S.diag z0) = 1
        rw [hχ0, one_mul]
        exact he
      have hf : ∀ x : 𝓞 F ⧸ (1 : Ideal (𝓞 F)), f x = 1 := by
        intro x
        rw [Subsingleton.elim x 0]
        exact hfzero
      have hsum : (∑ᶠ x : 𝓞 F ⧸ (1 : Ideal (𝓞 F)), f x) = 1 := by
        rw [finsum_eq_single f 0 (fun x hx => False.elim (hx (Subsingleton.elim x 0)))]
        exact hfzero
      simpa [gamma, Ideal.one_eq_top, hsum, f]
  | @insert v T hv ih =>
      intro hT cg hcg
      have hTrest : ∀ w ∈ T, w ∉ S.Sf := by
        intro w hw
        exact hT w (by simp [hw])
      have hvT : ∀ w ∈ T, v ≠ w := by
        intro w hw heq
        subst w
        exact hv hw
      let P : Ideal (𝓞 F) := v.asIdeal
      let J : Ideal (𝓞 F) := ∏ w ∈ T, w.asIdeal
      have hfactor : (∏ w ∈ insert v T, w.asIdeal) = P * J := by
        simp [P, J, Finset.prod_insert, hv]
      have hJne : J ≠ ⊥ := by
        exact assembleAux_thetaExterior_prod_primes_ne_bot T
      have hJext : S.IsExterior J := by
        refine ⟨hJne, ?_⟩
        intro w hwS hle
        apply hcg.1.1.2 w hwS
        rw [hfactor]
        exact le_trans (Ideal.mul_le_right (I := P) (J := J)) hle
      have hPext : S.IsExterior P := by
        refine ⟨v.ne_bot, ?_⟩
        intro w hwS hle
        have heq : P = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hle
        have hplaces : v = w := HeightOneSpectrum.ext heq
        exact (hT v (by simp)) (hplaces ▸ hwS)
      have hpairCop : (T : Set (FinPlace F)).Pairwise
          (fun w z => IsCoprime w.asIdeal z.asIdeal) :=
        assembleAux_thetaExterior_pairwise_coprime T
      have hpairRel : (T : Set (FinPlace F)).Pairwise
          (fun w z => IsRelPrime w.asIdeal z.asIdeal) := by
        intro w hw z hz hwz
        exact (hpairCop hw hz hwz).isRelPrime
      have hsqJ : Squarefree J := by
        change Squarefree (∏ w ∈ T, w.asIdeal)
        refine Finset.squarefree_prod_of_pairwise_isCoprime hpairRel ?_
        intro w hw
        exact (irreducible_iff_prime.mp w.irreducible).squarefree
      have hcop : IsCoprime P J := by
        change IsCoprime P (∏ w ∈ T, w.asIdeal)
        exact IsCoprime.prod_right fun w hw => by
          have hneq : P ≠ w.asIdeal := by
            intro heq
            have hplaces : v = w := HeightOneSpectrum.ext heq
            exact hv (hplaces ▸ hw)
          letI := v.isMaximal
          letI := w.isMaximal
          exact Ideal.isCoprime_of_isMaximal hneq
      obtain ⟨p, hpgen, hpallow⟩ := Bd.exists_allowed P hPext
      let d : Fˣ := cg / p
      have hpd : p * d = cg := by
        simp [d]
      have hdgen : S.IsGen (d : F) J := by
        refine ⟨hJext, Units.ne_zero d, ?_⟩
        intro w hwS
        have hcountProd : FractionalIdeal.count F w
            ((P * J : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
            FractionalIdeal.count F w
              (P : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
            FractionalIdeal.count F w
              (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
          rw [FractionalIdeal.coeIdeal_mul,
            FractionalIdeal.count_mul F w
              (FractionalIdeal.coeIdeal_ne_zero.mpr hPext.1)
              (FractionalIdeal.coeIdeal_ne_zero.mpr hJext.1)]
        have hcountProdInsert : FractionalIdeal.count F w
            ((∏ z ∈ insert v T, z.asIdeal : Ideal (𝓞 F)) :
              FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
            FractionalIdeal.count F w
              (P : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
            FractionalIdeal.count F w
              (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
          rw [hfactor]
          exact hcountProd
        have hdiv := assembleAux_thetaExterior_count_spanSingleton_div w (cg : F) (p : F)
          (Units.ne_zero cg) (Units.ne_zero p)
        calc
          FractionalIdeal.count F w
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) =
              FractionalIdeal.count F w
                (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (cg : F)) -
              FractionalIdeal.count F w
                (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (p : F)) := by
                  simpa [d] using hdiv
          _ = FractionalIdeal.count F w
              (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
                rw [hcg.1.2.2 w hwS, hpgen.2.2 w hwS]
                rw [hcountProdInsert]
                ring
      have hdallow : Bd.Allowed d := by
        change (QuotientGroup.mk (S.diagU d) : S.V) ∈ Bd.B
        rw [map_div]
        exact Bd.B.div_mem hcg.2 hpallow
      have hcrt := gamma_crt D S A H Bd 2 P J hPext hJext
        (irreducible_iff_prime.mp v.irreducible).squarefree hsqJ hcop p d
        ⟨hpgen, hpallow⟩ ⟨hdgen, hdallow⟩
      have hrec := ih hTrest d ⟨hdgen, hdallow⟩
      have hprime := assembleAux_thetaExterior_gammaPrime D S A v (hT v (by simp)) p hpgen
      have hcountJv : FractionalIdeal.count F v
          (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
        have hnotdiv : ¬ v.asIdeal ∣ J := by
          intro hdiv
          have hle : J ≤ P := Ideal.dvd_iff_le.mp hdiv
          have htop : P ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
          have htop' : P ⊔ J = P := sup_eq_left.mpr hle
          rw [htop'] at htop
          exact v.isPrime.ne_top htop
        have hcount :
            (Associates.mk v.asIdeal).count (Associates.mk J).factors = 0 := by
          by_contra hne
          exact hnotdiv ((Associates.count_ne_zero_iff_dvd hJne v.irreducible).mp hne)
        rw [FractionalIdeal.count_coe F v hJne]
        exact_mod_cast hcount
      have hvaldV : HeightOneSpectrum.valuation F v (d : F) = 1 := by
        have h := assembleAux_thetaExterior_genVal S J d hdgen v (hT v (by simp))
        rw [hcountJv] at h
        simpa using h
      have hvalpV : HeightOneSpectrum.valuation F v (p : F) =
          WithZero.exp (-1 : ℤ) := by
        have h := assembleAux_thetaExterior_genVal S P p hpgen v (hT v (by simp))
        rw [FractionalIdeal.count_self F v] at h
        exact h
      have hvalpW (w : FinPlace F) (hw : w ∈ T) :
          HeightOneSpectrum.valuation F w (p : F) = 1 := by
        have hcount := assembleAux_thetaExterior_count_prime_zero v w (hvT w hw)
        have h := assembleAux_thetaExterior_genVal S P p hpgen w (hT w (by simp [hw]))
        rw [hcount] at h
        simpa using h
      have hvaldW (w : FinPlace F) (hw : w ∈ T) :
          HeightOneSpectrum.valuation F w (d : F) = WithZero.exp (-1 : ℤ) := by
        have hdivw := assembleAux_thetaExterior_prime_dvd_prod T w hw
        have hcountAssoc := assembleAux_thetaExterior_count_eq_one_of_dvd_squarefree
          w J hJext.1 hsqJ hdivw
        have hcount : FractionalIdeal.count F w
            (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 1 := by
          rw [FractionalIdeal.count_coe F w hJext.1]
          exact_mod_cast hcountAssoc
        have h := assembleAux_thetaExterior_genVal S J d hdgen w (hT w (by simp [hw]))
        rw [hcount] at h
        exact h
      have hchiV : chi D v ((cg : F) / unif v) =
          chi D v ((p : F) / unif v) * chi D v (d : F) := by
        have harg : (cg : F) / unif v = ((p : F) / unif v) * (d : F) := by
          rw [← hpd]
          simp only [Units.val_mul]
          field_simp [unif_ne_zero v]
          <;> ring
        rw [harg]
        exact (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chi_mul v
          (hT v (by simp)) ((p : F) / unif v) (d : F)
          (by
            rw [map_div₀, hvalpV, assembleAux_thetaExterior_val_unif]
            simp)
          hvaldV.le
      have hchiW (w : FinPlace F) (hw : w ∈ T) :
          chi D w ((cg : F) / unif w) =
            chi D w (p : F) * chi D w ((d : F) / unif w) := by
        have harg : (cg : F) / unif w = (p : F) * ((d : F) / unif w) := by
          rw [← hpd]
          simp only [Units.val_mul]
          field_simp [unif_ne_zero w]
          <;> ring
        rw [harg]
        exact (ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S).chi_mul w
          (hT w (by simp [hw])) (p : F) ((d : F) / unif w)
          (hvalpW w hw).le
          (by
            rw [map_div₀, hvaldW w hw, assembleAux_thetaExterior_val_unif]
            simp)
      have hchiVpow : chi D v ((cg : F) / unif v) ^ 2 =
          chi D v ((p : F) / unif v) ^ 2 * chi D v (d : F) ^ 2 := by
        rw [hchiV, mul_pow]
      have hchiWpow (w : FinPlace F) (hw : w ∈ T) :
          chi D w ((cg : F) / unif w) ^ 2 =
            chi D w (p : F) ^ 2 * chi D w ((d : F) / unif w) ^ 2 := by
        rw [hchiW w hw, mul_pow]
      have hrest :
          (∏ w ∈ T, chiPow D w (p : F) 2) *
            (∏ w ∈ T, g2 D A w * chi D w ((d : F) / unif w) ^ 2) =
          ∏ w ∈ T, g2 D A w * chi D w ((cg : F) / unif w) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro w hw
        simp [hchiWpow w hw, chiPow,
          assembleAux_thetaExterior_residueNeZeroOfValOne w (p : F) (hvalpW w hw)]
        ring
      have hpdVal : ((p * d : Fˣ) : F) = (cg : F) :=
        congrArg (fun u : Fˣ => (u : F)) hpd
      calc
        gamma D S A 2 (∏ w ∈ insert v T, w.asIdeal) (cg : F) =
            gamma D S A 2 (P * J) (cg : F) := by rw [hfactor]
        _ = gamma D S A 2 (P * J) ((p * d : Fˣ) : F) := by rw [← hpdVal]
        _ =
            chiIdealPow D P (d : F) 2 * chiIdealPow D J (p : F) 2 *
              gamma D S A 2 P (p : F) * gamma D S A 2 J (d : F) := hcrt
        _ = (g2 D A v * chi D v ((cg : F) / unif v) ^ 2) *
              ∏ w ∈ T, g2 D A w * chi D w ((cg : F) / unif w) ^ 2 := by
          rw [assembleAux_thetaExterior_chiIdealPow_prime D v (d : F) 2,
            assembleAux_thetaExterior_chiIdealPow_prod_primes D S T (p : F) 2,
            hprime, hrec]
          have hchiPowV : chiPow D v (d : F) 2 = chi D v (d : F) ^ 2 := by
            simp [chiPow, assembleAux_thetaExterior_residueNeZeroOfValOne v (d : F) hvaldV]
          rw [hchiPowV]
          calc
            _ = (chi D v (d : F) ^ 2 *
                (chi D v ((p : F) / unif v) ^ 2 * g2 D A v)) *
                ((∏ w ∈ T, chiPow D w (p : F) 2) *
                  ∏ w ∈ T, g2 D A w * chi D w ((d : F) / unif w) ^ 2) := by ac_rfl
            _ = _ := by
              rw [hrest]
              calc
                _ = (g2 D A v *
                    (∏ w ∈ T, g2 D A w * chi D w ((cg : F) / unif w) ^ 2)) *
                    (chi D v ((p : F) / unif v) ^ 2 * chi D v (d : F) ^ 2) := by ac_rfl
                _ = _ := by rw [hchiVpow]; ac_rfl
        _ = ∏ w ∈ insert v T, g2 D A w * chi D w ((cg : F) / unif w) ^ 2 := by
          rw [Finset.prod_insert hv]


end Assemble

end ArtinPrimitiveRoots.A1.Theta
