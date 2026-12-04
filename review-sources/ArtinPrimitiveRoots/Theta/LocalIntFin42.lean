import ArtinPrimitiveRoots.Theta.LocalIntFin41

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

/-- **jq:shell** (10:331–436, general `s`): the spherical Jacquet integral
`J_e = 𝒥(π(a(ϖ^e)) f°_s)`, `e ≥ 0`, in the basis `e_k`. -/
theorem jacquet_spherical (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (A : AddCharData F) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (s : ℂ) (f0 : L.L → T.V)
    (hf0 : IsSection L T s f0) (h1 : f0 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g)
    (e : ℕ) :
    jacquet L A μ (rtr (L.a (unifLoc v ^ (e : ℤ))) f0) =
      (qv v : ℂ) ^ (-(e : ℂ) * (1 / 2 - s)) •
        (((1 : ℂ) + (1 - (qv v : ℂ)⁻¹) *
            ∑ j ∈ Finset.Icc 1 (e / 3), (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) • B.e (-(e : ZMod 3)) +
          ((qv v : ℂ) ^ (-2 * ((e : ℂ) + 1) * s) * shellTerm D A v (e + 1)) •
            B.e ((e : ZMod 3) + 2)) := by
  classical
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Finite (𝓞 F ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  let b : ℂ := (1 : ℂ) / 2 + s
  let f : v.adicCompletion F → T.V := localIntAux_sphericalScaledIntegrand L T A e f0
  obtain ⟨N0, hstable⟩ := jacquet_stable L T A μ s
    (rtr (L.a (unifLoc v ^ (e : ℤ))) f0) (IsSection.rtr hf0 _)
  let N : ℕ := max N0 1
  have hN0 : N0 ≤ N := Nat.le_max_left _ _
  have hN1 : 1 ≤ N := Nat.le_max_right _ _
  let R : ℕ := e + N
  have hRlow : e + 1 ≤ R := by dsimp [R]; omega
  have hstableN := hstable N hN0
  have hscaled :
      jacquet L A μ (rtr (L.a (unifLoc v ^ (e : ℤ))) f0) =
        absFin v (unifLoc v ^ (e : ℤ)) •
          ∫ x in ball v (-(R : ℤ)), f x ∂μ.μ := by
    calc
      _ = jacquetTrunc L A μ N (rtr (L.a (unifLoc v ^ (e : ℤ))) f0) := hstableN.symm
      _ = _ := by
        simpa [R, f, localIntAux_sphericalScaledIntegrand] using
          (localIntAux_jacquetTrunc_scale L A μ e N f0)
  have hLC : IsLocallyConstant f := by
    simpa [f] using localIntAux_sphericalScaledIntegrand_locallyConstant L T A s e f0 hf0
  have hfcont : Continuous f := hLC.continuous
  have hOmeas : MeasurableSet (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    (localIntAux_localInteger_compact v).measurableSet
  have hIntO : IntegrableOn f (v.adicCompletionIntegers F : Set (v.adicCompletion F)) μ.μ :=
    hfcont.continuousOn.integrableOn_compact (localIntAux_localInteger_compact v)
  have hIntAnn (l : ℕ) :
      IntegrableOn f (localIntAux_localShellAnnulus (v := v) l) μ.μ :=
    hfcont.continuousOn.integrableOn_compact (localIntAux_localShellAnnulus_isCompact (v := v) l)
  let U : Set (v.adicCompletion F) :=
    ⋃ l : Finset.Icc 1 R, localIntAux_localShellAnnulus (v := v) l.1
  have hUmeas : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro l
    exact (localIntAux_localShellAnnulus_isCompact (v := v) l.1).measurableSet
  have hIntU : IntegrableOn f U μ.μ := by
    rw [show U = ⋃ l : Finset.Icc 1 R, localIntAux_localShellAnnulus (v := v) l.1 by rfl]
    rw [MeasureTheory.integrableOn_finite_iUnion]
    intro l
    exact hIntAnn l.1
  have hdisj : Disjoint (v.adicCompletionIntegers F : Set (v.adicCompletion F)) U := by
    apply Set.disjoint_left.mpr
    intro x hxO hxU
    rcases Set.mem_iUnion.mp hxU with ⟨l, hxl⟩
    have hval := (localIntAux_localShellAnnulus_valuation (v := v) l.1 x).mp hxl
    have hOVal : Valued.v x ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
      exact hxO
    have hl : (0 : ℤ) < (l.1 : ℤ) := by
      exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_Icc.mp l.property).1)
    have hgt : 1 < WithZero.exp (l.1 : ℤ) := by
      rw [← WithZero.exp_zero]
      exact (WithZero.exp_lt_exp).mpr hl
    rw [hval] at hOVal
    exact (not_lt_of_ge hOVal) hgt
  have hsumU :
      ∫ x in U, f x ∂μ.μ =
        ∑ l : Finset.Icc 1 R,
          ∫ x in localIntAux_localShellAnnulus (v := v) l.1, f x ∂μ.μ := by
    simpa [U] using
      (MeasureTheory.integral_iUnion_fintype
        (s := fun l : Finset.Icc 1 R => localIntAux_localShellAnnulus (v := v) l.1)
        (f := f) (μ := μ.μ)
        (fun l => (localIntAux_localShellAnnulus_isCompact (v := v) l.1).measurableSet)
        (localIntAux_localShellAnnulus_pairwise_disjoint (v := v) R)
        (fun l => hIntAnn l.1))
  have hBallInt :
      ∫ x in ball v (-(R : ℤ)), f x ∂μ.μ =
        ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)), f x ∂μ.μ +
          ∑ l : Finset.Icc 1 R,
            ∫ x in localIntAux_localShellAnnulus (v := v) l.1, f x ∂μ.μ := by
    rw [← localIntAux_localShellAnnulus_partition (v := v) R]
    rw [MeasureTheory.setIntegral_union hdisj hUmeas hIntO hIntU, hsumU]
  have hOvalue :
      ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)), f x ∂μ.μ =
        (qv v : ℂ) ^ ((e : ℂ) * b) • B.e (-(e : ZMod 3)) := by
    calc
      _ = ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
            ((qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) •
              B.e (-(e : ZMod 3))) ∂μ.μ := by
        apply MeasureTheory.setIntegral_congr_fun hOmeas
        intro x hx
        simpa [f, b] using
          (localIntAux_sphericalScaledIntegrand_on_integers L τ T B A hv s f0 hf0 h1 hK e x hx)
      _ = _ := by simp [b, MeasureTheory.measureReal_def, μ.norm_O]
  let I : ℕ → ℂ := fun l =>
    ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ
  have hIcases (l : ℕ) : I l =
      if l ≤ e then (if 3 ∣ l then ((1 - (qv v)⁻¹ : ℝ) : ℂ) else 0)
      else if l = e + 1 then shellTerm D A v l else 0 := by
    simpa [I] using localIntAux_localShellScalar_integral_cases D A μ hv hd e l
  have hAnnNorm (l : ℕ) (hl : 0 < l) :
      ∫ x in localIntAux_localShellAnnulus (v := v) l, f x ∂μ.μ =
        ((qv v : ℂ) ^ ((e : ℂ) * b) *
          (qv v : ℂ) ^ (-2 * (l : ℂ) * s) * I l) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
    have hraw := localIntAux_sphericalScaledIntegrand_annulus_integral
      L τ T B A hv μ s f0 hf0 h1 hK e l hl
    have hfac := localIntAux_sphericalScaledAnnulus_factor (v := v) e l s
    have hcoeff :
        ((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
          v.adicCompletion F) : ℝ) : ℂ) *
            (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
            (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) * I l =
          (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
            (qv v : ℂ) ^ (-2 * (l : ℂ) * s) * I l := by
      calc
        _ = (((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
              v.adicCompletion F) : ℝ) : ℂ) *
              (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
              (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s))) * I l := by ring
        _ = ((qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
              (qv v : ℂ) ^ (-2 * (l : ℂ) * s)) * I l := by rw [hfac]
        _ = _ := by ring
    calc
      _ = (((absFin v ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
            v.adicCompletion F) : ℝ) : ℂ) *
          (qv v : ℂ) ^ ((e : ℂ) * ((1 : ℂ) / 2 + s)) *
          (qv v : ℂ) ^ (-(l : ℂ) * (1 + 2 * s)) * I l) •
            B.e (2 * (l : ZMod 3) - (e : ZMod 3)) := by
        simpa [f, I] using hraw
      _ = _ := by
        exact congrArg (fun c : ℂ => c •
          B.e (2 * (l : ZMod 3) - (e : ZMod 3))) hcoeff
  have hBallTerms :
      ∫ x in ball v (-(R : ℤ)), f x ∂μ.μ =
        (qv v : ℂ) ^ ((e : ℂ) * b) • B.e (-(e : ZMod 3)) +
          ∑ l : Finset.Icc 1 R,
            ((qv v : ℂ) ^ ((e : ℂ) * b) *
              (qv v : ℂ) ^ (-2 * (l.1 : ℂ) * s) * I l.1) •
                B.e (2 * (l.1 : ZMod 3) - (e : ZMod 3)) := by
    calc
      _ = ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)), f x ∂μ.μ +
            ∑ l : Finset.Icc 1 R,
              ∫ x in localIntAux_localShellAnnulus (v := v) l.1, f x ∂μ.μ := hBallInt
      _ = _ := by
        rw [hOvalue]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        exact hAnnNorm l.1 (Finset.mem_Icc.mp l.property).1
  let Term : ℕ → T.V := fun l =>
    ((qv v : ℂ) ^ (-2 * (l : ℂ) * s) * I l) •
      B.e (2 * (l : ZMod 3) - (e : ZMod 3))
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  have hRatio : ((1 - (qv v)⁻¹ : ℝ) : ℂ) = 1 - (qv v : ℂ)⁻¹ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
  have hTermLow (l : ℕ) (hl : l ∈ Finset.Icc 1 e) :
      Term l = if 3 ∣ l then
        ((qv v : ℂ) ^ (-2 * (l : ℂ) * s) * (1 - (qv v : ℂ)⁻¹)) •
          B.e (-(e : ZMod 3)) else 0 := by
    have hle : l ≤ e := (Finset.mem_Icc.mp hl).2
    by_cases hdiv : 3 ∣ l
    · have hlmod : (l : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff l 3).2 hdiv
      have hidx : 2 * (l : ZMod 3) - (e : ZMod 3) = -(e : ZMod 3) := by
        rw [hlmod]
        simp
      simp [Term, hIcases l, hle, hdiv, hRatio, hidx]
    · simp [Term, hIcases l, hle, hdiv]
  have hTermZero (l : ℕ) (hl : e + 1 < l) : Term l = 0 := by
    have hle : ¬l ≤ e := by omega
    have hneq : l ≠ e + 1 := by omega
    simp [Term, hIcases l, hle, hneq]
  have hTermTerminal :
      Term (e + 1) =
        ((qv v : ℂ) ^ (-2 * ((e : ℂ) + 1) * s) * shellTerm D A v (e + 1)) •
          B.e ((e : ZMod 3) + 2) := by
    have hle : ¬e + 1 ≤ e := by omega
    have hidx : 2 * ((e + 1 : ℕ) : ZMod 3) - (e : ZMod 3) =
        (e : ZMod 3) + 2 := by push_cast; ring
    have hExp : -2 * ((e + 1 : ℕ) : ℂ) * s =
        -2 * ((e : ℂ) + 1) * s := by push_cast; ring
    dsimp [Term]
    rw [hIcases (e + 1), if_neg hle, if_pos rfl, hidx]
    rw [hExp]
  have hsmallSub : Finset.Icc 1 (e + 1) ⊆ Finset.Icc 1 R := by
    intro l hl
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1,
      le_trans (Finset.mem_Icc.mp hl).2 hRlow⟩
  have hcut :
      (∑ l ∈ Finset.Icc 1 R, Term l) =
        ∑ l ∈ Finset.Icc 1 (e + 1), Term l := by
    apply (Finset.sum_subset hsmallSub ?_).symm
    intro l hlR hnot
    have hnle : ¬l ≤ e + 1 := by
      intro h
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hlR).1, h⟩)
    exact hTermZero l (by omega)
  have htop :
      (∑ l ∈ Finset.Icc 1 (e + 1), Term l) =
        (∑ l ∈ Finset.Icc 1 e, Term l) + Term (e + 1) := by
    rw [Finset.sum_Icc_succ_top]
    omega
  let c : ℂ := 1 - (qv v : ℂ)⁻¹
  let J : Finset ℕ := Finset.Icc 1 (e / 3)
  let LowSet : Finset ℕ := (Finset.Icc 1 e).filter (fun l => 3 ∣ l)
  let lowVec : ℕ → T.V := fun l =>
    ((qv v : ℂ) ^ (-2 * (l : ℂ) * s) * c) • B.e (-(e : ZMod 3))
  let lowJ : ℕ → T.V := fun j =>
    ((qv v : ℂ) ^ (-6 * (j : ℂ) * s) * c) • B.e (-(e : ZMod 3))
  have hLowToFilter :
      (∑ l ∈ Finset.Icc 1 e, Term l) = ∑ l ∈ LowSet, lowVec l := by
    calc
      _ = ∑ l ∈ Finset.Icc 1 e, if 3 ∣ l then lowVec l else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simpa [lowVec, c] using hTermLow l hl
      _ = _ := by
        symm
        dsimp [LowSet]
        rw [Finset.sum_filter]
  have hReindex :
      (∑ j ∈ J, lowJ j) = ∑ l ∈ LowSet, lowVec l := by
    apply Finset.sum_bij (fun j _ => 3 * j)
    · intro j hj
      have hjIcc := Finset.mem_Icc.mp hj
      have hbound : 3 * j ≤ e := by
        have hdiv := Nat.mul_div_le e 3
        omega
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨by omega, hbound⟩
      · exact ⟨j, rfl⟩
    · intro j hj j' hj' heq
      omega
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlIcc, hdiv⟩
      rcases hdiv with ⟨j, hj⟩
      have hlower : 1 ≤ l := (Finset.mem_Icc.mp hlIcc).1
      have hupper : l ≤ e := (Finset.mem_Icc.mp hlIcc).2
      have hjlower : 1 ≤ j := by omega
      have hjupper : j ≤ e / 3 := by omega
      refine ⟨j, Finset.mem_Icc.mpr ⟨hjlower, hjupper⟩, ?_⟩
      exact hj.symm
    · intro j hj
      dsimp [lowJ, lowVec]
      have hExp : -6 * (j : ℂ) * s =
          -2 * ((3 * j : ℕ) : ℂ) * s := by push_cast; ring
      rw [hExp]
  have hSumScalars :
      (∑ j ∈ J, lowJ j) =
        (c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
          B.e (-(e : ZMod 3)) := by
    dsimp [lowJ]
    calc
      _ = ∑ j ∈ J,
            c • ((qv v : ℂ) ^ (-6 * (j : ℂ) * s) • B.e (-(e : ZMod 3))) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [smul_smul]
          congr 1
          ring
      _ = c • ∑ j ∈ J,
            (qv v : ℂ) ^ (-6 * (j : ℂ) * s) • B.e (-(e : ZMod 3)) := by
          rw [Finset.smul_sum]
      _ = c • ((∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
            B.e (-(e : ZMod 3))) := by
          rw [← Finset.sum_smul]
      _ = _ := by rw [smul_smul]
  have hLowFactor :
      (∑ l ∈ Finset.Icc 1 e, Term l) =
        (c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
          B.e (-(e : ZMod 3)) := by
    calc
      _ = ∑ l ∈ LowSet, lowVec l := hLowToFilter
      _ = ∑ j ∈ J, lowJ j := hReindex.symm
      _ = _ := hSumScalars
  have hFirst :
      B.e (-(e : ZMod 3)) +
          (c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
            B.e (-(e : ZMod 3)) =
        (1 + c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
          B.e (-(e : ZMod 3)) := by
    calc
      _ = (1 : ℂ) • B.e (-(e : ZMod 3)) +
            (c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
              B.e (-(e : ZMod 3)) := by simp
      _ = _ := by rw [← add_smul]
  have hInnerSum :
      B.e (-(e : ZMod 3)) + ∑ l ∈ Finset.Icc 1 R, Term l =
        (1 + c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
            B.e (-(e : ZMod 3)) +
          ((qv v : ℂ) ^ (-2 * ((e : ℂ) + 1) * s) * shellTerm D A v (e + 1)) •
            B.e ((e : ZMod 3) + 2) := by
    calc
      _ = B.e (-(e : ZMod 3)) +
            ((∑ l ∈ Finset.Icc 1 e, Term l) + Term (e + 1)) := by
              rw [hcut, htop]
      _ = _ := by
        rw [hLowFactor, hTermTerminal]
        calc
          _ = (B.e (-(e : ZMod 3)) +
                (c * ∑ j ∈ J, (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
                  B.e (-(e : ZMod 3))) +
                ((qv v : ℂ) ^ (-2 * ((e : ℂ) + 1) * s) * shellTerm D A v (e + 1)) •
                  B.e ((e : ZMod 3) + 2) := by abel
          _ = _ := by rw [hFirst]
  let qBase : ℂ := (qv v : ℂ) ^ ((e : ℂ) * b)
  have hpull :
      qBase • B.e (-(e : ZMod 3)) +
          ∑ l : Finset.Icc 1 R,
            (qBase * (qv v : ℂ) ^ (-2 * (l.1 : ℂ) * s) * I l.1) •
              B.e (2 * (l.1 : ZMod 3) - (e : ZMod 3)) =
        qBase • (B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1) := by
    rw [smul_add, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [Term]
    rw [smul_smul]
    congr 1
    ring
  have hOuterAbsVal :
      ((absFin v ((unifLoc v : v.adicCompletion F) ^ (e : ℤ)) : ℝ) : ℂ) =
        (qv v : ℂ) ^ (-(e : ℂ)) := by
    rw [← Units.val_zpow_eq_zpow_val]
    exact localIntAux_sphericalOuterAbs_complex (v := v) e
  have hOuterAbsEq :
      absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        absFin v ((unifLoc v : v.adicCompletion F) ^ (e : ℤ)) := by
    exact congrArg (absFin v) (Units.val_zpow_eq_zpow_val (unifLoc v) (e : ℤ))
  have hOuterFactorVal :
      ((absFin v ((unifLoc v : v.adicCompletion F) ^ (e : ℤ)) : ℝ) : ℂ) * qBase =
        (qv v : ℂ) ^ (-(e : ℂ) * ((1 : ℂ) / 2 - s)) := by
    rw [hOuterAbsVal]
    have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
    dsimp [qBase]
    rw [← Complex.cpow_add _ _ hqne]
    congr 1
    dsimp [b]
    ring
  have hOuterFactorUnit :
      ((absFin v ((unifLoc v ^ (e : ℤ) : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) : ℝ) : ℂ) * qBase =
        (qv v : ℂ) ^ (-(e : ℂ) * ((1 : ℂ) / 2 - s)) := by
    rw [Units.val_zpow_eq_zpow_val]
    exact hOuterFactorVal
  have hSubtypeSum :
      (∑ l : Finset.Icc 1 R, Term l.1) =
        ∑ l ∈ Finset.Icc 1 R, Term l := by
    calc
      _ = ∑ l ∈ (Finset.Icc 1 R).attach, Term l.1 :=
        Finset.sum_coe_sort_eq_attach (Finset.Icc 1 R)
          (fun l : Finset.Icc 1 R => Term l.1)
      _ = _ := Finset.sum_attach (Finset.Icc 1 R) Term
  have hInnerSumSub :
      B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1 =
        (1 + (1 - (qv v : ℂ)⁻¹) *
          ∑ j ∈ Finset.Icc 1 (e / 3), (qv v : ℂ) ^ (-6 * (j : ℂ) * s)) •
            B.e (-(e : ZMod 3)) +
          ((qv v : ℂ) ^ (-2 * ((e : ℂ) + 1) * s) * shellTerm D A v (e + 1)) •
            B.e ((e : ZMod 3) + 2) := by
    calc
      _ = B.e (-(e : ZMod 3)) + ∑ l ∈ Finset.Icc 1 R, Term l := by
        rw [hSubtypeSum]
      _ = _ := by simpa [J, c] using hInnerSum
  rw [hscaled, hBallTerms, hpull]
  calc
    _ = (((absFin v ((unifLoc v : v.adicCompletion F) ^ (e : ℤ)) : ℝ) : ℂ) *
          qBase) •
          (B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      exact congrArg (fun r : ℝ =>
        (((r : ℂ) * qBase) •
          (B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1)))
        hOuterAbsEq.symm
    _ = ((qv v : ℂ) ^ (-(e : ℂ) * ((1 : ℂ) / 2 - s))) •
          (B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1) := by
      exact congrArg (fun c : ℂ => c •
        (B.e (-(e : ZMod 3)) + ∑ l : Finset.Icc 1 R, Term l.1)) hOuterFactorUnit
    _ = _ := by rw [hInnerSumSub]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
