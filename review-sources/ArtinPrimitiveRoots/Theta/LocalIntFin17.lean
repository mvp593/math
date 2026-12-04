import ArtinPrimitiveRoots.Theta.LocalIntFin16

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

theorem localIntAux_jacquetShell_of_absFin (v : FinPlace F) (k : ℤ)
    {x : v.adicCompletion F} (hx : x ≠ 0)
    (hrad : absFin v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) :
    x ∈ localIntAux_jacquetShell v k := by
  obtain ⟨j, hj⟩ := localIntAux_jacquetShell_cover v hx
  have hradj := localIntAux_jacquetShell_mem_radius v j hj
  have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-j) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := hradj.symm.trans hrad
  have hbase : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hexp : -j = -k :=
    (zpow_right_injective₀ (lt_trans zero_lt_one hbase) (ne_of_gt hbase)) hpow
  have hjk : j = k := by omega
  simpa [hjk] using hj

/-- **jq:T6-local** (T6 at a finite place of `S`, `δ = 1/3`). -/
theorem rotatedCoord_sheetHyp (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ)
    (hc : HasCompactSupport φ) (c : T.V →ₗ[ℂ] ℂ) :
    SheetHypFin v (1 / 3) (rotatedCoord L T A μ (1 / 6) φ c) := by
  classical
  let K := v.adicCompletion F
  let s : ℂ := 1 / 6
  let f : L.L → T.V := bigCell L T s φ
  have hf : IsSection L T s f := bigCell_isSection L T s φ hφ hc
  obtain ⟨m, hm, hK⟩ := hf.2.2
  obtain ⟨M0, hM0pos, hmM0, hrelInv⟩ :=
    localIntAux_section_nbar_relative_invariance_depth L T s f hf m hm hK
  obtain ⟨mT, hmT, hσsmooth⟩ := T.σa_smooth
  obtain ⟨m6, hsix⟩ := localIntAux_exists_near_one_sixth_power v
  let M : ℕ := max M0 (max mT (max m6 1))
  have hMM0 : M0 ≤ M := le_max_left _ _
  have hMmT : mT ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMm6 : m6 ≤ M := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMpos : 0 < M := lt_of_lt_of_le (by omega) hM1
  obtain ⟨d, hψ, hbad⟩ := psi_conductor A v
  let F0 : K → T.V := fun x => f (L.nbar (Multiplicative.ofAdd x))
  have hfone : f 1 = 0 := by
    have h := bigCell_borel L T s φ 0 1 1
    simpa [f, s, L.a_one] using h
  have hF0int : Integrable F0 μ.μ := by
    have h := localIntAux_section_intertwine_integrable L T μ s (by norm_num [s]) f hf L.w
    apply h.congr
    filter_upwards [] with x
    dsimp [F0, f]
    rw [L.w_n_w]
  have hF0zero {x : K} (hx : x ∈ ball v (m : ℤ)) : F0 x = 0 := by
    have hk : L.nbar (Multiplicative.ofAdd x) ∈ L.Kc m := L.nbar_Kc m hm x hx
    calc
      F0 x = f (1 * L.nbar (Multiplicative.ofAdd x)) := by simp [F0]
      _ = f 1 := hK 1 _ hk
      _ = 0 := hfone
  let lmin : ℤ := 1 - (m : ℤ)
  let lidx : ℕ → ℤ := fun n => lmin + (n : ℤ)
  let shell : ℕ → Set K := fun n => localIntAux_jacquetShell v (-lidx n)
  have hlower (n : ℕ) : lmin ≤ lidx n := by simp [lidx]
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hq : 1 < q := by dsimp [q]; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hqne : q ≠ 1 := ne_of_gt hq
  have hshellMeas (n : ℕ) : MeasurableSet (shell n) :=
    (localIntAux_jacquetShell_compact v (-lidx n)).measurableSet
  have hshellDisjoint : Pairwise fun i j => Disjoint (shell i) (shell j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hri := localIntAux_jacquetShell_mem_radius v (-lidx i) hxi
    have hrj := localIntAux_jacquetShell_mem_radius v (-lidx j) hxj
    have hpow : q ^ (lidx i) = q ^ (lidx j) := by simpa [q] using hri.symm.trans hrj
    have hidx : lidx i = lidx j := (zpow_right_injective₀ hqpos hqne) hpow
    have hij' : i = j := by dsimp [lidx, lmin] at hidx; omega
    exact hij hij'
  have hshellOutside (n : ℕ) : shell n ⊆ (ball v (m : ℤ))ᶜ := by
    intro x hx hxball
    have hval := localIntAux_jacquetShell_valuation v (-lidx n) hx
    have hvalBall : Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
      change Valued.v x ≤ WithZero.exp (-(m : ℤ)) at hxball
      exact hxball
    have hlt : WithZero.exp (-(m : ℤ)) < Valued.v x := by
      rw [hval]
      exact WithZero.exp_lt_exp.mpr (by dsimp [lmin, lidx]; omega)
    exact (not_lt_of_ge hvalBall) hlt
  have hshellCover : (⋃ n : ℕ, shell n) = (ball v (m : ℤ))ᶜ := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact hshellOutside n hn
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h0
        apply hx
        subst x
        change Valued.v (0 : K) ≤ WithZero.exp (-(m : ℤ))
        rw [show Valued.v (0 : K) = 0 by simp]
        exact (WithZero.exp_pos).le
      obtain ⟨k, hk⟩ := localIntAux_jacquetShell_cover v hx0
      have hxval := localIntAux_jacquetShell_valuation v k hk
      have hnotle : ¬ Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
        intro hle
        apply hx
        exact Set.mem_setOf_eq.mpr hle
      have hlt : WithZero.exp (-(m : ℤ)) < WithZero.exp (-k) := by
        have hlt' : WithZero.exp (-(m : ℤ)) < Valued.v x := lt_of_not_ge hnotle
        rw [hxval] at hlt'
        exact hlt'
      have hl : lmin ≤ -k := by
        have hexp := WithZero.exp_lt_exp.mp hlt
        dsimp [lmin]
        omega
      let n : ℕ := Int.toNat (-k - lmin)
      have hn0 : 0 ≤ -k - lmin := by omega
      have hncast : (n : ℤ) = -k - lmin := Int.toNat_of_nonneg hn0
      have hidx : lidx n = -k := by dsimp [lidx]; omega
      have hk' : k = -lidx n := by omega
      apply Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa [shell, hk'] using hk
  let kernel : K → K → T.V := fun y x => A.ψ v (-((y : K) * x)) • F0 x
  have hkernelInt (y : K) : Integrable (kernel y) μ.μ := by
    have hphase : IsLocallyConstant (fun x : K => A.ψ v (-((y : K) * x))) := by
      apply (localIntAux_addChar_locallyConstant A).comp_continuous
      exact continuous_neg.comp (continuous_const.mul continuous_id)
    have hAES : AEStronglyMeasurable (kernel y) μ.μ := by
      exact hphase.continuous.aestronglyMeasurable.smul hF0int.aestronglyMeasurable
    have hnorm (x : K) : ‖kernel y x‖ = ‖F0 x‖ := by
      change ‖A.ψ v (-((y : K) * x)) • F0 x‖ = ‖F0 x‖
      rw [norm_smul, localIntAux_addChar_norm_one (v := v) A (-((y : K) * x)), one_mul]
    exact hF0int.mono hAES (ae_of_all _ fun x => (hnorm x).le)
  let shellIntegral : ℕ → K → T.V := fun n y => ∫ x in shell n, kernel y x ∂μ.μ
  let fourier : K → T.V := fun y => ∫ x, kernel y x ∂μ.μ
  have hfourierSum (y : K) : fourier y = ∑' n : ℕ, shellIntegral n y := by
    have hzero (x : K) (hx : x ∉ ⋃ n : ℕ, shell n) : kernel y x = 0 := by
      have hxball : x ∈ ball v (m : ℤ) := by
        rw [hshellCover] at hx
        exact not_not.mp hx
      simp [kernel, hF0zero hxball]
    have hUnionMeas : MeasurableSet (⋃ n : ℕ, shell n) :=
      MeasurableSet.iUnion hshellMeas
    calc
      fourier y = ∫ x in ⋃ n : ℕ, shell n, kernel y x ∂μ.μ := by
        dsimp [fourier]
        exact (localIntAux_setIntegral_eq_integral_of_zero_off hUnionMeas (kernel y) hzero).symm
      _ = ∑' n : ℕ, ∫ x in shell n, kernel y x ∂μ.μ :=
        integral_iUnion hshellMeas hshellDisjoint
          ((hkernelInt y).integrableOn.mono_set (Set.subset_univ _))
      _ = ∑' n : ℕ, shellIntegral n y := by rfl
  have hShellShift (n : ℕ) (x : K) (hx : x ∈ shell n) (b : K)
      (hb : b ∈ ball v ((M : ℤ) - lidx n)) :
      F0 (b + x) = F0 x ∧ b + x ∈ shell n := by
    have hcne : x ≠ 0 := by
      intro hx0
      have hval := localIntAux_jacquetShell_valuation v (-lidx n) hx
      rw [hx0] at hval
      have hzero : Valued.v (0 : K) = 0 := by simp
      rw [hzero] at hval
      exact WithZero.exp_ne_zero hval.symm
    have hvalx := localIntAux_jacquetShell_valuation v (-lidx n) hx
    have hxInv : x⁻¹ ∈ ball v (lidx n) := by
      change Valued.v x⁻¹ ≤ WithZero.exp (-(lidx n))
      rw [show Valued.v x⁻¹ = (Valued.v x)⁻¹ by simp, hvalx]
      simp
    have hmul := localIntAux_jacquet_ball_mul hb hxInv
    have hrel : b * x⁻¹ ∈ ball v (M : ℤ) := by
      have hexp : ((M : ℤ) - lidx n) + lidx n = (M : ℤ) := by omega
      simpa [hexp] using hmul
    have hshift := hrelInv x b hcne
      (localIntAux_ball_mono_int (show (M0 : ℤ) ≤ (M : ℤ) by exact_mod_cast hMM0) hrel)
    have hnonzero : b + x ≠ 0 := by
      intro h0
      have hr := hshift.2
      rw [show x + b = b + x by ac_rfl, h0] at hr
      have hnormzero : ‖x‖ = 0 := by
        simpa only [absFin_eq_norm, norm_zero] using hr.symm
      exact hcne (norm_eq_zero.mp hnormzero)
    have hrad : absFin v (b + x) = q ^ (lidx n) := by
      calc
        absFin v (b + x) = absFin v (x + b) := by congr 1 <;> abel
        _ = absFin v x := hshift.2
        _ = q ^ (lidx n) := by simpa [q] using localIntAux_jacquetShell_mem_radius v (-lidx n) hx
    have hmem : b + x ∈ shell n := by
      apply localIntAux_jacquetShell_of_absFin v (-lidx n) hnonzero
      simpa [q] using hrad
    constructor
    · simpa [F0, add_comm] using hshift.1
    · exact hmem
  have hShellPre (n : ℕ) (b : K) (hb : b ∈ ball v ((M : ℤ) - lidx n)) :
      (MeasurableEquiv.addLeft b) ⁻¹' shell n = shell n := by
    ext x
    change b + x ∈ shell n ↔ x ∈ shell n
    constructor
    · intro hx
      have hneg : -b ∈ ball v ((M : ℤ) - lidx n) := by
        change Valued.v (-b) ≤ WithZero.exp (-((M : ℤ) - lidx n))
        rw [Valuation.map_neg]
        change Valued.v b ≤ WithZero.exp (-((M : ℤ) - lidx n)) at hb
        exact hb
      have h := (hShellShift n (b + x) hx (-b) hneg).2
      have heq : (b + x) + -b = x := by abel
      simpa [heq] using h
    · intro hx
      have h := (hShellShift n x hx b hb).2
      simpa [add_comm] using h
  have hShellIntegralLocallyConstant (n : ℕ) (y δ : K)
      (hδ : δ ∈ ball v ((lidx n : ℤ) - (d : ℤ))) :
      shellIntegral n (y + δ) = shellIntegral n y := by
    apply setIntegral_congr_fun (localIntAux_jacquetShell_compact v (-lidx n)).measurableSet
    intro x hx
    have hxval := localIntAux_jacquetShell_valuation v (-lidx n) hx
    have hxBall : x ∈ ball v (-lidx n) := by
      change Valued.v x ≤ WithZero.exp (-(-lidx n))
      rw [hxval]
    have hprod : δ * x ∈ ball v (-(d : ℤ)) := by
      have h := localIntAux_jacquet_ball_mul hδ hxBall
      have hexp : ((lidx n : ℤ) - (d : ℤ)) + (-lidx n) = -(d : ℤ) := by ring
      rw [hexp] at h
      exact h
    have harg : -((y + δ) * x) = -(y * x) + -(δ * x) := by ring
    change A.ψ v (-((y + δ) * x)) • F0 x = A.ψ v (-(y * x)) • F0 x
    rw [harg, AddChar.map_add_eq_mul, hψ (-(δ * x)) (localIntAux_jacquet_ballNeg_nat_neg d hprod)]
    simp
  have hShellIntegralZero (n : ℕ) (y : K)
      (hy : q ^ ((M : ℤ) + (d : ℤ) - lidx n) < absFin v y) :
      shellIntegral n y = 0 := by
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0] at hy
      have hpos : 0 < q ^ ((M : ℤ) + (d : ℤ) - lidx n) := zpow_pos hqpos _
      have hzero : absFin v (0 : K) = 0 := by unfold absFin; simp
      rw [hzero] at hy
      exact (not_lt_of_ge hpos.le) hy
    obtain ⟨k, hyk⟩ := localIntAux_jacquetShell_cover v hy0
    have hpow : q ^ ((M : ℤ) + (d : ℤ) - lidx n) < q ^ (-k) := by
      simpa [q, localIntAux_jacquetShell_mem_radius v k hyk] using hy
    have hexp : (M : ℤ) + (d : ℤ) - lidx n < -k :=
      (zpow_lt_zpow_iff_right₀ hq).mp hpow
    obtain ⟨b0, hb0, hψb0⟩ := hbad
    have hyInvBall : (y : K)⁻¹ ∈ ball v (-k) := by
      change Valued.v (y : K)⁻¹ ≤ WithZero.exp (-(-k))
      rw [show Valued.v (y : K)⁻¹ = (Valued.v (y : K))⁻¹ by simp,
        localIntAux_jacquetShell_valuation v k hyk]
      simp
    have hscaled := localIntAux_jacquet_ball_mul hb0 hyInvBall
    let msum : ℤ := -((d : ℤ) + 1) + (-k)
    have hscaledBall : (y : K)⁻¹ * b0 ∈ ball v msum := by
      simpa [msum, mul_comm] using hscaled
    have hparam : (M : ℤ) - lidx n ≤ msum := by dsimp [msum]; omega
    have hb : -((y : K)⁻¹ * b0) ∈ ball v ((M : ℤ) - lidx n) := by
      have hneg : -((y : K)⁻¹ * b0) ∈ ball v msum := by
        change Valued.v (-((y : K)⁻¹ * b0)) ≤ WithZero.exp (-msum)
        rw [Valuation.map_neg]
        change Valued.v ((y : K)⁻¹ * b0) ≤ WithZero.exp (-msum) at hscaledBall
        exact hscaledBall
      exact localIntAux_ball_mono_int hparam hneg
    have harg : -((y : K) * (-((y : K)⁻¹ * b0))) = b0 := by
      calc
        -((y : K) * (-((y : K)⁻¹ * b0))) = (y : K) * ((y : K)⁻¹ * b0) := by ring
        _ = ((y : K) * (y : K)⁻¹) * b0 := by ac_rfl
        _ = b0 := by rw [mul_inv_cancel₀ hy0]; simp
    have hnontriv : A.ψ v (-((y : K) * (-((y : K)⁻¹ * b0)))) ≠ 1 := by
      rw [harg]
      exact hψb0
    exact localIntAux_integral_fourier_shell_zero μ A y (-((y : K)⁻¹ * b0)) (shell n)
      (localIntAux_jacquetShell_compact v (-lidx n)).measurableSet (hShellPre n _ hb) F0
      (fun x hx => (hShellShift n x hx _ hb).1) hnontriv
  have hFourierZero {y : K}
      (hy : q ^ ((M : ℤ) + (d : ℤ) - lmin) < absFin v y) : fourier y = 0 := by
    have hzero (n : ℕ) : shellIntegral n y = 0 := by
      apply hShellIntegralZero n y
      have hpow : q ^ ((M : ℤ) + (d : ℤ) - lidx n) ≤
          q ^ ((M : ℤ) + (d : ℤ) - lmin) := by
        rw [zpow_le_zpow_iff_right₀ hq]
        have hl := hlower n
        dsimp [lidx, lmin] at *
        omega
      exact lt_of_le_of_lt hpow hy
    calc
      fourier y = ∑' n : ℕ, shellIntegral n y := hfourierSum y
      _ = ∑' n : ℕ, (0 : T.V) := tsum_congr fun n => hzero n
      _ = 0 := tsum_zero
  have hRotFormula (y : K) (hy : y ≠ 0) :
      rotatedCoord L T A μ s φ c y =
        ((absFin v y : ℂ) ^ ((1 : ℂ) / 3)) *
          c (T.σa (Units.mk0 y hy)⁻¹ (fourier y)) := by
    have hAbs : absFin v (Units.mk0 y hy : Kˣ) = absFin v y := rfl
    have hUnit : ((Units.mk0 y hy : Kˣ) : K) = y := rfl
    unfold rotatedCoord
    rw [dif_pos hy]
    calc
      c (jacquet L A μ (rtr (L.a (Units.mk0 y hy) * L.w) f)) =
      c (((absFin v (Units.mk0 y hy) : ℂ) ^ ((1 : ℂ) / 2 - s)) •
            T.σa (Units.mk0 y hy)⁻¹
              (∫ x, A.ψ v (-((y : K) * x)) •
                bigCell L T s φ (L.nbar (Multiplicative.ofAdd x)) ∂μ.μ)) := by
          change c (jacquet L A μ (rtr (L.a (Units.mk0 y hy) * L.w)
            (bigCell L T s φ))) = _
          rw [jacquet_rotated L T A μ s (by norm_num [s]) φ hφ hc (Units.mk0 y hy)]
          rw [hUnit]
      _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 - s)) *
            c (T.σa (Units.mk0 y hy)⁻¹
              (∫ x, A.ψ v (-((y : K) * x)) •
                bigCell L T s φ (L.nbar (Multiplicative.ofAdd x)) ∂μ.μ)) := by
          rw [map_smul, smul_eq_mul, hAbs]
      _ = ((absFin v y : ℂ) ^ ((1 : ℂ) / 3)) *
            c (T.σa (Units.mk0 y hy)⁻¹ (fourier y)) := by
          have hexp : (1 : ℂ) / 2 - s = (1 : ℂ) / 3 := by norm_num [s]
          have hInt :
              (∫ x, A.ψ v (-((y : K) * x)) •
                bigCell L T s φ (L.nbar (Multiplicative.ofAdd x)) ∂μ.μ) = fourier y := rfl
          rw [hexp, hInt]
  have hcut : ∃ C : ℝ, ∀ y : K, C < absFin v y →
      rotatedCoord L T A μ s φ c y = 0 := by
    let C : ℝ := q ^ ((M : ℤ) + (d : ℤ) - lmin)
    have hCpos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, ?_⟩
    intro y hy
    by_cases hy0 : y = 0
    · simp [rotatedCoord, hy0]
    · rw [hRotFormula y hy0]
      have hzero : fourier y = 0 := hFourierZero (by simpa [C] using hy)
      simp [hzero]
  obtain ⟨Cσ, hCσ, hσbound⟩ := localIntAux_torus_sigma_uniform_bound T
  let cCLM : T.V →L[ℂ] ℂ := ⟨c, LinearMap.continuous_of_finiteDimensional c⟩
  let J : ℝ := ∫ x, ‖F0 x‖ ∂μ.μ
  let Csmall : ℝ := ‖cCLM‖ * Cσ * J
  have hJ : 0 ≤ J := by dsimp [J]; exact integral_nonneg fun x => norm_nonneg _
  have hCsmall : 0 ≤ Csmall := by
    dsimp [Csmall]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hCσ) hJ
  have hFourierNorm (y : K) : ‖fourier y‖ ≤ J := by
    dsimp [fourier]
    calc
      ‖∫ x, kernel y x ∂μ.μ‖ ≤ ∫ x, ‖kernel y x‖ ∂μ.μ := norm_integral_le_integral_norm _
      _ = J := by
        dsimp [J]
        apply integral_congr_ae
        filter_upwards [] with x
        change ‖A.ψ v (-((y : K) * x)) • F0 x‖ = ‖F0 x‖
        rw [norm_smul, localIntAux_addChar_norm_one (v := v) A (-((y : K) * x)), one_mul]
  have hsmall : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : K, y ≠ 0 → absFin v y ≤ 1 →
      ‖rotatedCoord L T A μ s φ c y‖ ≤ C * absFin v y ^ (1 / 3 : ℝ) := by
    refine ⟨Csmall, hCsmall, ?_⟩
    intro y hy hyq
    rw [hRotFormula y hy]
    have hpos : 0 < absFin v y := absFin_pos hy
    have hscalarNorm :
        ‖((absFin v y : ℝ) : ℂ) ^ ((1 : ℂ) / 3)‖ = absFin v y ^ (1 / 3 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have hop (z : T.V) : ‖cCLM z‖ ≤ ‖cCLM‖ * ‖z‖ := cCLM.le_opNorm z
    have hvector :
        ‖cCLM (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ ≤ ‖cCLM‖ * (Cσ * J) := by
      calc
        ‖cCLM (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ ≤
            ‖cCLM‖ * ‖T.σa (Units.mk0 y hy)⁻¹ (fourier y)‖ := hop _
        _ ≤ ‖cCLM‖ * (Cσ * ‖fourier y‖) :=
            mul_le_mul_of_nonneg_left (hσbound _ _) (norm_nonneg _)
        _ ≤ ‖cCLM‖ * (Cσ * J) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left (hFourierNorm y) hCσ
            · exact norm_nonneg _
    have hvector' :
        ‖cCLM (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ ≤ Csmall := by
      simpa [Csmall, mul_assoc] using hvector
    have hnormmap :
        ‖c (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ =
          ‖cCLM (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ := rfl
    calc
      ‖((absFin v y : ℝ) : ℂ) ^ ((1 : ℂ) / 3) *
          c (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ =
          absFin v y ^ (1 / 3 : ℝ) *
            ‖cCLM (T.σa (Units.mk0 y hy)⁻¹ (fourier y))‖ := by
              rw [norm_mul, hscalarNorm, hnormmap]
      _ ≤ absFin v y ^ (1 / 3 : ℝ) * Csmall :=
            mul_le_mul_of_nonneg_left hvector' (Real.rpow_nonneg hpos.le _)
      _ = Csmall * absFin v y ^ (1 / 3 : ℝ) := by ring
  have hmuOne : muThree D (1 : rootsOfUnity 6 F) = 1 := by
    apply rootsOfUnity.coe_injective
    simp [muThree]
  have hlocal : ∀ y0 : K, y0 ≠ 0 →
      ∃ U : Set K, IsOpen U ∧ y0 ∈ U ∧ ∀ y ∈ U,
        rotatedCoord L T A μ s φ c y = rotatedCoord L T A μ s φ c y0 := by
    intro y0 hy0
    obtain ⟨k0, hk0⟩ := localIntAux_jacquetShell_cover v hy0
    let l0 : ℤ := -k0
    have hval0 : Valued.v y0 = WithZero.exp l0 := by
      simpa [l0] using localIntAux_jacquetShell_valuation v k0 hk0
    have hrad0 : absFin v y0 = q ^ l0 := by
      simpa [q, l0] using localIntAux_jacquetShell_mem_radius v k0 hk0
    let E : ℤ := (M : ℤ) + (d : ℤ) - l0
    let N : ℕ := if lmin ≤ E then Int.toNat (E - lmin + 1) else 0
    have hNtail (n : ℕ) (hn : N ≤ n) : E < lidx n := by
      by_cases h : lmin ≤ E
      · have hNcast : (N : ℤ) = E - lmin + 1 := by
          dsimp [N]
          rw [if_pos h]
          exact Int.toNat_of_nonneg (by omega)
        dsimp [lidx]
        omega
      · have hlt : E < lmin := by omega
        have hi := hlower n
        omega
    have hfourierFinite (y : K) (hyRad : absFin v y = q ^ l0) :
        fourier y = ∑ n ∈ Finset.range N, shellIntegral n y := by
      have hsum :
          (∑' n : ℕ, shellIntegral n y) = ∑ n ∈ Finset.range N, shellIntegral n y := by
        apply tsum_eq_sum (s := Finset.range N)
        intro n hn
        have hnN : N ≤ n := by
          by_contra hlt
          exact hn (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
        have hli := hNtail n hnN
        have hpow : q ^ ((M : ℤ) + (d : ℤ) - lidx n) < q ^ l0 := by
          apply (zpow_lt_zpow_iff_right₀ hq).mpr
          dsimp [E] at hli ⊢
          omega
        have hyShellBound : q ^ ((M : ℤ) + (d : ℤ) - lidx n) < absFin v y := by
          rw [hyRad]
          exact hpow
        exact hShellIntegralZero n y hyShellBound
      exact (hfourierSum y).trans hsum
    let Dloc : ℤ := max (1 - l0)
      (max ((M : ℤ) - l0) (lmin + (N : ℤ) - 1 - (d : ℤ)))
    have hD1 : 1 - l0 ≤ Dloc := le_max_left _ _
    have hDM : (M : ℤ) - l0 ≤ Dloc := le_trans (le_max_left _ _) (le_max_right _ _)
    have hDFour : lmin + (N : ℤ) - 1 - (d : ℤ) ≤ Dloc :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    let U : Set K := {y | y - y0 ∈ ball v Dloc}
    have hUopen : IsOpen U := by
      dsimp [U]
      exact (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage
        (continuous_id.sub continuous_const)
    have hy0U : y0 ∈ U := by
      change y0 - y0 ∈ ball v Dloc
      rw [sub_self]
      change Valued.v (0 : K) ≤ WithZero.exp (-Dloc)
      rw [show Valued.v (0 : K) = 0 by simp]
      exact (WithZero.exp_pos).le
    refine ⟨U, hUopen, hy0U, ?_⟩
    intro y hyU
    let δ : K := y - y0
    have hδ : δ ∈ ball v Dloc := by simpa [U, δ] using hyU
    have hyEq : y = y0 + δ := by dsimp [δ]; abel
    have hδVal : Valued.v δ < Valued.v y0 := by
      have hδball : Valued.v δ ≤ WithZero.exp (-Dloc) := by
        change Valued.v δ ≤ WithZero.exp (-Dloc) at hδ
        exact hδ
      have hle : WithZero.exp (-Dloc) ≤ WithZero.exp (l0 - 1) :=
        WithZero.exp_le_exp.mpr (by have := hD1; omega)
      have hlt : WithZero.exp (l0 - 1) < WithZero.exp l0 :=
        WithZero.exp_lt_exp.mpr (by omega)
      rw [hval0]
      exact (hδball.trans hle).trans_lt hlt
    have hvalAdd : Valued.v (y0 + δ) = Valued.v y0 := by
      have h := Valuation.map_add_eq_of_lt_right
        (v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ))))
        (x := δ) (y := y0) hδVal
      simpa [add_comm] using h
    have hvalY : Valued.v y = Valued.v y0 := by
      calc
        Valued.v y = Valued.v (y0 + δ) := by rw [hyEq]
        _ = Valued.v y0 := hvalAdd
    have hyne : y ≠ 0 := by
      intro hzero
      have hvalZero : Valued.v (0 : K) = Valued.v y0 := by simpa [hzero] using hvalY
      rw [show Valued.v (0 : K) = 0 by simp, hval0] at hvalZero
      exact WithZero.exp_ne_zero hvalZero.symm
    have hradAdd : absFin v (y0 + δ) = absFin v y0 := by
      unfold absFin
      rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v),
        dif_pos (HeightOneSpectrum.absNorm_ne_zero v), hvalAdd]
    have hradY : absFin v y = q ^ l0 := by
      calc
        absFin v y = absFin v y0 := by rw [hyEq]; exact hradAdd
        _ = q ^ l0 := hrad0
    have hFourierEq : fourier y = fourier y0 := by
      rw [hfourierFinite y hradY, hfourierFinite y0 hrad0]
      apply Finset.sum_congr rfl
      intro n hn
      have hnlt : n < N := Finset.mem_range.mp hn
      have hidxBound : (lidx n : ℤ) - (d : ℤ) ≤
          lmin + (N : ℤ) - 1 - (d : ℤ) := by
        dsimp [lidx, lmin]
        omega
      have hδupper : δ ∈ ball v (lmin + (N : ℤ) - 1 - (d : ℤ)) :=
        localIntAux_ball_mono_int hDFour hδ
      have hδn : δ ∈ ball v ((lidx n : ℤ) - (d : ℤ)) :=
        localIntAux_ball_mono_int hidxBound hδupper
      rw [hyEq]
      exact hShellIntegralLocallyConstant n y0 δ hδn
    let Y0 : Kˣ := Units.mk0 y0 hy0
    let Y : Kˣ := Units.mk0 y hyne
    let u : Kˣ := Y * Y0⁻¹
    have hY0val : (Y0 : K) = y0 := rfl
    have hYval : (Y : K) = y := rfl
    have hUminus : (u : K) - 1 = δ * (Y0⁻¹ : K) := by
      dsimp [u]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [hYval, hY0val, hyEq]
      calc
        (y0 + δ) * y0⁻¹ - 1 = y0 * y0⁻¹ + δ * y0⁻¹ - 1 := by rw [add_mul]
        _ = δ * y0⁻¹ := by rw [mul_inv_cancel₀ hy0]; ring
    have hY0invBall : (Y0⁻¹ : K) ∈ ball v l0 := by
      change Valued.v (Y0⁻¹ : K) ≤ WithZero.exp (-l0)
      rw [show Valued.v (Y0⁻¹ : K) = (Valued.v (Y0 : K))⁻¹ by simp,
        hY0val, hval0]
      simp
    have hrel : δ * (Y0⁻¹ : K) ∈ ball v (M : ℤ) := by
      have h := localIntAux_jacquet_ball_mul hδ hY0invBall
      have hparam : (M : ℤ) ≤ Dloc + l0 := by have := hDM; omega
      exact localIntAux_ball_mono_int hparam (by simpa [add_comm] using h)
    have huNear : (u : K) - 1 ∈ ball v (M : ℤ) := by rw [hUminus]; exact hrel
    have hUminusVal : Valued.v ((u : K) - 1) < 1 := by
      have hball : Valued.v ((u : K) - 1) ≤ WithZero.exp (-(M : ℤ)) := by
        change Valued.v ((u : K) - 1) ≤ WithZero.exp (-(M : ℤ)) at huNear
        exact huNear
      have hlt : WithZero.exp (-(M : ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        exact neg_lt_zero.mpr (show (0 : ℤ) < (M : ℤ) by exact_mod_cast hMpos)
      exact lt_of_le_of_lt hball hlt
    have huVal : Valued.v (u : K) = 1 := by
      have h := Valuation.map_add_eq_of_lt_right
        (v := (Valued.v : Valuation K (WithZero (Multiplicative ℤ))))
        (x := (u : K) - 1) (y := (1 : K)) (by simpa using hUminusVal)
      have hiden : (u : K) = ((u : K) - 1) + 1 := by ring
      rw [hiden]
      simpa [sub_add_cancel] using h
    have huInvVal : Valued.v ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [show Valued.v ((u⁻¹ : Kˣ) : K) = (Valued.v (u : K))⁻¹ by simp, huVal]
      simp
    have huInvBall0 : ((u⁻¹ : Kˣ) : K) ∈ ball v (0 : ℤ) := by
      change Valued.v ((u⁻¹ : Kˣ) : K) ≤ WithZero.exp (-(0 : ℤ))
      rw [huInvVal]
      simp
    have hInvId : ((u⁻¹ : Kˣ) : K) - 1 =
        -(((u : K) - 1) * ((u⁻¹ : Kˣ) : K)) := by
      simp only [Units.val_inv_eq_inv_val]
      change (u : K)⁻¹ - 1 = -(((u : K) - 1) * (u : K)⁻¹)
      calc
        (u : K)⁻¹ - 1 = (u : K)⁻¹ - (u : K)⁻¹ * (u : K) := by
          rw [inv_mul_cancel₀ u.ne_zero]
        _ = -(((u : K) - 1) * (u : K)⁻¹) := by ring
    have hInvDelta : -(((u : K) - 1) * ((u⁻¹ : Kˣ) : K)) ∈ ball v (M : ℤ) := by
      have hprod := localIntAux_jacquet_ball_mul huNear huInvBall0
      have hprod' : ((u : K) - 1) * ((u⁻¹ : Kˣ) : K) ∈ ball v (M : ℤ) := by
        simpa using hprod
      change Valued.v (-(((u : K) - 1) * ((u⁻¹ : Kˣ) : K))) ≤ WithZero.exp (-(M : ℤ))
      rw [Valuation.map_neg]
      change Valued.v (((u : K) - 1) * ((u⁻¹ : Kˣ) : K)) ≤ WithZero.exp (-(M : ℤ)) at hprod'
      exact hprod'
    have huInvNear : ((u⁻¹ : Kˣ) : K) - 1 ∈ ball v (mT : ℤ) := by
      rw [hInvId]
      exact localIntAux_ball_mono_int (show (mT : ℤ) ≤ (M : ℤ) by exact_mod_cast hMmT) hInvDelta
    obtain ⟨a, ha⟩ := hsix u (localIntAux_ball_mono_int (show (m6 : ℤ) ≤ (M : ℤ) by exact_mod_cast hMm6) huNear)
    have huInvSix : ∃ a' : Kˣ, u⁻¹ = a' ^ 6 := by
      refine ⟨a⁻¹, ?_⟩
      rw [ha]
      group
    have hσuInv : T.σa u⁻¹ = LinearMap.id := hσsmooth u⁻¹ huInvNear
    have hHilbOpp : H.hilb v u⁻¹ (Y0⁻¹) = 1 :=
      H.sixth_power v u⁻¹ (Y0⁻¹) huInvSix
    have hHilb : H.hilb v (Y0⁻¹) u⁻¹ = 1 := by
      have h := H.skew v (Y0⁻¹) u⁻¹
      rw [hHilbOpp] at h
      simpa using h
    have hσmul := T.σa_mul (Y0⁻¹) u⁻¹
    rw [hσuInv, hHilb, hmuOne] at hσmul
    have hσmap : T.σa (Y0⁻¹) = T.σa (Y0⁻¹ * u⁻¹) := by simpa using hσmul
    have hYrel : Y = u * Y0 := by dsimp [u]; group
    have hYinv : Y⁻¹ = Y0⁻¹ * u⁻¹ := by rw [hYrel]; group
    have hσeq : T.σa Y⁻¹ = T.σa (Y0⁻¹) := by
      rw [hYinv]
      simpa [mul_comm] using hσmap.symm
    have hRotEq : rotatedCoord L T A μ s φ c y =
        rotatedCoord L T A μ s φ c y0 := by
      calc
        rotatedCoord L T A μ s φ c y =
            ((absFin v y : ℂ) ^ ((1 : ℂ) / 3)) *
              c (T.σa Y⁻¹ (fourier y)) := hRotFormula y hyne
        _ = ((absFin v y0 : ℂ) ^ ((1 : ℂ) / 3)) *
              c (T.σa (Y0⁻¹) (fourier y0)) := by rw [hradY, hrad0, hσeq, hFourierEq]
        _ = rotatedCoord L T A μ s φ c y0 := (hRotFormula y0 hy0).symm
    exact hRotEq
  rcases hsmall with ⟨Cval, hCval, hbound⟩
  exact ⟨hlocal, hcut, ⟨Cval, hbound⟩⟩


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
