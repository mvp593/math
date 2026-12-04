import ArtinPrimitiveRoots.Theta.LocalIntFin21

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

def localIntAux_sphericalOuterShell (n : ℕ) : Set (v.adicCompletion F) :=
  localIntAux_jacquetShell v (-((n : ℤ) + 1))

theorem localIntAux_sphericalOuterShell_pairwise :
    Pairwise fun i j : ℕ => Disjoint (localIntAux_sphericalOuterShell (F := F) (v := v) i)
      (localIntAux_sphericalOuterShell (F := F) (v := v) j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hvi : Valued.v x = WithZero.exp ((i : ℤ) + 1) := by
    simpa [localIntAux_sphericalOuterShell] using
      (localIntAux_jacquetShell_valuation v (-((i : ℤ) + 1)) hxi)
  have hvj : Valued.v x = WithZero.exp ((j : ℤ) + 1) := by
    simpa [localIntAux_sphericalOuterShell] using
      (localIntAux_jacquetShell_valuation v (-((j : ℤ) + 1)) hxj)
  have hidx : (i : ℤ) + 1 = (j : ℤ) + 1 :=
    WithZero.exp_inj.mp (hvi.symm.trans hvj)
  have hij' : i = j := by exact_mod_cast (by omega : (i : ℤ) = (j : ℤ))
  exact hij hij'

theorem localIntAux_sphericalOuterShell_cover :
    (⋃ n : ℕ, localIntAux_sphericalOuterShell (F := F) (v := v) n) =
      (ball v 0)ᶜ := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    have hval := localIntAux_jacquetShell_valuation v (-((n : ℤ) + 1)) (by simpa [localIntAux_sphericalOuterShell] using hn)
    have hxball : x ∉ ball v 0 := by
      intro hxball
      have hle : Valued.v x ≤ WithZero.exp (0 : ℤ) := by simpa [ball] using hxball
      rw [hval] at hle
      have hnle : (n : ℤ) + 1 ≤ 0 := WithZero.exp_le_exp.mp hle
      omega
    exact hxball
  · intro hx
    have hnot : ¬ Valued.v x ≤ WithZero.exp (0 : ℤ) := by
      intro hxval
      apply hx
      change Valued.v x ≤ WithZero.exp (0 : ℤ)
      exact hxval
    have hx0 : x ≠ 0 := by
      intro hxzero
      apply hx
      subst x
      change Valued.v (0 : v.adicCompletion F) ≤ WithZero.exp (0 : ℤ)
      simp
    obtain ⟨k, hk⟩ := localIntAux_jacquetShell_cover v hx0
    have hval := localIntAux_jacquetShell_valuation v k hk
    have hlt : WithZero.exp (0 : ℤ) < WithZero.exp (-k) := by
      have hlt' : WithZero.exp (0 : ℤ) < Valued.v x := lt_of_not_ge hnot
      rw [hval] at hlt'
      exact hlt'
    have hpos : 0 < -k := WithZero.exp_lt_exp.mp hlt
    let n : ℕ := Int.toNat (-k - 1)
    have hn0 : 0 ≤ -k - 1 := by omega
    have hncast : (n : ℤ) = -k - 1 := Int.toNat_of_nonneg hn0
    have hkEq : k = -((n : ℤ) + 1) := by omega
    apply Set.mem_iUnion.mpr ⟨n, ?_⟩
    simpa [localIntAux_sphericalOuterShell, hkEq] using hk

set_option maxHeartbeats 5000000 in
theorem localIntAux_intertwine_spherical_at_one
    (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (s : ℂ) (hs : 0 < s.re) (f : L.L → T.V) (hf : IsSection L T s f)
    (h1 : f 1 = B.e 0) (hK : ∀ g, ∀ k ∈ τ.Kmax, f (g * k) = f g) :
    intertwine L μ f 1 = cv v s • B.e 0 := by
  classical
  let K := v.adicCompletion F
  let G : K → T.V := fun x => f (L.w * L.n (Multiplicative.ofAdd x))
  let shell : ℕ → Set K := localIntAux_sphericalOuterShell (F := F) (v := v)
  let A : ℕ → T.V := fun n => ∫ x in shell n, G x ∂μ.μ
  let a : ℂ := 1 - (qv v : ℂ)⁻¹
  let r : ℂ := (qv v : ℂ) ^ (-6 * s)
  have hGint : Integrable G μ.μ := by
    simpa [G] using localIntAux_section_intertwine_integrable L T μ s hs f hf 1
  have hballMeas : MeasurableSet (ball v 0) := (localIntAux_ball_isCompact v 0).measurableSet
  have hGball (x : K) (hx : x ∈ ball v 0) : G x = B.e 0 := by
    have hxO : x ∈ v.adicCompletionIntegers F := by
      have hx' : x ∈ (ball v 0 : Set K) := hx
      rw [localIntAux_ball_zero_eq_integerRing] at hx'
      exact hx'
    have hmem : L.w * L.n (Multiplicative.ofAdd x) ∈ τ.Kmax :=
      τ.Kmax.mul_mem τ.w_mem (τ.n_mem x hxO)
    calc
      G x = f (1 * (L.w * L.n (Multiplicative.ofAdd x))) := by simp [G]
      _ = f 1 := hK 1 _ hmem
      _ = B.e 0 := h1
  have hballIntegral :
      ∫ x in ball v 0, G x ∂μ.μ = B.e 0 := by
    calc
      (∫ x in ball v 0, G x ∂μ.μ) =
          ∫ x in ball v 0, (fun _ : K => B.e 0) x ∂μ.μ := by
            apply setIntegral_congr_fun hballMeas
            intro x hx
            exact hGball x hx
      _ = μ.μ.real (ball v 0) • B.e 0 := setIntegral_const _
      _ = B.e 0 := by rw [localIntAux_ball_zero_real_measure]; simp
  have hshellMeas (n : ℕ) : MeasurableSet (shell n) := by
    exact (localIntAux_jacquetShell_compact v (-((n : ℤ) + 1))).measurableSet
  have hshellCover : (⋃ n : ℕ, shell n) = (ball v 0)ᶜ := by
    simpa [shell] using localIntAux_sphericalOuterShell_cover (F := F) (v := v)
  have hGunion : IntegrableOn G (⋃ n : ℕ, shell n) μ.μ := by
    exact hGint.integrableOn.mono_set (Set.subset_univ _)
  have hseries : HasSum A (∫ x in (ball v 0)ᶜ, G x ∂μ.μ) := by
    rw [← hshellCover]
    exact hasSum_integral_iUnion hshellMeas localIntAux_sphericalOuterShell_pairwise hGunion
  have hcompsum : (∑' n : ℕ, A n) = ∫ x in (ball v 0)ᶜ, G x ∂μ.μ :=
    hseries.tsum_eq
  have htotal : intertwine L μ f 1 = B.e 0 + ∑' n : ℕ, A n := by
    have hsplit := integral_add_compl hballMeas hGint
    calc
      intertwine L μ f 1 = ∫ x, G x ∂μ.μ := by simp [intertwine, G]
      _ = (∫ x in ball v 0, G x ∂μ.μ) +
            ∫ x in (ball v 0)ᶜ, G x ∂μ.μ := hsplit.symm
      _ = B.e 0 + ∑' n : ℕ, A n := by rw [hballIntegral, hcompsum]
  have hAdiv (n : ℕ) (hn : 3 ∣ n + 1) :
      A n = (a * (qv v : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℂ) * s)) • B.e 0 := by
    have h := localIntAux_spherical_divisible_shell_integral L τ T B μ hv s hs f hf h1 hK
      (n + 1) (by omega) hn
    simpa [A, shell, G, a, localIntAux_sphericalOuterShell] using h
  have hAzero (n : ℕ) (hn : ¬ 3 ∣ n + 1) : A n = 0 := by
    simpa [A, shell, G, localIntAux_sphericalOuterShell] using
      localIntAux_spherical_nondivisible_shell_integral_zero L τ T B μ hv s hs f hf h1 hK
        (n + 1) (by omega) hn
  have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
  have hqC : (qv v : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hrec (n : ℕ) : A (n + 3) = r • A n := by
    by_cases hdiv : 3 ∣ n + 1
    · have hdivKeep := hdiv
      obtain ⟨j, hj⟩ := hdiv
      have hdiv' : 3 ∣ (n + 3) + 1 := ⟨j + 1, by omega⟩
      rw [hAdiv (n + 3) hdiv', hAdiv n hdivKeep]
      have hexp : -2 * (((n + 3) + 1 : ℕ) : ℂ) * s =
          (-6 * s) + (-2 * ((n + 1 : ℕ) : ℂ) * s) := by push_cast; ring
      have hpow : (qv v : ℂ) ^ (-2 * (((n + 3) + 1 : ℕ) : ℂ) * s) =
          r * (qv v : ℂ) ^ (-2 * ((n + 1 : ℕ) : ℂ) * s) := by
        dsimp [r]
        rw [hexp, Complex.cpow_add _ _ hqC]
      rw [smul_smul]
      congr 1
      rw [hpow]
      ring
    · have hdiv' : ¬ 3 ∣ (n + 3) + 1 := by
        intro hn'
        obtain ⟨j, hj⟩ := hn'
        have hjpos : 0 < j := by omega
        have hprev : n + 1 = 3 * (j - 1) := by omega
        exact hdiv ⟨j - 1, hprev⟩
      rw [hAzero (n + 3) hdiv', hAzero n hdiv]
      simp
  have hsumSplit := hseries.summable.sum_add_tsum_nat_add 3
  have htail : (∑' n : ℕ, A (n + 3)) = r • ∑' n : ℕ, A n := by
    calc
      (∑' n : ℕ, A (n + 3)) = ∑' n : ℕ, r • A n := by
        apply tsum_congr
        intro n
        exact hrec n
      _ = r • ∑' n : ℕ, A n := tsum_const_smul'' r
  have hA0 : A 0 = 0 := hAzero 0 (by norm_num)
  have hA1 : A 1 = 0 := hAzero 1 (by norm_num)
  have hA2 : A 2 = (a * r) • B.e 0 := by
    have h := hAdiv 2 (by norm_num)
    have hexp : -2 * ((2 + 1 : ℕ) : ℂ) * s = -6 * s := by push_cast; ring
    rw [hexp] at h
    simpa [a, r] using h
  have hfirst : (∑ n ∈ Finset.range 3, A n) = (a * r) • B.e 0 := by
    simp [Finset.sum_range_succ, hA0, hA1, hA2]
  have hsumEq : (∑' n : ℕ, A n) = (a * r) • B.e 0 +
      r • (∑' n : ℕ, A n) := by
    calc
      (∑' n : ℕ, A n) = (∑ n ∈ Finset.range 3, A n) +
          ∑' n : ℕ, A (n + 3) := hsumSplit.symm
      _ = (a * r) • B.e 0 + r • (∑' n : ℕ, A n) := by rw [hfirst, htail]
  have hrnorm : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    have hre : (-6 * s).re = -6 * s.re := by simp
    rw [hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg (qv_gt_one v) (by linarith)
  have hden : 1 - r ≠ 0 := by
    intro h
    have hrone : r = 1 := (sub_eq_zero.mp h).symm
    rw [hrone] at hrnorm
    norm_num at hrnorm
  have hsub : (1 - r) • (∑' n : ℕ, A n) = (a * r) • B.e 0 := by
    calc
      (1 - r) • (∑' n : ℕ, A n) =
      (∑' n : ℕ, A n) - r • (∑' n : ℕ, A n) := by rw [sub_smul, one_smul]
      _ = (a * r) • B.e 0 := by
        have h := congrArg (fun z : T.V => z - r • (∑' n : ℕ, A n)) hsumEq
        simpa [add_sub_cancel_right] using h
  have hsumValue : (∑' n : ℕ, A n) = (a * r / (1 - r)) • B.e 0 := by
    calc
      (∑' n : ℕ, A n) = (1 - r)⁻¹ • ((1 - r) • (∑' n : ℕ, A n)) := by
        rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
      _ = (1 - r)⁻¹ • ((a * r) • B.e 0) := by rw [hsub]
      _ = (a * r / (1 - r)) • B.e 0 := by
        rw [smul_smul, div_eq_mul_inv]
        congr 1
        ring
  have hpowNum : (qv v : ℂ) ^ (-1 - 6 * s) =
      (qv v : ℂ)⁻¹ * r := by
    dsimp [r]
    rw [show -1 - 6 * s = (-1) + (-6 * s) by ring, Complex.cpow_add _ _ hqC]
    simp [Complex.cpow_neg_one]
  have hcv : cv v s = 1 + a * r / (1 - r) := by
    unfold cv
    rw [hpowNum]
    dsimp [a]
    change (1 - (qv v : ℂ)⁻¹ * r) / (1 - r) =
      1 + ((1 - (qv v : ℂ)⁻¹) * r) / (1 - r)
    field_simp [hden]
    ring
  calc
    intertwine L μ f 1 = B.e 0 + ∑' n : ℕ, A n := htotal
    _ = (1 + a * r / (1 - r)) • B.e 0 := by
      rw [hsumValue]
      simp only [add_smul, one_smul]
    _ = cv v s • B.e 0 := by rw [hcv]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
