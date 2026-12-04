import ArtinPrimitiveRoots.Theta.LocalIntFin37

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

def localIntAux_localShellAnnulus (l : ℕ) : Set (v.adicCompletion F) :=
  (fun u : v.adicCompletion F =>
    ((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * u) ''
      localIntAux_localUnitShell v

theorem localIntAux_localShellAnnulus_isCompact (l : ℕ) : IsCompact (localIntAux_localShellAnnulus (v := v) l) := by
  unfold localIntAux_localShellAnnulus
  exact (localIntAux_localUnitShell_compact v).image (continuous_const.mul continuous_id)

theorem localIntAux_integral_localShellAnnulus (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : LocHaar v) (l : ℕ) (f : v.adicCompletion F → E) :
    ∫ x in localIntAux_localShellAnnulus (v := v) l, f x ∂μ.μ =
      absFin v (unifLoc v ^ (-(l : ℤ))) •
        ∫ u in localIntAux_localUnitShell v,
          f (((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * u)
            ∂μ.μ := by
  let a : (v.adicCompletion F)ˣ := unifLoc v ^ (-(l : ℤ))
  let ann := localIntAux_localShellAnnulus (v := v) l
  let g : v.adicCompletion F → E := ann.indicator f
  have hannMeas : MeasurableSet ann := (localIntAux_localShellAnnulus_isCompact (v := v) l).measurableSet
  have hshellMeas : MeasurableSet (localIntAux_localUnitShell v) := (localIntAux_localUnitShell_compact v).measurableSet
  have htrans (x : v.adicCompletion F) : g ((a : v.adicCompletion F) * x) =
      (localIntAux_localUnitShell v).indicator (fun u =>
        f ((a : v.adicCompletion F) * u)) x := by
    by_cases hx : x ∈ localIntAux_localUnitShell v
    · have hax : (a : v.adicCompletion F) * x ∈ ann := by
        exact ⟨x, hx, rfl⟩
      simp [g, ann, hax, hx]
    · have hax : (a : v.adicCompletion F) * x ∉ ann := by
        rintro ⟨y, hy, hEq⟩
        apply hx
        have hxy : y = x := by
          apply mul_left_cancel₀ (Units.ne_zero a)
          exact hEq
        simpa [hxy] using hy
      simp [g, ann, hax, hx]
  have hscale := LocHaar.integral_comp_mul μ a g
  have htransInt :
      ∫ x, g ((a : v.adicCompletion F) * x) ∂μ.μ =
        ∫ x in localIntAux_localUnitShell v, f ((a : v.adicCompletion F) * x) ∂μ.μ := by
    calc
      _ = ∫ x, (localIntAux_localUnitShell v).indicator
            (fun u => f ((a : v.adicCompletion F) * u)) x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact htrans x
      _ = _ := MeasureTheory.integral_indicator hshellMeas
  have hAnnInt : ∫ x, g x ∂μ.μ = ∫ x in ann, f x ∂μ.μ :=
    MeasureTheory.integral_indicator hannMeas
  have hsc_eq :
      ∫ x in localIntAux_localUnitShell v, f ((a : v.adicCompletion F) * x) ∂μ.μ =
        (absFin v a)⁻¹ • ∫ x in ann, f x ∂μ.μ := by
    calc
      _ = ∫ x, g ((a : v.adicCompletion F) * x) ∂μ.μ := htransInt.symm
      _ = (absFin v a)⁻¹ • ∫ x, g x ∂μ.μ := hscale
      _ = (absFin v a)⁻¹ • ∫ x in ann, f x ∂μ.μ := by rw [hAnnInt]
  have ha0 : absFin v (a : v.adicCompletion F) ≠ 0 :=
    ne_of_gt (absFin_pos (Units.ne_zero a))
  have hscaled : ∫ x in ann, f x ∂μ.μ =
      absFin v a • ∫ x in localIntAux_localUnitShell v, f ((a : v.adicCompletion F) * x) ∂μ.μ := by
    calc
      _ = absFin v a • ((absFin v a)⁻¹ • ∫ x in ann, f x ∂μ.μ) := by
        rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
      _ = _ := by rw [← hsc_eq]
  simpa [a] using hscaled

theorem localIntAux_localShellAnnulus_valuation (l : ℕ) (x : v.adicCompletion F) :
    x ∈ localIntAux_localShellAnnulus (v := v) l ↔ Valued.v x = WithZero.exp (l : ℤ) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change Valued.v (((unifLoc v ^ (-(l : ℤ)) : (v.adicCompletion F)ˣ) :
      v.adicCompletion F) * u) = WithZero.exp (l : ℤ)
    have hscale : Valued.v ((unifLoc v ^ (-(l : ℤ) : ℤ) : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) = WithZero.exp (l : ℤ) := by
      simpa using localIntAux_unifLoc_zpow_valuation (v := v) (-(l : ℤ))
    rw [map_mul, hscale]
    change Valued.v u = 1 at hu
    rw [hu, mul_one]
  · intro hx
    have hxne : x ≠ 0 := by
      intro hz
      rw [hz] at hx
      have hzero : (0 : WithZero (Multiplicative ℤ)) = WithZero.exp (l : ℤ) := by
        simpa using hx
      exact (Ne.symm (WithZero.exp_ne_zero : WithZero.exp (l : ℤ) ≠ 0)) hzero
    let xU : (v.adicCompletion F)ˣ := Units.mk0 x hxne
    let u : (v.adicCompletion F)ˣ := unifLoc v ^ (l : ℤ) * xU
    have huval : Valued.v (u : v.adicCompletion F) = 1 := by
      calc
        Valued.v (u : v.adicCompletion F) =
            Valued.v ((unifLoc v ^ (l : ℤ) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
              Valued.v (xU : v.adicCompletion F) := by simp [u]
        _ = WithZero.exp (-(l : ℤ)) * WithZero.exp (l : ℤ) := by
          rw [localIntAux_unifLoc_zpow_valuation, Units.val_mk0, hx]
        _ = 1 := by rw [← WithZero.exp_add]; simp
    refine ⟨u, huval, ?_⟩
    dsimp [u, xU]
    simp [mul_assoc]

theorem localIntAux_localShellAnnulus_pairwise_disjoint (M : ℕ) :
    Pairwise (fun l l' : Finset.Icc 1 M =>
      Disjoint (localIntAux_localShellAnnulus (v := v) l.1) (localIntAux_localShellAnnulus (v := v) l'.1)) := by
  intro l l' hne
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hval := (localIntAux_localShellAnnulus_valuation (v := v) l.1 x).mp hx
  have hval' := (localIntAux_localShellAnnulus_valuation (v := v) l'.1 x).mp hx'
  have hneq : (l.1 : ℤ) ≠ (l'.1 : ℤ) := by
    intro h
    apply hne
    apply Subtype.ext
    exact_mod_cast h
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have h : WithZero.exp (l.1 : ℤ) < WithZero.exp (l'.1 : ℤ) :=
      (WithZero.exp_lt_exp).mpr hlt
    have heq : WithZero.exp (l.1 : ℤ) = WithZero.exp (l'.1 : ℤ) := hval.symm.trans hval'
    rw [heq] at h
    exact (lt_irrefl _ h)
  · have h : WithZero.exp (l'.1 : ℤ) < WithZero.exp (l.1 : ℤ) :=
      (WithZero.exp_lt_exp).mpr hgt
    have heq : WithZero.exp (l'.1 : ℤ) = WithZero.exp (l.1 : ℤ) := hval'.symm.trans hval
    rw [heq] at h
    exact (lt_irrefl _ h)

theorem localIntAux_localShellAnnulus_partition (M : ℕ) :
    (v.adicCompletionIntegers F : Set (v.adicCompletion F)) ∪
      ⋃ l : Finset.Icc 1 M, localIntAux_localShellAnnulus (v := v) l.1 = ball v (-(M : ℤ)) := by
  ext x
  constructor
  · rintro (hxO | hxShell)
    · have hxVal : Valued.v x ≤ 1 := by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
        exact hxO
      have hbound : Valued.v x ≤ WithZero.exp (M : ℤ) := hxVal.trans (by
        rw [← WithZero.exp_zero]
        exact (WithZero.exp_le_exp).mpr (by omega))
      simpa [ball] using hbound
    · rcases Set.mem_iUnion.mp hxShell with ⟨l, hl⟩
      have hxVal := (localIntAux_localShellAnnulus_valuation (v := v) l.1 x).mp hl
      have hupper : l.1 ≤ M := (Finset.mem_Icc.mp l.property).2
      have hbound : Valued.v x ≤ WithZero.exp (M : ℤ) := by
        rw [hxVal]
        exact (WithZero.exp_le_exp).mpr (by exact_mod_cast hupper)
      simpa [ball] using hbound
  · intro hxBall
    have hxBallVal : Valued.v x ≤ WithZero.exp (M : ℤ) := by simpa [ball] using hxBall
    by_cases hxO : x ∈ v.adicCompletionIntegers F
    · exact Or.inl hxO
    · have hvalne : Valued.v x ≠ 0 := by
        intro hzero
        apply hxO
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, hzero]
        exact bot_le
      lift Valued.v x to ℤ using hvalne with n hn
      have hnPos : 1 ≤ n := by
        have hnnot : ¬WithZero.exp n ≤ 1 := by
          intro hnle
          apply hxO
          rw [HeightOneSpectrum.mem_adicCompletionIntegers]
          rw [← hn]
          exact hnle
        have hnnot' : ¬n ≤ 0 := by
          intro hnonpos
          apply hnnot
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]
          exact hnonpos
        omega
      have hnLe : n ≤ (M : ℤ) := by
        have h := hxBallVal
        exact (WithZero.exp_le_exp).mp h
      have hnonneg : 0 ≤ n := by omega
      have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnonneg
      have hnPosNat : 1 ≤ n.toNat := by
        have h : (1 : ℤ) ≤ (n.toNat : ℤ) := by simpa [hcast] using hnPos
        exact_mod_cast h
      have hnLeNat : n.toNat ≤ M := by
        have h' : (n.toNat : ℤ) ≤ (M : ℤ) := by simpa [hcast] using hnLe
        exact_mod_cast h'
      let l : Finset.Icc 1 M := ⟨n.toNat, Finset.mem_Icc.mpr ⟨hnPosNat, hnLeNat⟩⟩
      apply Or.inr
      refine Set.mem_iUnion.mpr ⟨l, ?_⟩
      apply (localIntAux_localShellAnnulus_valuation (v := v) l.1 x).2
      rw [hcast, hn]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
