import ArtinPrimitiveRoots.Theta.LocalIntFin35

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

/-- The terminal shell coefficient `I_{l-1,l}` (eq:app-shell-integrals, `l = e+1`). -/
def shellTerm (D : FieldData F) (A : AddCharData F) (v : FinPlace F) (l : ℕ) : ℂ :=
  if 3 ∣ l then -((qv v : ℂ)⁻¹) else (qv v : ℂ) ^ (-(1 / 2 : ℂ)) * gaussLoc D A v (-2 * (l : ℤ))

theorem localIntAux_localShellScalar_integral_tail_zero (D : FieldData F) (A : AddCharData F)
    (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (e l : ℕ) (hgt : e + 1 < l) :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ = 0 := by
  obtain ⟨t, ht, hψt⟩ := psi_conductor_unramified A v hd
  let scale : (v.adicCompletion F)ˣ := localIntAux_localShellScale e l
  let δ : v.adicCompletion F := ((scale⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) * t
  have hinvval : Valued.v ((scale⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp ((e : ℤ) - (l : ℤ)) := by
    calc
      Valued.v ((scale⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
          (Valued.v (scale : v.adicCompletion F))⁻¹ := by simp
      _ = (WithZero.exp ((l : ℤ) - (e : ℤ)))⁻¹ := by
        rw [show scale = localIntAux_localShellScale (v := v) e l from rfl,
          localIntAux_localShellScale_valuation]
      _ = WithZero.exp ((e : ℤ) - (l : ℤ)) := by
        rw [← WithZero.exp_neg]
        congr 1
        ring
  have hδball : δ ∈ ball v 1 := by
    change Valued.v t ≤ WithZero.exp 1 at ht
    change Valued.v δ ≤ WithZero.exp (-1 : ℤ)
    dsimp [δ]
    rw [map_mul, hinvval]
    calc
      WithZero.exp ((e : ℤ) - (l : ℤ)) * Valued.v t ≤
          WithZero.exp ((e : ℤ) - (l : ℤ)) * WithZero.exp 1 := by gcongr
      _ = WithZero.exp ((e : ℤ) - (l : ℤ) + 1) := by rw [← WithZero.exp_add]
      _ ≤ WithZero.exp (-1 : ℤ) := by
        exact (WithZero.exp_le_exp).mpr (by omega)
  have hcdelta : (scale : v.adicCompletion F) * δ = t := by
    dsimp [δ]
    simp [scale, mul_assoc]
  have hψneg : A.ψ v (-t) ≠ 1 := by
    intro h
    apply hψt
    have h' : (A.ψ v t)⁻¹ = 1 := by
      simpa only [AddChar.map_neg_eq_inv] using h
    exact inv_eq_one.mp h'
  let f : v.adicCompletion F → ℂ := localIntAux_localShellScalar D A e l
  have hsmeas : MeasurableSet (localIntAux_localUnitShell v) := (localIntAux_localUnitShell_compact v).measurableSet
  have hInd : (localIntAux_localUnitShell v).indicator f = f := by
    funext x
    by_cases hx : x ∈ localIntAux_localUnitShell v <;> simp [f, localIntAux_localShellScalar, hx]
  have hf : Integrable f μ.μ := by
    have hfi := localIntAux_localShellScalar_integrableOn D A μ hv e l
    rw [← hInd]
    exact hfi.integrable_indicator hsmeas
  have hpoint (x : v.adicCompletion F) :
      f (x + δ) = A.ψ v (-t) * f x := by
    have hphase : A.ψ v (-((scale : v.adicCompletion F) * (x + δ))) =
        A.ψ v (-((scale : v.adicCompletion F) * x)) * A.ψ v (-t) := by
      have harg : -((scale : v.adicCompletion F) * (x + δ)) =
          -((scale : v.adicCompletion F) * x) + -t := by
        rw [mul_add, hcdelta]
        ring
      rw [harg, (A.ψ v).map_add_eq_mul]
    by_cases hx : x ∈ localIntAux_localUnitShell v
    · have hxplus : x + δ ∈ localIntAux_localUnitShell v := (localIntAux_localUnitShell_add_ball δ hδball x).2 hx
      have hχ := localIntAux_localChiPowerField_eq_of_ball_diff D hv (-2 * (l : ℤ)) x
        (x + δ) hx hxplus (by simpa using hδball)
      simp only [f, localIntAux_localShellScalar, dif_pos hxplus, dif_pos hx]
      rw [hχ, hphase]
      ring
    · have hxplus : x + δ ∉ localIntAux_localUnitShell v := by
        intro hxplus
        exact hx ((localIntAux_localUnitShell_add_ball δ hδball x).1 hxplus)
      simp [f, localIntAux_localShellScalar, hx, hxplus]
  have hshift : (∫ x, f (x + δ) ∂μ.μ) = ∫ x, f x ∂μ.μ := by
    simpa [add_comm] using integral_add_left_eq_self (μ := μ.μ) f δ
  have hlinear : (∫ x, f (x + δ) ∂μ.μ) = A.ψ v (-t) * ∫ x, f x ∂μ.μ := by
    calc
      _ = ∫ x, A.ψ v (-t) * f x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint x
      _ = _ := by rw [integral_const_mul]
  let J : ℂ := ∫ x, f x ∂μ.μ
  have hJ : J = A.ψ v (-t) * J := by
    calc
      J = ∫ x, f (x + δ) ∂μ.μ := hshift.symm
      _ = A.ψ v (-t) * ∫ x, f x ∂μ.μ := hlinear
      _ = A.ψ v (-t) * J := rfl
  have hmul : (A.ψ v (-t) - 1) * J = 0 := by
    calc
      _ = A.ψ v (-t) * J - J := by ring
      _ = J - J := by rw [hJ.symm]
      _ = 0 := sub_self _
  have hJzero : J = 0 := by
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact (hψneg (sub_eq_zero.mp hzero)).elim
    · exact hzero
  have hset : J = ∫ x in localIntAux_localUnitShell v, f x ∂μ.μ := by
    dsimp [J]
    calc
      ∫ x, f x ∂μ.μ = ∫ x, (localIntAux_localUnitShell v).indicator f x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact (congrFun hInd x).symm
      _ = ∫ x in localIntAux_localUnitShell v, f x ∂μ.μ := MeasureTheory.integral_indicator hsmeas
  rw [← hset]
  exact hJzero

theorem localIntAux_localShellScalar_integral_cases (D : FieldData F) (A : AddCharData F)
    (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (e l : ℕ)
    [Fintype (𝓞 F ⧸ v.asIdeal)] :
    ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ =
      if l ≤ e then (if 3 ∣ l then ((1 - (qv v)⁻¹ : ℝ) : ℂ) else 0)
      else if l = e + 1 then shellTerm D A v l else 0 := by
  classical
  by_cases hle : l ≤ e
  · have hphase (x : v.adicCompletion F) (hx : x ∈ localIntAux_localUnitShell v) :
        A.ψ v (-((localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * x)) = 1 := by
      have hxval : Valued.v x = 1 := hx
      have hscale := localIntAux_localShellScale_valuation (v := v) e l
      have hprod : (localIntAux_localShellScale (v := v) e l : v.adicCompletion F) * x ∈
          v.adicCompletionIntegers F := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        rw [map_mul, hscale, hxval, mul_one]
        rw [← WithZero.exp_zero]
        exact (WithZero.exp_le_exp).mpr (by omega)
      exact A.integral v _ ((v.adicCompletionIntegers F).neg_mem _ hprod)
    have hI :
        ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e l x ∂μ.μ =
          ∫ x in localIntAux_localUnitShell v, localIntAux_localChiPowerField D (-2 * (l : ℤ)) x ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (localIntAux_localUnitShell_compact v).measurableSet] with x hx
      simp only [localIntAux_localShellScalar, dif_pos hx]
      rw [hphase x hx]
      simp
    rw [if_pos hle, hI, localIntAux_localUnitShell_chiPower_integral D μ hv l]
    by_cases h3 : 3 ∣ l <;> simp [h3]
  · by_cases heq : l = e + 1
    · subst l
      have hscale : localIntAux_localShellScale (v := v) e (e + 1) = (unifLoc v)⁻¹ := by
        change unifLoc v ^ ((e : ℤ) - ((e + 1 : ℕ) : ℤ)) = (unifLoc v)⁻¹
        have hexp : (e : ℤ) - ((e + 1 : ℕ) : ℤ) = -1 := by omega
        rw [hexp]
        simp
      have hI :
          ∫ x in localIntAux_localUnitShell v, localIntAux_localShellScalar D A e (e + 1) x ∂μ.μ =
            ∫ x in localIntAux_localUnitShell v, localIntAux_localTerminalScalar D A (e + 1) x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (localIntAux_localUnitShell_compact v).measurableSet] with x hx
        simp only [localIntAux_localShellScalar, localIntAux_localTerminalScalar, dif_pos hx]
        rw [hscale]
      have hterminal := localIntAux_localTerminalScalar_integral_gauss D A μ hv (e + 1)
      have hqpos : 0 < qv v := lt_trans zero_lt_one (qv_gt_one v)
      have hqne : (qv v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
      have hhalf : (qv v : ℂ) ^ (-(1 / 2 : ℂ)) *
          (qv v : ℂ) ^ (-(1 / 2 : ℂ)) = (qv v : ℂ)⁻¹ := by
        calc
          _ = (qv v : ℂ) ^ (-(1 / 2 : ℂ) + -(1 / 2 : ℂ)) :=
            (Complex.cpow_add _ _ hqne).symm
          _ = (qv v : ℂ) ^ (-1 : ℂ) := by congr 1 <;> ring
          _ = (qv v : ℂ)⁻¹ := Complex.cpow_neg_one _
      have hterminalEq :
          ∫ x in localIntAux_localUnitShell v, localIntAux_localTerminalScalar D A (e + 1) x ∂μ.μ =
            shellTerm D A v (e + 1) := by
        rw [hterminal]
        by_cases hdiv : 3 ∣ e + 1
        · obtain ⟨k, hk⟩ := hdiv
          have hdiv' : 3 ∣ e + 1 := ⟨k, hk⟩
          have hj : -2 * ((e + 1 : ℕ) : ℤ) = 6 * (-(k : ℤ)) := by
            rw [hk]
            push_cast
            ring
          have hgs := localIntAux_gaussLoc_six D A v hv hd (-(k : ℤ))
          rw [shellTerm, if_pos hdiv', hj, hgs, mul_neg, hhalf]
        · rw [shellTerm, if_neg hdiv]
      rw [if_neg (by omega : ¬(e + 1 ≤ e)), if_pos rfl, hI, hterminalEq]
    · have hgt : e + 1 < l := by omega
      rw [if_neg hle, if_neg heq]
      exact localIntAux_localShellScalar_integral_tail_zero D A μ hv hd e l hgt


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
