import ArtinPrimitiveRoots.A2.Reflection.MissingPart034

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
/-- rf:profile-bound, 04:535–548, including smoothness needed by Fourier separation. -/
theorem rf_profile_bound :
  (∀ u κ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (profilePhi R u κ) (Set.Ioi 0)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ N : ℝ, 0 < N → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ u κ x, 0 < x → ‖Theta.normDerivR j (profilePhi R u κ) x‖ ≤ C * min (x ^ α) (x ^ (-N))) ∧
  ∀ σ : ℝ, 1 / 2 < σ → ∃ C : ℝ, 0 < C ∧ ∀ u x, 0 < x → profileAbs R u x ≤ C * x ^ (-σ) := by
  classical
  letI : IsTotallyComplex F := D.isTotallyComplex
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  letI : Fintype S.V := R.sheets.classFinite
  refine ⟨?_, ?_⟩
  · intro u κ
    let m : S.FSˣ → ℂ := reflectionAux_rf_profileMultiplier R u κ
    have hm : Theta.SheetMultiplier S (onUnits m) := by
      simpa [m] using reflectionAux_rf_profileMultiplier_sheet R u κ
    have hff : ∀ ℓ v, SheetHypFin v.1 R.T.δ ((R.rotated u).ff ℓ v) :=
      (R.rotated u).finite_bound
    have hfc : ∀ ℓ w, SheetHypC R.T.δ ((R.rotated u).fc ℓ w) :=
      (R.rotated u).complex_bound
    have hSmooth := reflectionAux_rf_profile_convolution_contDiff (μ := μ) (v0 := v0)
      R.T.δ R.T.δ_pos
      (R.rotated u).J (R.rotated u).ff (R.rotated u).fc hff hfc m hm R.K
      (R.K_smooth.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      R.K_moments
    refine hSmooth.congr ?_
    intro x hx
    exact reflectionAux_rf_profile_phi_eq_convolution R u κ x hx
  · refine ⟨?_, ?_⟩
    · let α : ℝ := R.T.δ / 2
      have hα : 0 < α := by dsimp [α]; linarith [R.T.δ_pos]
      have hαδ : α < R.T.δ := by dsimp [α]; linarith [R.T.δ_pos]
      let Param : Type := UnitSix S × S.V
      let conv : Param → ℝ → ℂ := fun p x =>
        ∫ T in Set.Ioi (0 : ℝ), R.K T *
          Theta.sheetInt S μ v0
            (fun y => onUnits (reflectionAux_rf_profileMultiplier R p.1 p.2) y *
              Theta.sumProd S (R.rotated p.1).J (R.rotated p.1).ff (R.rotated p.1).fc y)
            (x / T) / (T : ℂ)
      have hRawBound (p : Param) (N : ℝ) (hN : 0 < N) (j : ℕ) :
          ∃ C : ℝ, ∀ x, 0 < x →
            ‖Theta.normDerivR j (conv p) x‖ +
              ∫ T in Set.Ioi (0 : ℝ), ‖R.K T‖ *
                Theta.absProfile S μ v0 (R.rotated p.1).J
                  (R.rotated p.1).ff (R.rotated p.1).fc j (x * T ^ (-1 : ℤ)) / T ≤
            C * min (x ^ α) (x ^ (-N)) := by
        let m : S.FSˣ → ℂ := reflectionAux_rf_profileMultiplier R p.1 p.2
        have hm : Theta.SheetMultiplier S (onUnits m) := by
          simpa [m] using reflectionAux_rf_profileMultiplier_sheet R p.1 p.2
        have hff : ∀ ℓ v, SheetHypFin v.1 R.T.δ ((R.rotated p.1).ff ℓ v) :=
          (R.rotated p.1).finite_bound
        have hfc : ∀ ℓ w, SheetHypC R.T.δ ((R.rotated p.1).fc ℓ w) :=
          (R.rotated p.1).complex_bound
        have hConv := ArtinPrimitiveRoots.A1.Theta.sheet_profile_convolution
          S μ v0 R.T.δ R.T.δ_pos (R.rotated p.1).J (R.rotated p.1).ff
          (R.rotated p.1).fc hff hfc (onUnits m) hm R.K
          (R.K_smooth.continuousOn.aestronglyMeasurable measurableSet_Ioi)
          R.K_moments
        obtain ⟨C, hC⟩ := hConv.1 (-1) (by norm_num) j α N hα hαδ hN
        refine ⟨C, ?_⟩
        intro x hx
        simpa [conv, m, div_eq_mul_inv, zpow_neg] using hC x hx
      letI : Fintype Param := inferInstance
      refine ⟨α, hα, ?_⟩
      intro N hN j
      let chosenC : Param → ℝ := fun p => Classical.choose (hRawBound p N hN j)
      let localC : Param → ℝ := fun p => |chosenC p| + 1
      let Cglobal : ℝ := ∑ p : Param, localC p
      have hLocalPos (p : Param) : 0 < localC p := by
        dsimp [localC]
        positivity
      have hGlobalAt (p : Param) : localC p ≤ Cglobal := by
        dsimp [Cglobal]
        exact Finset.single_le_sum
          (fun q hq => (hLocalPos q).le) (Finset.mem_univ p)
      have hParamNonempty : Nonempty Param := ⟨(1, 1)⟩
      have hCglobal : 0 < Cglobal := by
        obtain ⟨p⟩ := hParamNonempty
        exact lt_of_lt_of_le (hLocalPos p) (hGlobalAt p)
      refine ⟨Cglobal, hCglobal, ?_⟩
      intro u κ x hx
      let p : Param := (u, κ)
      have hProfileEq :
          (fun z : ℝ => profilePhi R u κ (Real.exp z)) =
            (fun z => conv p (Real.exp z)) := by
        funext z
        exact reflectionAux_rf_profile_phi_eq_convolution R u κ (Real.exp z) (Real.exp_pos z)
      have hNormEq :
          Theta.normDerivR j (profilePhi R u κ) x =
            Theta.normDerivR j (conv p) x := by
        unfold Theta.normDerivR
        rw [hProfileEq]
      have hIntNonneg : 0 ≤
          ∫ T in Set.Ioi (0 : ℝ), ‖R.K T‖ *
            Theta.absProfile S μ v0 (R.rotated u).J
              (R.rotated u).ff (R.rotated u).fc j (x * T ^ (-1 : ℤ)) / T := by
        change 0 ≤ ∫ T,
          ‖R.K T‖ *
            Theta.absProfile S μ v0 (R.rotated u).J
              (R.rotated u).ff (R.rotated u).fc j (x * T ^ (-1 : ℤ)) / T
          ∂(volume.restrict (Set.Ioi (0 : ℝ)))
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
        apply div_nonneg
        · exact mul_nonneg (norm_nonneg _) (reflectionAux_rf_theta_absProfile_nonneg
            (R.rotated u).J (R.rotated u).ff (R.rotated u).fc j
            (x * T ^ (-1 : ℤ)))
        · exact hT.le
      have hRaw := Classical.choose_spec (hRawBound p N hN j) x hx
      have hConvNorm : ‖Theta.normDerivR j (conv p) x‖ ≤
          chosenC p * min (x ^ α) (x ^ (-N)) := by
        exact (le_add_of_nonneg_right hIntNonneg).trans hRaw
      have hminNonneg : 0 ≤ min (x ^ α) (x ^ (-N)) :=
        le_min (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
      calc
        ‖Theta.normDerivR j (profilePhi R u κ) x‖ ≤
            chosenC p * min (x ^ α) (x ^ (-N)) := by
          rw [hNormEq]
          exact hConvNorm
        _ ≤ localC p * min (x ^ α) (x ^ (-N)) := by
          apply mul_le_mul_of_nonneg_right ?_ hminNonneg
          dsimp [localC]
          linarith [le_abs_self (chosenC p)]
        _ ≤ Cglobal * min (x ^ α) (x ^ (-N)) :=
          mul_le_mul_of_nonneg_right (hGlobalAt p) hminNonneg
    · intro σ hσ
      have hThirdBound (u : UnitSix S) :
          ∃ C : ℝ, 0 < C ∧ ∀ x, 0 < x → profileAbs R u x ≤ C * x ^ (-σ) := by
          let m : S.FSˣ → ℂ := fun _ => 1
          have hm : Theta.SheetMultiplier S (onUnits m) := by
            refine ⟨R.chars.L u, 0, (fun _ => 1), ⟨1, ?_⟩, ?_⟩
            · intro κ
              simp
            · intro y
              have hy : IsUnit (y : S.FS) := Units.isUnit y
              simp [m, onUnits, hy]
          obtain ⟨_, ⟨_, _, hWeighted⟩, _⟩ :=
            ArtinPrimitiveRoots.A1.Theta.sheet_profile S μ v0 R.T.δ R.T.δ_pos
              (R.rotated u).J (R.rotated u).ff (R.rotated u).fc
              (R.rotated u).finite_bound (R.rotated u).complex_bound (onUnits m) hm
          have hσδ : -R.T.δ < σ := by linarith [R.T.δ_pos]
          obtain ⟨C, hC⟩ := hWeighted 0 σ hσδ
          refine ⟨|C| + 1, ?_, ?_⟩
          · positivity
          · intro x hx
            rw [reflectionAux_rf_profile_abs_eq_theta_absProfile R u x hx]
            calc
              ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0
                  (R.rotated u).J (R.rotated u).ff (R.rotated u).fc 0 x ≤
                    C * x ^ (-σ) := (hC x hx).2
              _ ≤ (|C| + 1) * x ^ (-σ) := by
                apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
                linarith [le_abs_self C]
      let profileC : UnitSix S → ℝ := fun u => Classical.choose (hThirdBound u)
      have hProfileC (u : UnitSix S) : 0 < profileC u ∧
          ∀ x, 0 < x → profileAbs R u x ≤ profileC u * x ^ (-σ) :=
        Classical.choose_spec (hThirdBound u)
      let Cglobal : ℝ := ∑ u : UnitSix S, profileC u
      have hCpositive : 0 < Cglobal := by
        have hu : 0 < profileC (1 : UnitSix S) := (hProfileC 1).1
        have hle : profileC (1 : UnitSix S) ≤ Cglobal := by
          dsimp [Cglobal]
          exact Finset.single_le_sum
            (fun u hu => (hProfileC u).1.le) (Finset.mem_univ (1 : UnitSix S))
        exact lt_of_lt_of_le hu hle
      refine ⟨Cglobal, hCpositive, ?_⟩
      intro u x hx
      have hle : profileC u ≤ Cglobal := by
        dsimp [Cglobal]
        exact Finset.single_le_sum
          (fun v hv => (hProfileC v).1.le) (Finset.mem_univ u)
      calc
        profileAbs R u x ≤ profileC u * x ^ (-σ) := (hProfileC u).2 x hx
        _ ≤ Cglobal * x ^ (-σ) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx.le _)
/-- def:rf-frozen-factors, 04:550–623. Frequency unit and row unit are distinct indices. -/
structure FrozenIndex (h : S.ExtIdeal) where
  f : S.ExtIdeal
  a : S.ExtIdeal
  n : S.ExtIdeal
  u : UnitSix S
  active : activeFactor R h f
  numerator : activeNumerator R f a
  coprime : IsCoprime n.1 f.1

variable {R}

end Reflection

end ArtinPrimitiveRoots.A2
