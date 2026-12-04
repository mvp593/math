import ArtinPrimitiveRoots.A2.Reflection.MissingPart057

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
variable {R}
variable (R)
theorem reflectionAux_rf_pairing_active_component_summable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (f : S.ExtIdeal) (hf : activeFactor R r.h f)
    (g : Fˣ → ℂ)
    (hs : Summable (fun ν =>
      (∑ᶠ k : {k : S.ExtIdeal // activeFactor R r.h k},
        reflectionAux_rf_pairing_active_coefficient R r k.1 ν) * g ν)) :
    Summable (fun ν => reflectionAux_rf_pairing_active_coefficient R r f ν * g ν) := by
  classical
  let AF := {k : S.ExtIdeal // activeFactor R r.h k}
  letI : Fintype AF := (reflectionAux_rf_pairing_activeFactor_finite R r.h).fintype
  let f0 : AF := ⟨f, hf⟩
  have hsingle (ν : Fˣ) (hν : reflectionAux_rf_pairing_active_coefficient R r f ν ≠ 0) :
      (∑ k : AF, reflectionAux_rf_pairing_active_coefficient R r k.1 ν) =
        reflectionAux_rf_pairing_active_coefficient R r f ν := by
    apply Finset.sum_eq_single f0
    · intro k hk hkne
      by_contra hkn
      have heq : k.1 = f :=
        reflectionAux_rf_pairing_active_coefficient_unique R r ν k.1 f k.property hf hkn hν
      exact hkne (Subtype.ext heq)
    · intro hn
      exact (hn (Finset.mem_univ f0)).elim
  have hle (ν : Fˣ) :
      ‖reflectionAux_rf_pairing_active_coefficient R r f ν * g ν‖ ≤
        ‖(∑ᶠ k : AF, reflectionAux_rf_pairing_active_coefficient R r k.1 ν) * g ν‖ := by
    by_cases hν : reflectionAux_rf_pairing_active_coefficient R r f ν = 0
    · rw [hν, zero_mul, norm_zero]
      exact norm_nonneg _
    · rw [finsum_eq_sum_of_fintype, hsingle ν hν]
  exact Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs.norm)

theorem reflectionAux_rf_pairing_rotated_pullback_integrable
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (u : UnitSix S) (ν : Fˣ) (l : ℝ) (hl : 0 < l) :
    Integrable (onUnits (fun y => rotated R u (S.diagU ν / y)))
      (R.sheets.sheet l) := by
  classical
  have hRot (x : ℝ) (hx : 0 < x) :
      Integrable (onUnits (rotated R u)) (R.sheets.sheet x) := by
    let m : S.FSˣ → ℂ := fun _ => 1
    have hm : Theta.SheetMultiplier S (onUnits m) := by
      refine ⟨R.chars.L u, 0, (fun _ => 1), ⟨1, ?_⟩, ?_⟩
      · intro κ
        simp
      · intro y
        simp only [onUnits, dif_pos (Units.isUnit y), m, zpow_zero, mul_one]
    let tensor : Fin (R.rotated u).J → S.FSˣ → ℂ := fun ℓ y =>
      (∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
        ∏ w : InfinitePlace F, (R.rotated u).fc ℓ w ((y : S.FS).2 w)
    have hTensor (ℓ : Fin (R.rotated u).J) :
        Integrable (onUnits (tensor ℓ)) (R.sheets.sheet x) := by
      simpa only [tensor, m, one_mul] using
        a2_bridge_ANALYSIS_tensor (G := R.sheets) R.T.δ R.T.δ_pos
          (R.rotated u).J (R.rotated u).ff (R.rotated u).fc
          (R.rotated u).finite_bound (R.rotated u).complex_bound m hm ℓ x hx
    have hSum : onUnits (rotated R u) =
        fun y => ∑ ℓ : Fin (R.rotated u).J, onUnits (tensor ℓ) y := by
      funext y
      by_cases hy : IsUnit y
      · simp only [onUnits, dif_pos hy, tensor]
        exact R.rotated_eq u hy.unit
      · simp [onUnits, hy]
    rw [hSum]
    exact integrable_finsetSum Finset.univ (fun ℓ _ => hTensor ℓ)
  have hnorm : 0 < S.absS (S.diagU ν : S.FS) :=
    (a2_bridge_NORM D S).2.2.1 (S.diagU ν)
  have htranslate := a2_bridge_SHEET_transport (G := R.sheets)
    l⁻¹ (inv_pos.mpr hl) (S.diagU ν) (rotated R u)
      (by simpa only [div_eq_mul_inv] using (hRot
        (S.absS (S.diagU ν : S.FS) / l) (div_pos hnorm hl)))
  have hinvert := a2_bridge_SHEET_inversion (G := R.sheets) l hl
    (fun y => rotated R u (S.diagU ν * y)) htranslate.1
  simpa only [div_eq_mul_inv] using hinvert.1

theorem reflectionAux_rf_pairing_masked_whittaker_factorization
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (r : ReflectionRow S) (ν : Fˣ) (y : S.FSˣ) (d : Digits R r) :
    R.T.W (R.chars.L (rowClass R r))
      (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d) =
      sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
        rotated R (rowClass R r) (S.diagU ν / y) *
        (∏ v : {v : FinPlace F // v ∈ R.exterior.support r.ideal},
          R.T.Wv v.1 (R.C.a v.1 (toLoc v.1 ν) * R.C.w v.1 *
            R.C.n v.1 (Multiplicative.ofAdd (algebraMap F _
              (algebraMap (𝓞 F) F (d v).out / (primeGen R v.1 : F)))))) *
        (∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ R.exterior.support r.ideal),
          R.T.Wv v (R.C.a v (toLoc v ν))) := by
  classical
  let T0 := R.exterior.support r.ideal
  let V := {v : FinPlace F // v ∈ T0}
  let sPart : ℂ := sCocycle (D := D) (H := H) (S.diagU ν) y⁻¹ *
    rotated R (rowClass R r) (S.diagU ν / y)
  let tail : ℂ :=
    ∏ᶠ (v : FinPlace F) (_ : v ∉ S.Sf ∧ v ∉ T0),
      R.T.Wv v (R.C.a v (toLoc v ν))
  let localWeyl (v : FinPlace F) (x : 𝓞 F ⧸ v.asIdeal) : ℂ :=
    R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v *
      R.C.n v (Multiplicative.ofAdd (algebraMap F _
        (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))))
  have hw : R.C.wS * R.C.aS y = R.C.aS y⁻¹ * R.C.wS := by
    calc
      R.C.wS * R.C.aS y = (R.C.wS * R.C.aS y * R.C.wS⁻¹) * R.C.wS := by group
      _ = R.C.aS y⁻¹ * R.C.wS := by rw [R.C.liftS_wa]
  have hS : R.T.WS (R.chars.L (rowClass R r))
      (R.C.aS (S.diagU ν) * R.C.wS * R.C.aS y) = sPart := by
    rw [mul_assoc, hw, ← mul_assoc, R.C.aS_mul, mul_assoc,
      R.T.WS_genuine (R.chars.L (rowClass R r)) (R.mem_family (rowClass R r))]
    simp [sPart, rotated, sCocycle, muThree, map_pow, div_eq_mul_inv]
  have hFactor (d : Digits R r) :
      R.T.W (R.chars.L (rowClass R r))
        (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d) =
      sPart * (∏ v : V, localWeyl v.1 (d v)) * tail := by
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
    have harg : R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d =
        (R.C.rat (diagGL ν) * R.C.rat weylGL * R.C.aS y) *
          (T0.toList.map g).prod := by
      rw [digitPoint, hmapDigit]
      calc
        (R.C.rat (diagGL ν) * R.C.rat weylGL) *
            (R.C.aS y * (T0.attach.toList.map (fun v => g v.1)).prod) =
            (R.C.rat (diagGL ν) * R.C.rat weylGL * R.C.aS y) *
              (T0.attach.toList.map (fun v => g v.1)).prod := by simp only [mul_assoc]
        _ = _ := by rw [List.Perm.prod_eq' hpermG hpairG]
    have hProduct :
        (∏ v ∈ T0, R.T.Wv v (R.C.a v (toLoc v ν) * R.C.w v * g v)) =
          ∏ v : V, localWeyl v.1 (d v) := by
      rw [← Finset.prod_coe_sort T0]
      apply Finset.prod_congr rfl
      intro v hv
      simp [g, v.2, localWeyl]
    have h := R.T.factor (R.chars.L (rowClass R r))
      (R.mem_family (rowClass R r)) ν true (R.C.aS y) (R.C.aS_mem y)
      T0 hT0ext g hg
    simp only [↓reduceIte] at h
    rw [← harg, hS, hProduct] at h
    exact h
  change R.T.W (R.chars.L (rowClass R r))
      (R.C.rat (diagGL ν) * R.C.rat weylGL * digitPoint R r y d) =
    sPart * (∏ v : V, localWeyl v.1 (d v)) * tail
  exact hFactor d


end Reflection

end ArtinPrimitiveRoots.A2
