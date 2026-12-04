import ArtinPrimitiveRoots.A2.Reflection.MissingPart032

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
/-- def:rf-profiles, 04:507–534. The multiplier has the positive L exponent. -/
def profileH (u : UnitSix S) (κ : S.V) (ℓ : Fin (R.rotated u).J) (x : ℝ) : ℂ :=
  sheetIntegral R x (fun y => (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
    R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y *
      (∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
      ∏ w : InfinitePlace F, (R.rotated u).fc ℓ w ((y : S.FS).2 w))

def profilePhiTerm (u : UnitSix S) (κ : S.V) (ℓ : Fin (R.rotated u).J) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), R.K t * profileH R u κ ℓ (x / t) / (t : ℂ)
def profilePhi (u : UnitSix S) (κ : S.V) (x : ℝ) : ℂ :=
  ∑ ℓ : Fin (R.rotated u).J, profilePhiTerm R u κ ℓ x

def rotatedAbs (u : UnitSix S) (y : S.FSˣ) : ℝ :=
  ∑ ℓ : Fin (R.rotated u).J, (∏ v : S.Sf, ‖(R.rotated u).ff ℓ v ((y : S.FS).1 v)‖) *
    ∏ w : InfinitePlace F, ‖(R.rotated u).fc ℓ w ((y : S.FS).2 w)‖
def profileAbs (u : UnitSix S) (x : ℝ) : ℝ :=
  (sheetIntegral R x (fun y => (rotatedAbs R u y : ℂ))).re

def reflectionAux_rf_profileMultiplier (u : UnitSix S) (κ : S.V) (y : S.FSˣ) : ℂ :=
  (if κ * (cls y)⁻¹ ∈ Bd.B then 1 else 0) *
    R.pairing.pair κ (cls y) ^ 2 * Lvalue R u y

theorem reflectionAux_rf_profileMultiplier_sheet (u : UnitSix S) (κ : S.V) :
    Theta.SheetMultiplier S (onUnits (reflectionAux_rf_profileMultiplier R u κ)) := by
  let b : S.V → ℂ := fun x =>
    (if κ * x⁻¹ ∈ Bd.B then 1 else 0) * R.pairing.pair κ x ^ 2
  have hb : ∀ x, ‖b x‖ ≤ 1 := by
    intro x
    by_cases hx : κ * x⁻¹ ∈ Bd.B <;>
      simp [b, hx, R.pairing.unitary κ x]
  refine ⟨R.chars.L u, 1, b, ⟨1, hb⟩, ?_⟩
  intro y
  have hy : IsUnit (y : S.FS) := Units.isUnit y
  have hyEq : hy.unit = y := by
    apply Units.ext
    exact hy.unit_spec
  change (if h : IsUnit (y : S.FS) then reflectionAux_rf_profileMultiplier R u κ h.unit else 0) =
    (((R.chars.L u).L y : ℂˣ) : ℂ) ^ (1 : ℤ) * b (cls y)
  rw [dif_pos hy, hyEq]
  by_cases hcut : κ * (cls y)⁻¹ ∈ Bd.B
  · simp [reflectionAux_rf_profileMultiplier, b, Lvalue, hcut, mul_comm, mul_left_comm]
  · simp [reflectionAux_rf_profileMultiplier, b, Lvalue, hcut]

theorem reflectionAux_rf_profile_total_eq (u : UnitSix S) (κ : S.V) (x : ℝ) (hx : 0 < x) :
    Theta.sheetInt S μ v0
        (fun y => onUnits (reflectionAux_rf_profileMultiplier R u κ) y *
          Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y) x =
      ∑ ℓ : Fin (R.rotated u).J, profileH R u κ ℓ x := by
  classical
  let m : S.FSˣ → ℂ := reflectionAux_rf_profileMultiplier R u κ
  let tensor (ℓ : Fin (R.rotated u).J) : S.FSˣ → ℂ := fun y =>
    m y * (∏ v : S.Sf, (R.rotated u).ff ℓ v ((y : S.FS).1 v)) *
      ∏ w : InfinitePlace F, (R.rotated u).fc ℓ w ((y : S.FS).2 w)
  have hff : ∀ ℓ v, SheetHypFin v.1 R.T.δ ((R.rotated u).ff ℓ v) :=
    (R.rotated u).finite_bound
  have hfc : ∀ ℓ w, SheetHypC R.T.δ ((R.rotated u).fc ℓ w) :=
    (R.rotated u).complex_bound
  have hm : Theta.SheetMultiplier S (onUnits m) := by
    simpa [m] using reflectionAux_rf_profileMultiplier_sheet R u κ
  have hTensor (ℓ : Fin (R.rotated u).J) :
      Integrable (onUnits (tensor ℓ)) (R.sheets.sheet x) := by
    exact a2_bridge_ANALYSIS_tensor (G := R.sheets) R.T.δ R.T.δ_pos
      (R.rotated u).J (R.rotated u).ff (R.rotated u).fc hff hfc m hm ℓ x hx
  have hsum : onUnits (fun y => m y * rotated R u y) =
      fun y => ∑ ℓ : Fin (R.rotated u).J, onUnits (tensor ℓ) y := by
    funext y
    by_cases hy : IsUnit y
    · simp only [onUnits, dif_pos hy, tensor]
      rw [show rotated R u hy.unit =
        Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc
          (hy.unit : S.FS) from R.rotated_eq u hy.unit]
      simp only [Theta.sumProd, Finset.mul_sum, mul_assoc]
    · simp [onUnits, hy]
  have hProdInt : Integrable (onUnits (fun y => m y * rotated R u y))
      (R.sheets.sheet x) := by
    rw [hsum]
    exact integrable_finsetSum Finset.univ (fun ℓ _ => hTensor ℓ)
  have hRawEq : (fun y : S.FS => onUnits m y *
        Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y) =
      onUnits (fun y => m y * rotated R u y) := by
    funext y
    by_cases hy : IsUnit y
    · have hval : (hy.unit : S.FS) = y := hy.unit_spec
      calc
        onUnits m y * Theta.sumProd S (R.rotated u).J
            (R.rotated u).ff (R.rotated u).fc y =
          m hy.unit * Theta.sumProd S (R.rotated u).J
            (R.rotated u).ff (R.rotated u).fc (hy.unit : S.FS) := by
              simp [onUnits, hy, hval]
        _ = m hy.unit * rotated R u hy.unit := by
          exact congrArg (fun z : ℂ => m hy.unit * z)
            (R.rotated_eq u hy.unit).symm
        _ = onUnits (fun z => m z * rotated R u z) y := by simp [onUnits, hy]
    · simp [onUnits, hy]
  have hRawInt : Integrable
      (fun y : S.FS => onUnits m y *
        Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
      (R.sheets.sheet x) :=
    hProdInt.congr (Filter.Eventually.of_forall fun y => (congrFun hRawEq y).symm)
  have hSheetInt := R.sheets.sheetInt_eq x hx
    (fun y : S.FS => onUnits m y *
      Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y) hRawInt
  calc
    _ = ∫ y, onUnits m y *
          Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y
          ∂(R.sheets.sheet x) := hSheetInt.symm
    _ = ∫ y, onUnits (fun y => m y * rotated R u y) y ∂(R.sheets.sheet x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => congrFun hRawEq y)
    _ = ∑ ℓ : Fin (R.rotated u).J, profileH R u κ ℓ x := by
      rw [hsum, integral_finsetSum Finset.univ (fun ℓ _ => hTensor ℓ)]
      rfl

theorem reflectionAux_rf_profile_phi_eq_convolution (u : UnitSix S) (κ : S.V)
    (x : ℝ) (hx : 0 < x) :
    profilePhi R u κ x =
      ∫ T in Set.Ioi (0 : ℝ), R.K T *
        Theta.sheetInt S μ v0
          (fun y => onUnits (reflectionAux_rf_profileMultiplier R u κ) y *
            Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
          (x / T) / (T : ℂ) := by
  classical
  let m : S.FSˣ → ℂ := reflectionAux_rf_profileMultiplier R u κ
  have hm : Theta.SheetMultiplier S (onUnits m) := by
    simpa [m] using reflectionAux_rf_profileMultiplier_sheet R u κ
  have hff : ∀ ℓ v, SheetHypFin v.1 R.T.δ ((R.rotated u).ff ℓ v) :=
    (R.rotated u).finite_bound
  have hfc : ∀ ℓ w, SheetHypC R.T.δ ((R.rotated u).fc ℓ w) :=
    (R.rotated u).complex_bound
  have hconv := a2_bridge_ANALYSIS_convolution (G := R.sheets) R.T.δ R.T.δ_pos
    (R.rotated u).J (R.rotated u).ff (R.rotated u).fc hff hfc R.K
    (R.K_smooth.continuousOn.aestronglyMeasurable measurableSet_Ioi)
    R.K_moments m hm
  have hprofile (ℓ : Fin (R.rotated u).J) (z : ℝ) :
      profileH R u κ ℓ z =
        bridgeProfileH R.sheets m (R.rotated u).J
          (R.rotated u).ff (R.rotated u).fc ℓ z := by
    rfl
  have hTensorInt (ℓ : Fin (R.rotated u).J) :
      IntegrableOn (fun T : ℝ => R.K T * profileH R u κ ℓ (x / T) / (T : ℂ))
        (Set.Ioi 0) := by
    simpa only [hprofile] using (hconv x hx).2.2 ℓ
  have hsum (T : ℝ) (hT : 0 < T) :
      (∑ ℓ : Fin (R.rotated u).J,
        R.K T * profileH R u κ ℓ (x / T) / (T : ℂ)) =
      R.K T * Theta.sheetInt S μ v0
        (fun y => onUnits m y *
          Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
        (x / T) / (T : ℂ) := by
    calc
      (∑ ℓ : Fin (R.rotated u).J,
          R.K T * profileH R u κ ℓ (x / T) / (T : ℂ)) =
        ∑ ℓ : Fin (R.rotated u).J,
          (R.K T / (T : ℂ)) * profileH R u κ ℓ (x / T) := by
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          ring
      _ = (R.K T / (T : ℂ)) *
          ∑ ℓ : Fin (R.rotated u).J, profileH R u κ ℓ (x / T) := by
            rw [Finset.mul_sum]
      _ = (R.K T / (T : ℂ)) *
          Theta.sheetInt S μ v0
            (fun y => onUnits m y *
              Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
            (x / T) := by
              rw [← reflectionAux_rf_profile_total_eq R u κ (x / T) (div_pos hx hT)]
      _ = R.K T * Theta.sheetInt S μ v0
            (fun y => onUnits m y *
              Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
            (x / T) / (T : ℂ) := by ring
  unfold profilePhi profilePhiTerm
  calc
    (∑ ℓ : Fin (R.rotated u).J,
        ∫ T in Set.Ioi (0 : ℝ),
          R.K T * profileH R u κ ℓ (x / T) / (T : ℂ)) =
      ∫ T in Set.Ioi (0 : ℝ),
        ∑ ℓ : Fin (R.rotated u).J,
          R.K T * profileH R u κ ℓ (x / T) / (T : ℂ) := by
      symm
      rw [integral_finsetSum]
      intro ℓ hℓ
      exact hTensorInt ℓ
    _ = ∫ T in Set.Ioi (0 : ℝ),
        R.K T * Theta.sheetInt S μ v0
          (fun y => onUnits m y *
            Theta.sumProd S (R.rotated u).J (R.rotated u).ff (R.rotated u).fc y)
          (x / T) / (T : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      exact hsum T hT


end Reflection

end ArtinPrimitiveRoots.A2
