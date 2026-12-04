import ArtinPrimitiveRoots.A2.Reflection.MissingPart008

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
def reflectionAux_rf_t5_ff (R : ReflectionSetup D S H Bd A ϑ bc μ v0) :
    Fin 1 → (v : S.Sf) → v.1.adicCompletion F → ℂ :=
  fun _ v => reflectionAux_rf_t5_finite_cutoff v.1

def reflectionAux_rf_t5_fc (R : ReflectionSetup D S H Bd A ϑ bc μ v0) :
    Fin 1 → InfinitePlace F → ℂ → ℂ :=
  fun _ w z => reflectionAux_rf_t5_arch_factor (R.T.cS w) z

theorem reflectionAux_rf_t5_envelope_profile_bound (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1 (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤
        C * x ^ (-σ) := by
  letI : IsTotallyComplex F := D.isTotallyComplex
  have hff : ∀ ℓ v, SheetHypFin v.1 (1 / 3) (reflectionAux_rf_t5_ff R ℓ v) := by
    intro ℓ v
    exact reflectionAux_rf_t5_finite_cutoff_sheetHyp v.1
  have hfc : ∀ ℓ w, SheetHypC (1 / 3) (reflectionAux_rf_t5_fc R ℓ w) := by
    intro ℓ w
    exact reflectionAux_rf_t5_arch_factor_sheetHyp (R.T.cS w) (R.T.cS_pos w)
  let m : S.FS → ℂ := fun _ => 1
  have hm : Theta.SheetMultiplier S m := by
    refine ⟨R.chars.L 1, 0, fun _ => 1, ⟨1, ?_⟩, ?_⟩
    · intro x
      simp
    · intro y
      simp [m]
  have hprofile := ArtinPrimitiveRoots.A1.Theta.sheet_profile S μ v0
    (1 / 3) (by norm_num) 1 (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) hff hfc m hm
  rcases hprofile with ⟨_, htail, _⟩
  rcases htail with ⟨Cm, hCm, hgrowth⟩
  have hσ' : -(1 / 3 : ℝ) < σ := by linarith
  obtain ⟨C, hC⟩ := hgrowth 0 σ hσ'
  refine ⟨max C 1, by positivity, ?_⟩
  intro x hx
  calc
    ArtinPrimitiveRoots.A1.Theta.absProfile S μ v0 1 (reflectionAux_rf_t5_ff R) (reflectionAux_rf_t5_fc R) 0 x ≤
        C * x ^ (-σ) := (hC x hx).2
    _ ≤ max C 1 * x ^ (-σ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

def reflectionAux_rf_t5_envelope (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (y : S.FS) : ℝ :=
  (∏ v : S.Sf, ‖reflectionAux_rf_t5_finite_cutoff v.1 (y.1 v)‖) *
    ∏ w : InfinitePlace F, ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) (y.2 w)‖

theorem reflectionAux_rf_t5_envelope_nonneg (y : S.FS) : 0 ≤ reflectionAux_rf_t5_envelope R y := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun v _ => norm_nonneg _
  · exact Finset.prod_nonneg fun w _ => norm_nonneg _

theorem reflectionAux_rf_omegaAng_norm (m : ℤ) (z : ℂ) (hz : z ≠ 0) :
    ‖ArtinPrimitiveRoots.A1.omegaAng m z‖ = 1 := by
  have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    calc
      ‖z / (‖z‖ : ℂ)‖ = ‖z‖ / ‖(‖z‖ : ℂ)‖ := Complex.norm_div _ _
      _ = ‖z‖ / ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      _ = 1 := div_self (norm_ne_zero_iff.mpr hz)
  unfold ArtinPrimitiveRoots.A1.omegaAng
  rw [norm_zpow, hnorm]
  simp

theorem reflectionAux_rf_t5_pointwise_norm_bound (u : UnitSix S) (y : S.FSˣ) :
    ‖unrotated R u y‖ ≤ reflectionAux_rf_t5_envelope R (y : S.FS) := by
  have hT5 : unrotated R u y =
      (if (y : S.FS).1 ∈ R.T.U then (1 : ℂ) else 0) *
        ∏ w : InfinitePlace F,
          ((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
            ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) *
            (ArtinPrimitiveRoots.A1.besselK (1 / 3)
              (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ) := by
    simpa [unrotated] using R.T.T5 (R.chars.L u) (R.mem_family u) y
  have hArch (w : InfinitePlace F) :
      ‖((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
          ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) *
          (ArtinPrimitiveRoots.A1.besselK (1 / 3)
            (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)‖ =
      ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w)‖ := by
    have hyw : (y : S.FS).2 w ≠ 0 := by
      have hprod := (Prod.isUnit_iff.mp y.isUnit).2
      have hpi := (Pi.isUnit_iff.mp hprod) w
      exact (isUnit_iff_ne_zero.mp hpi)
    have hωm := reflectionAux_rf_omegaAng_norm ((R.chars.L u).m w) ((y : S.FS).2 w) hyw
    have hω1 := reflectionAux_rf_omegaAng_norm 1 ((y : S.FS).2 w) hyw
    calc
      _ = (‖((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ)‖ *
          ‖ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w)‖) *
          ‖(ArtinPrimitiveRoots.A1.besselK (1 / 3)
            (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)‖ := by
        simp only [norm_mul]
      _ = (‖((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ)‖ *
          ‖ArtinPrimitiveRoots.A1.omegaAng 1 ((y : S.FS).2 w)‖) *
          ‖(ArtinPrimitiveRoots.A1.besselK (1 / 3)
            (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)‖ := by rw [hωm, hω1]
      _ = ‖((Complex.normSq ((y : S.FS).2 w) : ℝ) : ℂ) *
          ArtinPrimitiveRoots.A1.omegaAng 1 ((y : S.FS).2 w) *
          (ArtinPrimitiveRoots.A1.besselK (1 / 3)
            (R.T.cS w * ‖(y : S.FS).2 w‖) : ℂ)‖ := by
        simp only [norm_mul]
      _ = ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w)‖ := rfl
  rcases R.T.U_spec with ⟨_, _, _, _, hVal, _, _⟩
  by_cases hU : (y : S.FS).1 ∈ R.T.U
  · have hFinite :
        (∏ v : S.Sf, ‖reflectionAux_rf_t5_finite_cutoff v.1 ((y : S.FS).1 v)‖) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      simp [reflectionAux_rf_t5_finite_cutoff, hVal (y : S.FS).1 hU v]
    rw [hT5, if_pos hU, one_mul, norm_prod]
    rw [reflectionAux_rf_t5_envelope]
    apply le_of_eq
    calc
      _ = ∏ w : InfinitePlace F, ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w)‖ := by
        apply Finset.prod_congr rfl
        intro w hw
        exact hArch w
      _ = (∏ v : S.Sf, ‖reflectionAux_rf_t5_finite_cutoff v.1 ((y : S.FS).1 v)‖) *
          ∏ w : InfinitePlace F, ‖reflectionAux_rf_t5_arch_factor (R.T.cS w) ((y : S.FS).2 w)‖ := by
        rw [hFinite]
        simp
  · rw [hT5, if_neg hU]
    simp only [zero_mul, norm_zero]
    exact reflectionAux_rf_t5_envelope_nonneg (R := R) (y : S.FS)

def reflectionAux_rf_t5_archCoordUnit (y : S.FSˣ) (w : InfinitePlace F) : ℂˣ :=
  Units.mk0 (y.val.2 w) (by
    have hprod := (Prod.isUnit_iff.mp y.isUnit).2
    have hpi := (Pi.isUnit_iff.mp hprod) w
    exact isUnit_iff_ne_zero.mp hpi)

def reflectionAux_rf_t5_archPart (y : S.FSˣ) : S.FSˣ :=
  ∏ w : InfinitePlace F, S.atComplex w (reflectionAux_rf_t5_archCoordUnit y w)

theorem reflectionAux_rf_t5_character_on_support (u : UnitSix S) (y : S.FSˣ)
    (hyU : (y : S.FS).1 ∈ R.T.U) :
    Lvalue R u y = ∏ w : InfinitePlace F,
      ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) := by
  classical
  let ya : S.FSˣ := reflectionAux_rf_t5_archPart y
  let yf : S.FSˣ := y / ya
  have hyaFin (v : S.Sf) : (ya : S.FS).1 v = 1 := by
    simp [ya, reflectionAux_rf_t5_archPart, Units.coe_prod, Prod.fst_prod, Fintype.prod_apply,
      ArtinPrimitiveRoots.A1.SData.atComplex]
  have hyaArch (w : InfinitePlace F) : (ya : S.FS).2 w = (y : S.FS).2 w := by
    simp only [ya, reflectionAux_rf_t5_archPart, Units.coe_prod, Prod.snd_prod, Fintype.prod_apply,
      ArtinPrimitiveRoots.A1.SData.atComplex]
    have hprod :
        (∏ w' ∈ (Finset.univ : Finset (InfinitePlace F)),
          Function.update (fun _ => (1 : ℂ)) w' (reflectionAux_rf_t5_archCoordUnit y w') w) =
          Function.update (fun _ => (1 : ℂ)) w (reflectionAux_rf_t5_archCoordUnit y w) w := by
      apply Finset.prod_eq_single w
      · intro w' hw' hne
        simp [Function.update, hne.symm, reflectionAux_rf_t5_archCoordUnit]
      · intro hw
        exact (hw (Finset.mem_univ w)).elim
    rw [hprod]
    simp [Function.update, reflectionAux_rf_t5_archCoordUnit]
  have hyfFin (v : S.Sf) : (yf : S.FS).1 v = (y : S.FS).1 v := by
    simp [yf, hyaFin]
  have hyfArch (w : InfinitePlace F) : (yf : S.FS).2 w = 1 := by
    have hz : y.val.2 w ≠ 0 := by
      have hprod := (Prod.isUnit_iff.mp y.isUnit).2
      have hpi := (Pi.isUnit_iff.mp hprod) w
      exact (isUnit_iff_ne_zero.mp hpi)
    simp [yf, hyaArch w, hz]
  have hfactor : yf * ya = y := by
    dsimp [yf]
    exact div_mul_cancel y ya
  have hyfU : (yf : S.FS).1 ∈ R.T.U := by
    have hFinEq : (yf : S.FS).1 = (y : S.FS).1 := by
      funext v
      exact hyfFin v
    rw [hFinEq]
    exact hyU
  rcases R.T.U_spec with ⟨_, _, _, _, _, _, htriv⟩
  have hLfin : Lvalue R u yf = 1 := by
    have h := htriv (R.chars.L u) (R.mem_family u) yf hyfU hyfArch
    simpa [Lvalue] using congrArg (fun z : ℂˣ => (z : ℂ)) h
  have hLarch : Lvalue R u ya = ∏ w : InfinitePlace F,
      ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) := by
    change (((R.chars.L u).L
      (∏ w : InfinitePlace F, S.atComplex w (reflectionAux_rf_t5_archCoordUnit y w)) : ℂˣ) : ℂ) = _
    rw [map_prod, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro w hw
    simpa [reflectionAux_rf_t5_archCoordUnit] using (R.chars.L u).angular w
      (reflectionAux_rf_t5_archCoordUnit y w)
  calc
    Lvalue R u y = Lvalue R u (yf * ya) := by rw [hfactor]
    _ = Lvalue R u yf * Lvalue R u ya := by simp [Lvalue, map_mul]
    _ = ∏ w : InfinitePlace F,
          ArtinPrimitiveRoots.A1.omegaAng ((R.chars.L u).m w) ((y : S.FS).2 w) := by
        rw [hLfin, hLarch]
        simp


end Reflection

end ArtinPrimitiveRoots.A2
