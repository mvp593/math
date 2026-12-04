import ArtinPrimitiveRoots.A2.Reflection.NodesPart003


/-!
# Section 4: row replacement, moving twists, S-characters, and the finite mask
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
theorem reflectionNodeAux_rf_absS_mul_inv (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (u : S.FSˣ) :
    S.absS (u : S.FS) * S.absS ((u⁻¹ : S.FSˣ) : S.FS) = 1 := by
  calc
    _ = S.absS ((u : S.FS) * ((u⁻¹ : S.FSˣ) : S.FS)) :=
      (reflectionNodeAux_rf_absS_mul S _ _).symm
    _ = S.absS (1 : S.FS) := by
      congr 1
      exact congrArg Units.val (mul_inv_cancel u)
    _ = 1 := reflectionNodeAux_rf_absS_one S

theorem reflectionNodeAux_rf_absS_inv_of_one (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (u : S.FSˣ) (hu : S.absS (u : S.FS) = 1) :
    S.absS ((u⁻¹ : S.FSˣ) : S.FS) = 1 := by
  have h := reflectionNodeAux_rf_absS_mul_inv S u
  rw [hu] at h
  simpa using h

theorem reflectionNodeAux_rf_absS_ell (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (x : ℝ) (hx : 0 < x) :
  S.absS (S.ell D x hx) = x := by
  simp only [ArtinPrimitiveRoots.A1.SData.absS,
    ArtinPrimitiveRoots.A1.SData.ell]
  simp_rw [reflectionNodeAux_rf_absFin_one]
  simp only [Finset.prod_const_one, one_mul, Complex.normSq_ofReal, Finset.prod_const,
    Finset.card_univ]
  rw [show ArtinPrimitiveRoots.A1.numComplex F = Fintype.card (InfinitePlace F) by rfl]
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (InfinitePlace F))).ne'
  rw [← Real.rpow_add hx]
  rw [← Real.rpow_natCast (x ^ (1 / (2 * (Fintype.card (InfinitePlace F) : ℝ)) +
    1 / (2 * (Fintype.card (InfinitePlace F) : ℝ)))) (Fintype.card (InfinitePlace F))]
  have hrpow := Real.rpow_mul (le_of_lt hx)
    (1 / (2 * (Fintype.card (InfinitePlace F) : ℝ)) +
      1 / (2 * (Fintype.card (InfinitePlace F) : ℝ)))
    (Fintype.card (InfinitePlace F) : ℝ)
  rw [hrpow.symm]
  have he : (1 / (2 * (Fintype.card (InfinitePlace F) : ℝ)) +
      1 / (2 * (Fintype.card (InfinitePlace F) : ℝ))) *
      (Fintype.card (InfinitePlace F) : ℝ) = 1 := by
    field_simp [hc]
    norm_num
  rw [he, Real.rpow_one]

def reflectionNodeAux_rf_ellUnit (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (x : ℝ) (hx : 0 < x) : S.FSˣ where
  val := S.ell D x hx
  inv := S.ell D x⁻¹ (inv_pos.mpr hx)
  val_inv := by
    ext v
    · simp [ArtinPrimitiveRoots.A1.SData.ell]
    · simp [ArtinPrimitiveRoots.A1.SData.ell, Real.inv_rpow (le_of_lt hx)]
      field_simp [Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos hx _).ne']
  inv_val := by
    ext v
    · simp [ArtinPrimitiveRoots.A1.SData.ell]
    · simp [ArtinPrimitiveRoots.A1.SData.ell, Real.inv_rpow (le_of_lt hx)]
      field_simp [Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos hx _).ne']

def reflectionNodeAux_rf_scaleUnit (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (y : S.FSˣ) : S.FSˣ :=
  reflectionNodeAux_rf_ellUnit D S (S.absS (y : S.FS))⁻¹
    (inv_pos.mpr (reflectionNodeAux_rf_absS_units_pos S y))

theorem reflectionNodeAux_rf_scaleUnit_continuous (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    Continuous (reflectionNodeAux_rf_scaleUnit D S) := by
  let f : S.FSˣ → ℝ := fun y => S.absS (y : S.FS)
  have hf : Continuous f := reflectionNodeAux_rf_absS_continuous S |>.comp Units.continuous_val
  have hfp (y : S.FSˣ) : 0 < f y := reflectionNodeAux_rf_absS_units_pos S y
  have hfi : Continuous (fun y => (f y)⁻¹) :=
    hf.inv₀ (fun y => (hfp y).ne')
  let e : ℝ := 1 / (2 * (ArtinPrimitiveRoots.A1.numComplex F : ℝ))
  have hpowInv : Continuous (fun y => (f y)⁻¹ ^ e) :=
    hfi.rpow_const (fun y => Or.inl (inv_ne_zero (hfp y).ne'))
  have hpow : Continuous (fun y => f y ^ e) :=
    hf.rpow_const (fun y => Or.inl (hfp y).ne')
  rw [Units.continuous_iff]
  constructor
  · change Continuous (fun y : S.FSˣ =>
      ((fun _ : S.Sf => 1), fun _ : InfinitePlace F => (((f y)⁻¹ ^ e : ℝ) : ℂ)))
    exact continuous_const.prodMk (continuous_pi fun _ => Complex.continuous_ofReal.comp hpowInv)
  · have hfun : (fun y : S.FSˣ => ((reflectionNodeAux_rf_scaleUnit D S y : S.FS)⁻¹)) =
        (fun y => ((fun _ : S.Sf => 1), fun _ : InfinitePlace F => (((f y) ^ e : ℝ) : ℂ))) := by
      funext y
      change (S.ell D (f y)⁻¹ (inv_pos.mpr (hfp y)) : S.FS)⁻¹ = _
      have hbase : (f y)⁻¹ ^ e = (f y ^ e)⁻¹ :=
        Real.inv_rpow (le_of_lt (hfp y)) e
      apply Prod.ext
      · funext v
        simp [ArtinPrimitiveRoots.A1.SData.ell]
      · funext w
        simp only [ArtinPrimitiveRoots.A1.SData.ell]
        change (((((f y)⁻¹ ^ e : ℝ) : ℂ)⁻¹) = (((f y) ^ e : ℝ) : ℂ))
        have hcast : (((f y)⁻¹ ^ e : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.rpow_pos_of_pos (inv_pos.mpr (hfp y)) e).ne'
        field_simp [hcast]
        norm_cast
        rw [one_div, Real.inv_rpow (le_of_lt (hfp y))]
        exact (inv_mul_cancel₀ (Real.rpow_pos_of_pos (hfp y) e).ne').symm
    have hcont : Continuous (fun y : S.FSˣ => ((reflectionNodeAux_rf_scaleUnit D S y : S.FS)⁻¹)) := by
      rw [hfun]
      exact continuous_const.prodMk (continuous_pi fun _ => Complex.continuous_ofReal.comp hpow)
    exact hcont.congr fun y => (Units.val_inv_eq_inv_val (reflectionNodeAux_rf_scaleUnit D S y)).symm

theorem reflectionNodeAux_rf_ellUnit_mul (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    reflectionNodeAux_rf_ellUnit D S x hx * reflectionNodeAux_rf_ellUnit D S y hy = reflectionNodeAux_rf_ellUnit D S (x * y) (mul_pos hx hy) := by
  apply Units.ext
  change (reflectionNodeAux_rf_ellUnit D S x hx : S.FS) * (reflectionNodeAux_rf_ellUnit D S y hy : S.FS) =
    (reflectionNodeAux_rf_ellUnit D S (x * y) (mul_pos hx hy) : S.FS)
  ext v
  · simp [reflectionNodeAux_rf_ellUnit, ArtinPrimitiveRoots.A1.SData.ell]
  · simp [reflectionNodeAux_rf_ellUnit, ArtinPrimitiveRoots.A1.SData.ell,
      Real.mul_rpow (le_of_lt hx) (le_of_lt hy)]

theorem reflectionNodeAux_rf_ellUnit_inv (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (x : ℝ) (hx : 0 < x) :
    (reflectionNodeAux_rf_ellUnit D S x hx)⁻¹ = reflectionNodeAux_rf_ellUnit D S x⁻¹ (inv_pos.mpr hx) := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  change ((reflectionNodeAux_rf_ellUnit D S x hx : S.FS))⁻¹ =
    (reflectionNodeAux_rf_ellUnit D S x⁻¹ (inv_pos.mpr hx) : S.FS)
  ext v
  · simp [reflectionNodeAux_rf_ellUnit, ArtinPrimitiveRoots.A1.SData.ell]
  · simp [reflectionNodeAux_rf_ellUnit, ArtinPrimitiveRoots.A1.SData.ell,
      Real.inv_rpow (le_of_lt hx)]

theorem reflectionNodeAux_rf_normOne_coords (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (x : S.FS) (hx : S.absS x = 1) :
    (∀ v : S.Sf, x.1 v ≠ 0) ∧ (∀ w : InfinitePlace F, x.2 w ≠ 0) := by
  have hx' := hx
  unfold ArtinPrimitiveRoots.A1.SData.absS at hx'
  have hfin : (∏ v : S.Sf,
      ArtinPrimitiveRoots.A1.absFin v.1 (x.1 v)) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hx'
    exact zero_ne_one hx'
  have harch : (∏ w : InfinitePlace F, Complex.normSq (x.2 w)) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hx'
    exact zero_ne_one hx'
  have hfinCoord (v : S.Sf) : x.1 v ≠ 0 := by
    have hv := (Finset.prod_ne_zero_iff.mp hfin) v (Finset.mem_univ v)
    intro hzero
    apply hv
    rw [hzero]
    simp [ArtinPrimitiveRoots.A1.absFin]
  have harchCoord (w : InfinitePlace F) : x.2 w ≠ 0 := by
    have hw := (Finset.prod_ne_zero_iff.mp harch) w (Finset.mem_univ w)
    intro hzero
    apply hw
    simp [hzero]
  exact ⟨hfinCoord, harchCoord⟩

def reflectionNodeAux_rf_unitOfNormOne (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (x : S.FS) (hx : S.absS x = 1) : S.FSˣ where
  val := x
  inv := (fun v => (x.1 v)⁻¹, fun w => (x.2 w)⁻¹)
  val_inv := by
    have hc := reflectionNodeAux_rf_normOne_coords S x hx
    ext v
    · simp [hc.1 v]
    · exact mul_inv_cancel₀ (hc.2 v)
  inv_val := by
    have hc := reflectionNodeAux_rf_normOne_coords S x hx
    ext v
    · simp [hc.1 v]
    · exact inv_mul_cancel₀ (hc.2 v)

def reflectionNodeAux_rf_balancedUnitSet (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd) : Set S.FSˣ :=
  {u | (u : S.FS) ∈ bc.Kbal}



end ArtinPrimitiveRoots.A2
