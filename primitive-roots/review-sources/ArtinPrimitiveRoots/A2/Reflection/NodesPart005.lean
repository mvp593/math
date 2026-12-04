import ArtinPrimitiveRoots.A2.Reflection.NodesPart004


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
theorem reflectionNodeAux_rf_balancedUnitOf_continuous
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd) :
    Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} =>
      reflectionNodeAux_rf_unitOfNormOne S z.1 (bc.Kbal_normOne z.1 z.2)) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_subtype_val
  · change Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} =>
      ((reflectionNodeAux_rf_unitOfNormOne S z.1 (bc.Kbal_normOne z.1 z.2))⁻¹ : S.FS))
    have hf : Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} => z.1) :=
      continuous_subtype_val
    have hfst : Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} => z.1.1) :=
      continuous_fst.comp hf
    have hsnd : Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} => z.1.2) :=
      continuous_snd.comp hf
    have hlocal : Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} =>
        fun v : S.Sf => (z.1.1 v)⁻¹) := by
      refine continuous_pi fun v => ?_
      apply ((continuous_apply v).comp hfst).inv₀
      intro z
      exact (reflectionNodeAux_rf_normOne_coords S z.1 (bc.Kbal_normOne z.1 z.2)).1 v
    have harch : Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} =>
        fun w : InfinitePlace F => (z.1.2 w)⁻¹) := by
      refine continuous_pi fun w => ?_
      apply ((continuous_apply w).comp hsnd).inv₀
      intro z
      exact (reflectionNodeAux_rf_normOne_coords S z.1 (bc.Kbal_normOne z.1 z.2)).2 w
    change Continuous (fun z : {x : S.FS // x ∈ bc.Kbal} =>
      ((fun v : S.Sf => (z.1.1 v)⁻¹), (fun w : InfinitePlace F => (z.1.2 w)⁻¹)))
    exact hlocal.prodMk harch

theorem reflectionNodeAux_rf_balancedUnitSet_compact
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd) : IsCompact (reflectionNodeAux_rf_balancedUnitSet D S H Bd bc) := by
  let X := {x : S.FS // x ∈ bc.Kbal}
  let f : X → S.FSˣ := fun z => reflectionNodeAux_rf_unitOfNormOne S z.1 (bc.Kbal_normOne z.1 z.2)
  have hX : IsCompact (Set.univ : Set X) := by
    apply (Subtype.isCompact_iff).2
    simpa [X] using bc.Kbal_compact
  have hf : Continuous f := reflectionNodeAux_rf_balancedUnitOf_continuous D S H Bd bc
  have himage : f '' Set.univ = reflectionNodeAux_rf_balancedUnitSet D S H Bd bc := by
    ext u
    constructor
    · rintro ⟨⟨x, hx⟩, -, rfl⟩
      exact hx
    · intro hu
      refine ⟨⟨u, hu⟩, Set.mem_univ _, ?_⟩
      apply Units.ext
      rfl
  have hcompact : IsCompact (f '' Set.univ) := hX.image hf
  rwa [himage] at hcompact

def reflectionNodeAux_rf_movingUnitShape (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (y t b : S.FSˣ) : S.FSˣ :=
  reflectionNodeAux_rf_scaleUnit D S y * t * y * b⁻¹

theorem reflectionNodeAux_rf_movingUnitShape_continuous (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    Continuous (fun p : S.FSˣ × (S.FSˣ × S.FSˣ) =>
      reflectionNodeAux_rf_movingUnitShape D S p.1 p.2.1 p.2.2) := by
  have hy : Continuous (fun p : S.FSˣ × (S.FSˣ × S.FSˣ) => p.1) := continuous_fst
  have ht : Continuous (fun p : S.FSˣ × (S.FSˣ × S.FSˣ) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hb : Continuous (fun p : S.FSˣ × (S.FSˣ × S.FSˣ) => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (((reflectionNodeAux_rf_scaleUnit_continuous D S).comp hy).mul ht).mul (continuous_id.comp hy) |>.mul
    ((continuous_inv.comp hb))

theorem reflectionNodeAux_rf_movingUnit_compact
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd)
    (K T : Set S.FSˣ) (hK : IsCompact K) (hT : IsCompact T)
    (hTnorm : ∀ t ∈ T, S.absS (t : S.FS) = 1) :
    ∃ K' : Set S.FSˣ, IsCompact K' ∧
      (∀ y ∈ K', S.absS (y : S.FS) = 1) ∧
      (∀ u ∈ K', ∃ y ∈ K, ∃ t ∈ T, ∃ b ∈ reflectionNodeAux_rf_balancedUnitSet D S H Bd bc,
        u = reflectionNodeAux_rf_movingUnitShape D S y t b) ∧
      (∀ y ∈ K, ∀ t ∈ T, ∀ b ∈ reflectionNodeAux_rf_balancedUnitSet D S H Bd bc,
        reflectionNodeAux_rf_movingUnitShape D S y t b ∈ K') := by
  let B := reflectionNodeAux_rf_balancedUnitSet D S H Bd bc
  let P : Set (S.FSˣ × (S.FSˣ × S.FSˣ)) := K ×ˢ (T ×ˢ B)
  let shape : S.FSˣ × (S.FSˣ × S.FSˣ) → S.FSˣ := fun p =>
    reflectionNodeAux_rf_movingUnitShape D S p.1 p.2.1 p.2.2
  have hP : IsCompact P := hK.prod (hT.prod (reflectionNodeAux_rf_balancedUnitSet_compact D S H Bd bc))
  have hshape : Continuous shape := reflectionNodeAux_rf_movingUnitShape_continuous D S
  refine ⟨shape '' P, hP.image hshape, ?_, ?_, ?_⟩
  · rintro u ⟨p, hp, rfl⟩
    rcases hp with ⟨hy, ht⟩
    rcases ht with ⟨ht, hb⟩
    have hypos := reflectionNodeAux_rf_absS_units_pos S p.1
    have hscale : S.absS (reflectionNodeAux_rf_scaleUnit D S p.1 : S.FS) =
        (S.absS (p.1 : S.FS))⁻¹ := by
      change S.absS (S.ell D (S.absS (p.1 : S.FS))⁻¹
        (inv_pos.mpr hypos)) = _
      exact reflectionNodeAux_rf_absS_ell D S _ (inv_pos.mpr hypos)
    have htnorm := hTnorm p.2.1 ht
    have hbnorm : S.absS (p.2.2 : S.FS) = 1 := bc.Kbal_normOne (p.2.2 : S.FS) hb
    have hbinv := reflectionNodeAux_rf_absS_inv_of_one S p.2.2 hbnorm
    calc
      S.absS (shape p : S.FS) =
          S.absS (reflectionNodeAux_rf_scaleUnit D S p.1 : S.FS) * S.absS (p.2.1 : S.FS) *
            S.absS (p.1 : S.FS) * S.absS ((p.2.2⁻¹ : S.FSˣ) : S.FS) := by
        dsimp [shape, reflectionNodeAux_rf_movingUnitShape]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        rw [reflectionNodeAux_rf_absS_mul, reflectionNodeAux_rf_absS_mul, reflectionNodeAux_rf_absS_mul]
      _ = 1 := by rw [hscale, htnorm, hbinv]; field_simp [hypos.ne']
  · intro u hu
    rcases hu with ⟨p, hp, rfl⟩
    rcases hp with ⟨hy, ht⟩
    rcases ht with ⟨ht, hb⟩
    exact ⟨p.1, hy, p.2.1, ht, p.2.2, hb, rfl⟩
  · intro y hy t ht b hb
    exact ⟨(y, (t, b)), ⟨hy, ht, hb⟩, rfl⟩

theorem reflectionNodeAux_rf_row_norm_of_box (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) (t y : S.FSˣ)
    (Z : ℝ) (hZ : 0 < Z) (r : ReflectionRow S)
    (hdiag : S.diag (r.m : F) =
      S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) * ((t * y : S.FSˣ) : S.FS)) :
    S.absS (t : S.FS) = 1 →
      idealNorm r.ideal.1 = Real.rpow Z M0 * S.absS (y : S.FS) := by
  intro htnorm
  have hnorm : S.absS (S.diag (r.m : F)) = idealNorm r.ideal.1 := by
    simpa [idealNorm] using
      S.absS_diag_eq_norm_ofFieldData D (r.m : F) r.ideal.1 r.ideal.2 r.generates
  calc
    idealNorm r.ideal.1 = S.absS (S.diag (r.m : F)) := hnorm.symm
    _ = S.absS (S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) *
        ((t * y : S.FSˣ) : S.FS)) := by rw [hdiag]
    _ = S.absS (S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0)) *
        S.absS ((t * y : S.FSˣ) : S.FS) := reflectionNodeAux_rf_absS_mul S _ _
    _ = S.absS (S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0)) *
        (S.absS (t : S.FS) * S.absS (y : S.FS)) := by
      rw [show ((t * y : S.FSˣ) : S.FS) = (t : S.FS) * (y : S.FS) by rfl,
        reflectionNodeAux_rf_absS_mul]
    _ = Real.rpow Z M0 * S.absS (y : S.FS) := by
      have hEll : S.absS (S.ell D (Real.rpow Z M0)
          (Real.rpow_pos_of_pos hZ M0)) = Real.rpow Z M0 :=
        reflectionNodeAux_rf_absS_ell D S (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0)
      rw [hEll, htnorm]
      ring

theorem reflectionNodeAux_rf_rowEpsilon_movingShape
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd)
    (K T : Set S.FSˣ) (hTnorm : ∀ t ∈ T, S.absS (t : S.FS) = 1)
    (t : S.FSˣ) (ht : t ∈ T) (Z : ℝ) (hZ : 0 < Z)
    (r : ReflectionRow S)
    (hbox : InReflectionBox D S K t Z hZ r) :
    ∃ y ∈ K, ∃ b ∈ reflectionNodeAux_rf_balancedUnitSet D S H Bd bc,
      S.diagU (rowEpsilon S bc r) = reflectionNodeAux_rf_movingUnitShape D S y t b := by
  rcases hbox with ⟨y, hy, hdiag⟩
  let ε := rowEpsilon S bc r
  let g := bc.gen r.ideal
  let q := idealNorm r.ideal.1
  have hqpos : 0 < q := by
    dsimp [q, idealNorm]
    have hn : 0 < Ideal.absNorm r.ideal.1 :=
      Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨r.ideal.1, mem_nonZeroDivisors_iff_ne_zero.mpr
          (by simpa [Ideal.zero_eq_bot] using r.ideal.2.1)⟩
    exact_mod_cast hn
  have hypos : 0 < S.absS (y : S.FS) := reflectionNodeAux_rf_absS_units_pos S y
  have hnorm := reflectionNodeAux_rf_row_norm_of_box D S t y Z hZ r hdiag (hTnorm t ht)
  have hr : q = Real.rpow Z M0 * S.absS (y : S.FS) := by simpa [q] using hnorm
  let b : S.FSˣ := S.diagU g * reflectionNodeAux_rf_ellUnit D S q⁻¹ (inv_pos.mpr hqpos)
  have hb : b ∈ reflectionNodeAux_rf_balancedUnitSet D S H Bd bc := by
    change (b : S.FS) ∈ bc.Kbal
    change S.diag (g : F) *
      S.ell D (idealNorm r.ideal.1)⁻¹ (inv_pos.mpr (show 0 < idealNorm r.ideal.1 from hqpos)) ∈
        bc.Kbal
    exact bc.gen_balanced r.ideal
  have hgen : rowElement S r = ε * g := by
    change rowElement S r = rowEpsilon S bc r * bc.gen r.ideal
    exact Classical.choose_spec (exists_rowUnit S bc r)
  have hrowD : S.diagU (rowElement S r) =
      reflectionNodeAux_rf_ellUnit D S (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) * t * y := by
    apply Units.ext
    calc
      S.diag (r.m : F) =
          S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) *
            ((t * y : S.FSˣ) : S.FS) := hdiag
      _ = _ := by simp [reflectionNodeAux_rf_ellUnit, mul_assoc]
  have hεD : S.diagU ε = S.diagU (rowElement S r) * (S.diagU g)⁻¹ := by
    calc
      S.diagU ε = (S.diagU ε * S.diagU g) * (S.diagU g)⁻¹ := by group
      _ = S.diagU (rowElement S r) * (S.diagU g)⁻¹ := by
        rw [← map_mul, hgen]
  have hbInv : b⁻¹ = reflectionNodeAux_rf_ellUnit D S q (by positivity) * (S.diagU g)⁻¹ := by
    dsimp [b]
    rw [mul_inv_rev, reflectionNodeAux_rf_ellUnit_inv]
    simp
  have hratioq : (S.absS (y : S.FS))⁻¹ * q = Real.rpow Z M0 := by
    rw [hr]
    field_simp [hypos.ne']
  have hEllMul :
      reflectionNodeAux_rf_scaleUnit D S y * reflectionNodeAux_rf_ellUnit D S q (by positivity) =
        reflectionNodeAux_rf_ellUnit D S (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) := by
    have hm := reflectionNodeAux_rf_ellUnit_mul D S (S.absS (y : S.FS))⁻¹ q
      (inv_pos.mpr hypos) hqpos
    have hs : reflectionNodeAux_rf_scaleUnit D S y =
        reflectionNodeAux_rf_ellUnit D S (S.absS (y : S.FS))⁻¹ (inv_pos.mpr hypos) := rfl
    calc
      reflectionNodeAux_rf_scaleUnit D S y * reflectionNodeAux_rf_ellUnit D S q (by positivity) =
          reflectionNodeAux_rf_ellUnit D S (S.absS (y : S.FS))⁻¹ (inv_pos.mpr hypos) *
            reflectionNodeAux_rf_ellUnit D S q hqpos := by rw [hs]
      _ = reflectionNodeAux_rf_ellUnit D S ((S.absS (y : S.FS))⁻¹ * q)
            (mul_pos (inv_pos.mpr hypos) hqpos) := hm
      _ = reflectionNodeAux_rf_ellUnit D S (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) := by
        congr 1
  have hshape : reflectionNodeAux_rf_movingUnitShape D S y t b = S.diagU ε := by
    calc
      reflectionNodeAux_rf_movingUnitShape D S y t b =
          reflectionNodeAux_rf_ellUnit D S (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0) * t * y *
            (S.diagU g)⁻¹ := by
        dsimp [reflectionNodeAux_rf_movingUnitShape]
        rw [hbInv]
        calc
          reflectionNodeAux_rf_scaleUnit D S y * t * y *
                (reflectionNodeAux_rf_ellUnit D S q (by positivity) * (S.diagU g)⁻¹) =
              (reflectionNodeAux_rf_scaleUnit D S y * reflectionNodeAux_rf_ellUnit D S q (by positivity)) * t * y *
                (S.diagU g)⁻¹ := by ac_rfl
          _ = _ := by rw [hEllMul]; rfl
      _ = S.diagU (rowElement S r) * (S.diagU g)⁻¹ := by rw [hrowD]
      _ = S.diagU ε := hεD.symm
  exact ⟨y, hy, b, hb, hshape.symm⟩



end ArtinPrimitiveRoots.A2
