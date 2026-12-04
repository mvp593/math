import ArtinPrimitiveRoots.A2.Reflection.NodesPart006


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
theorem reflectionNodeAux_rf_diagU_mem_diagR (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (e : S.US) : (S.diagU (e : Fˣ) : S.FS) ∈ S.diagR := by
  have heVal : ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      v.valuation F ((e : Fˣ) : F) = 1 := by
    change ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      v.valuation F ((e : Fˣ) : F) = 1
    exact e.2
  have hR : ((e : Fˣ) : F) ∈ S.R := by
    change ∀ v : ArtinPrimitiveRoots.A1.FinPlace F, v ∉ S.Sf →
      v.valuation F ((e : Fˣ) : F) ≤ 1
    intro v hv
    rw [heVal v hv]
  refine ⟨⟨(e : Fˣ), hR⟩, ?_⟩
  simp [ArtinPrimitiveRoots.A1.SData.diagR, ArtinPrimitiveRoots.A1.SData.diagU]

def reflectionNodeAux_rf_diagRAddSubgroup (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    AddSubgroup S.FS where
  carrier := S.diagR
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp [ArtinPrimitiveRoots.A1.SData.diagR, ArtinPrimitiveRoots.A1.SData.diag]
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    simp [ArtinPrimitiveRoots.A1.SData.diagR, ArtinPrimitiveRoots.A1.SData.diag]
  neg_mem' := by
    rintro x ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    simp [ArtinPrimitiveRoots.A1.SData.diagR, ArtinPrimitiveRoots.A1.SData.diag]

theorem reflectionNodeAux_rf_diagR_closed (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) : IsClosed (S.diagR : Set S.FS) := by
  let L := reflectionNodeAux_rf_diagRAddSubgroup S
  have hdisc : IsDiscrete (L : Set S.FS) := by
    change IsDiscrete (S.diagR : Set S.FS)
    exact (S.diagR_discrete_cocompact D).1
  haveI : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hdisc
  change IsClosed (L : Set S.FS)
  exact L.isClosed_of_discreteTopology

theorem reflectionNodeAux_rf_diagU_injective (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    Function.Injective S.diagU := by
  intro a b hab
  apply Units.ext
  have hval : S.diag (a : F) = S.diag (b : F) := by
    simpa [ArtinPrimitiveRoots.A1.SData.diagU] using congrArg Units.val hab
  let w : InfinitePlace F := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
  have hw : w.embedding (a : F) = w.embedding (b : F) := by
    have h := congrArg (fun z : S.FS => z.2 w) hval
    simpa [ArtinPrimitiveRoots.A1.SData.diag] using h
  exact w.embedding.injective hw

theorem reflectionNodeAux_rf_diagUS_compact_finite
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (K' : Set S.FSˣ) (hK' : IsCompact K') :
    {e : S.US | S.diagU (e : Fˣ) ∈ K'}.Finite := by
  let Kval : Set S.FS := (fun u : S.FSˣ => (u : S.FS)) '' K'
  let L : Set S.FS := Kval ∩ S.diagR
  have hKval : IsCompact Kval := hK'.image Units.continuous_val
  have hLcompact : IsCompact L := hKval.inter_right (reflectionNodeAux_rf_diagR_closed D S)
  have hLdiscrete : IsDiscrete L :=
    (S.diagR_discrete_cocompact D).1.mono Set.inter_subset_right
  have hLfinite : L.Finite := hLcompact.finite hLdiscrete
  let valFS : S.FSˣ → S.FS := fun u => (u : S.FS)
  let V : Set S.FSˣ := {u | valFS u ∈ L}
  have hV : V.Finite := by
    apply hLfinite.preimage
    intro a ha b hb hab
    exact Units.val_injective hab
  let f : S.US → S.FSˣ := fun e => S.diagU (e : Fˣ)
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (reflectionNodeAux_rf_diagU_injective S hab)
  have hpre : (f ⁻¹' V).Finite := by
    apply hV.preimage
    intro a ha b hb hab
    exact hf hab
  apply hpre.subset
  intro e he
  change f e ∈ V
  change valFS (f e) ∈ L
  constructor
  · change valFS (f e) ∈ Kval
    exact ⟨f e, he, rfl⟩
  · exact reflectionNodeAux_rf_diagU_mem_diagR S e

theorem reflectionNodeAux_rf_rows_eq_of_same_epsilon
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd)
    (K : Set S.FSˣ) (t : S.FSˣ) (Z : ℝ) (hZ : 0 < Z)
    (I : ArtinPrimitiveRoots.A1.SData.ExtIdeal S)
    (r s : ReflectionRow S)
    (hr : InReflectionBox D S K t Z hZ r ∧ r.ideal = I)
    (hs : InReflectionBox D S K t Z hZ s ∧ s.ideal = I)
    (hε : rowEpsilon S bc r = rowEpsilon S bc s) : r = s := by
  have hIdealVal : r.ideal.1 = s.ideal.1 := by
    have hi : r.ideal = s.ideal := hr.2.trans hs.2.symm
    exact congrArg Subtype.val hi
  have hIdeal : r.ideal = s.ideal := Subtype.ext hIdealVal
  have hSplit := reflectionNodeAux_rf_powerful_split_unique r.ideal.1 r.h.1 r.d.1 s.h.1 s.d.1
    r.factorization (hIdealVal.trans s.factorization)
    r.h.2.1 r.d.2.1 s.h.2.1 s.d.2.1
    r.h_powerful s.h_powerful r.d_squarefree s.d_squarefree r.coprime s.coprime
  have hrUnit : rowElement S r = rowEpsilon S bc r * bc.gen r.ideal :=
    Classical.choose_spec (exists_rowUnit S bc r)
  have hsUnit : rowElement S s = rowEpsilon S bc s * bc.gen s.ideal :=
    Classical.choose_spec (exists_rowUnit S bc s)
  have hgen : bc.gen r.ideal = bc.gen s.ideal := congrArg bc.gen hIdeal
  have hrow : rowElement S r = rowElement S s := by
    calc
      rowElement S r = rowEpsilon S bc r * bc.gen r.ideal := hrUnit
      _ = rowEpsilon S bc s * bc.gen s.ideal := by rw [hε, hgen]
      _ = rowElement S s := hsUnit.symm
  have hm : r.m = s.m := by
    have hv := congrArg Units.val hrow
    simpa [rowElement] using hv
  cases r with
  | mk rm rI rh rd rgen rfac rhp rds rc =>
    cases s with
    | mk sm sI sh sd sgen sfac shp sds sc =>
      simp_all [hm, hIdeal, hSplit.1, hSplit.2]
      exact ⟨Subtype.ext hSplit.1, Subtype.ext hSplit.2⟩

/-- **rf:element-to-ideal** (04-reflection.tex:19-35, 1028-1029, 1225-1227).  On every fixed
compact annulus (also after a norm-one translate from the fixed compact `T`), ideal norms are
comparable to `Z^M₀`, row fibers have bounded cardinality, and the moving unit stays in a compact
norm-one set. -/
theorem rf_element_to_ideal
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (H : ArtinPrimitiveRoots.A1.HilbertData F)
    (Bd : ArtinPrimitiveRoots.A1.BData S H)
    (bc : BalancedChoices D S H Bd)
    (K T : Set S.FSˣ) (hK : IsCompact K) (hT : IsCompact T)
    (hTnorm : ∀ t ∈ T, S.absS (t : S.FS) = 1) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧
      ∃ K' : Set S.FSˣ, IsCompact K' ∧ (∀ y ∈ K', S.absS (y : S.FS) = 1) ∧
        ∀ (Z : ℝ), (hZ : 2 ≤ Z) → ∀ t, t ∈ T → ∀ r : ReflectionRow S,
          InReflectionBox D S K t Z (by linarith) r →
            c₁ * Real.rpow Z M0 ≤ idealNorm r.ideal.1 ∧
          idealNorm r.ideal.1 ≤ c₂ * Real.rpow Z M0 ∧
            S.diagU (rowEpsilon S bc r) ∈ K' ∧
            Set.ncard (reflectionRowFiber D S K t Z (by linarith) r.ideal) ≤ ⌊C⌋₊ := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hKbounds⟩ := reflectionNodeAux_rf_absS_compact_bounds S K hK
  obtain ⟨K', hK', hK'norm, hK'mem, hK'shape⟩ :=
    reflectionNodeAux_rf_movingUnit_compact D S H Bd bc K T hK hT hTnorm
  let E : Set S.US := {e | S.diagU (e : Fˣ) ∈ K'}
  have hEfinite : E.Finite := reflectionNodeAux_rf_diagUS_compact_finite D S K' hK'
  let C : ℝ := (E.ncard : ℝ) + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hFloor : E.ncard ≤ ⌊C⌋₊ := by
    apply (Nat.le_floor_iff (by linarith [hCpos])).2
    dsimp [C]
    linarith
  refine ⟨c₁, c₂, C, hc₁, hc₁₂, hCpos, K', hK', hK'norm, ?_⟩
  intro Z hZ t ht r hbox
  rcases hbox with ⟨y, hy, hdiag⟩
  have htnorm := hTnorm t ht
  have hnorm := reflectionNodeAux_rf_row_norm_of_box D S t y Z (by linarith) r hdiag htnorm
  have hzpos : 0 < Real.rpow Z M0 := Real.rpow_pos_of_pos (by linarith) M0
  have hbounds := hKbounds y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    calc
      c₁ * Real.rpow Z M0 ≤ S.absS (y : S.FS) * Real.rpow Z M0 :=
        mul_le_mul_of_nonneg_right hbounds.1 (le_of_lt hzpos)
      _ = Real.rpow Z M0 * S.absS (y : S.FS) := by ring
  · rw [hnorm]
    calc
      Real.rpow Z M0 * S.absS (y : S.FS) ≤ Real.rpow Z M0 * c₂ :=
        mul_le_mul_of_nonneg_left hbounds.2 hzpos.le
      _ = c₂ * Real.rpow Z M0 := by ring
  · obtain ⟨y', hy', b, hb, hshape⟩ :=
      reflectionNodeAux_rf_rowEpsilon_movingShape D S H Bd bc K T hTnorm t ht Z (by linarith) r
        ⟨y, hy, hdiag⟩
    exact hshape.symm ▸ hK'shape y' hy' t ht b hb
  · let fiber : Set (ReflectionRow S) :=
      reflectionRowFiber D S K t Z (by linarith) r.ideal
    have hmap : ∀ s ∈ fiber, rowEpsilon S bc s ∈ E := by
      intro s hs
      change InReflectionBox D S K t Z (by linarith) s ∧ s.ideal = r.ideal at hs
      obtain ⟨hsbox, hsI⟩ := hs
      obtain ⟨y', hy', b, hb, hshape⟩ :=
        reflectionNodeAux_rf_rowEpsilon_movingShape D S H Bd bc K T hTnorm t ht Z (by linarith) s hsbox
      change S.diagU (rowEpsilon S bc s) ∈ K'
      exact hshape.symm ▸ hK'shape y' hy' t ht b hb
    have hinj : Set.InjOn (fun s : ReflectionRow S => rowEpsilon S bc s) fiber := by
      intro s hs s' hs' hε
      change InReflectionBox D S K t Z (by linarith) s ∧ s.ideal = r.ideal at hs
      change InReflectionBox D S K t Z (by linarith) s' ∧ s'.ideal = r.ideal at hs'
      exact reflectionNodeAux_rf_rows_eq_of_same_epsilon D S H Bd bc K t Z (by linarith) r.ideal s s'
        hs hs' hε
    have hcard : fiber.ncard ≤ E.ncard :=
      Set.ncard_le_ncard_of_injOn (fun s : ReflectionRow S => rowEpsilon S bc s)
        hmap hinj hEfinite
    change fiber.ncard ≤ ⌊C⌋₊
    exact hcard.trans hFloor



end ArtinPrimitiveRoots.A2
