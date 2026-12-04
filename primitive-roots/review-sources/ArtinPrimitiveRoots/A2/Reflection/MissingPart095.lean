import ArtinPrimitiveRoots.A2.Reflection.MissingPart066
import ArtinPrimitiveRoots.A2.Reflection.MissingPart094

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

section ReflectionAssemblyResults
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

lemma reflectionAux_rf_diagR_closed (D : FieldData F) : IsClosed (S.diagR : Set S.FS) := by
  let f : S.R →+ S.FS := {
    toFun := fun x => S.diag (x : F)
    map_zero' := by simp [SData.diag]
    map_add' := by intro x y; simp [SData.diag]
  }
  have hRange : (f.range : Set S.FS) = S.diagR := by
    rfl
  have hdisc := (SData.diagR_discrete_cocompact S D).1
  have hdisc' : IsDiscrete (f.range : Set S.FS) := by
    simpa [hRange] using hdisc
  rw [← hRange]
  exact f.range.isClosed_of_isDiscrete hdisc'

lemma reflectionAux_rf_reflectionRowFiber_finite (K : Set S.FSˣ) (hK : IsCompact K)
    (t : S.FSˣ) (Z : ℝ) (hZ : 0 < Z) (I : S.ExtIdeal) :
    (reflectionRowFiber D S K t Z hZ I).Finite := by
  classical
  let scale := S.ell D (Real.rpow Z M0) (Real.rpow_pos_of_pos hZ M0)
  let B : Set S.FS := (fun y : S.FSˣ => scale * ((t * y : S.FSˣ) : S.FS)) '' K
  have hmap : Continuous (fun y : S.FSˣ => scale * ((t * y : S.FSˣ) : S.FS)) := by fun_prop
  have hB : IsCompact B := hK.image hmap
  have hclosed : IsClosed (S.diagR : Set S.FS) := reflectionAux_rf_diagR_closed (D := D) (S := S)
  have hdisc : IsDiscrete (B ∩ S.diagR : Set S.FS) :=
    (SData.diagR_discrete_cocompact S D).1 |>.mono (fun _ hx => hx.2)
  have htarget : (B ∩ S.diagR : Set S.FS).Finite :=
    (hB.inter_right hclosed).finite hdisc
  let e : ReflectionRow S → S.FS := fun r => S.diag (r.m : F)
  have hmaps : Set.MapsTo e (reflectionRowFiber D S K t Z hZ I) (B ∩ S.diagR) := by
    intro r hr
    rcases hr.1 with ⟨y, hy, hbox⟩
    constructor
    · refine ⟨y, hy, ?_⟩
      simpa [e, B, scale] using hbox.symm
    · exact ⟨r.m, rfl⟩
  have hinj : Set.InjOn e (reflectionRowFiber D S K t Z hZ I) := by
    intro r hr s hs hrs
    apply reflection_row_element_injective (S := S)
    exact S.diag.injective hrs
  exact htarget.of_injOn hmaps hinj

lemma reflectionAux_rf_reflection_mass_finite_sum (retained : Bool) (υ : UnitSix S)
    (P D0 Z δ : ℝ) (hP : 1 ≤ P) (hD0 : 1 ≤ D0) (hZ : 2 ≤ Z) :
    reflectionMass R retained υ P D0 Z δ =
      ∑ hd ∈ ((bridgeNormFinset S (2 * P)).filter (fun h => IsPowerful h.1)).product
          (bridgeNormFinset S (2 * D0)),
        if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
            D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
          ‖splitReflection R retained υ hd.1 hd.2 Z (reflectionColumnCutoff P D0 Z δ)‖ ^ 2
        else 0 := by
  classical
  let Hset : Finset S.ExtIdeal :=
    (bridgeNormFinset S (2 * P)).filter (fun h => IsPowerful h.1)
  let Dset : Finset S.ExtIdeal := bridgeNormFinset S (2 * D0)
  let Kset : Finset (S.ExtIdeal × S.ExtIdeal) := Hset.product Dset
  have hFinP := a2_bridge_COUNT_finite S (2 * P) (by positivity)
  have hFinD := a2_bridge_COUNT_finite S (2 * D0) (by positivity)
  have hmemH (h : S.ExtIdeal) (hh : IsPowerful h.1) (hhi : qI h.1 < 2 * P) :
      h ∈ Hset := by
    apply Finset.mem_filter.mpr
    constructor
    · exact (hFinP.2 h).mpr (by simpa [qI, idealNorm] using hhi.le)
    · exact hh
  have hmemD (d : S.ExtIdeal) (hhi : qI d.1 < 2 * D0) : d ∈ Dset :=
    (hFinD.2 d).mpr (by simpa [qI, idealNorm] using hhi.le)
  have hzero (hd : S.ExtIdeal × S.ExtIdeal) (hnot : hd ∉ Kset) :
      (if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
          D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
        ‖splitReflection R retained υ hd.1 hd.2 Z (reflectionColumnCutoff P D0 Z δ)‖ ^ 2
      else 0) = 0 := by
    by_cases hc : IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
        D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0
    · rcases hc with ⟨hh, _, hhi, _, dhi⟩
      have hm : hd.1 ∈ Hset := hmemH hd.1 hh hhi
      have hdmem : hd.2 ∈ Dset := hmemD hd.2 dhi
      exact (hnot (Finset.mem_product.mpr ⟨hm, hdmem⟩)).elim
    · simp [hc]
  unfold reflectionMass
  change (∑' hd : S.ExtIdeal × S.ExtIdeal,
      if IsPowerful hd.1.1 ∧ P ≤ qI hd.1.1 ∧ qI hd.1.1 < 2 * P ∧
          D0 ≤ qI hd.2.1 ∧ qI hd.2.1 < 2 * D0 then
        ‖splitReflection R retained υ hd.1 hd.2 Z (reflectionColumnCutoff P D0 Z δ)‖ ^ 2
      else 0) = _
  exact tsum_eq_sum hzero

lemma reflectionAux_rf_reflection_row_split (r : ReflectionRow S) (Z R0 : ℝ) (hZ : 0 < Z) :
    Bm D S A ϑ (cgen R) (r.m : F) Z =
      splitReflection R true (rowClass R r) r.h r.d Z R0 +
        splitReflection R false (rowClass R r) r.h r.d Z R0 := by
  classical
  have hpair := lem_reflection_quadratic_pairing (R := R) r Z hZ
  let term := fun p : FrozenIndex R r.h × Bd.B × Bd.B × S.SqfExtIdeal =>
    reflectedTerm R (rowClass R r) r.h r.d Z p
  let cut := fun p : FrozenIndex R r.h × Bd.B × Bd.B × S.SqfExtIdeal =>
    qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0
  have hret : Summable (fun p => if cut p then term p else 0) :=
    hpair.1.of_norm_bounded (fun p => by
      by_cases hp : cut p <;> simp [hp, term])
  have htail : Summable (fun p => if cut p then 0 else term p) :=
    hpair.1.of_norm_bounded (fun p => by
      by_cases hp : cut p <;> simp [hp, term])
  have hparts :
      (∑' p, if cut p then term p else 0) +
        (∑' p, if cut p then 0 else term p) = ∑' p, term p := by
    rw [← hret.tsum_add htail]
    apply tsum_congr
    intro p
    by_cases hp : cut p <;> simp [hp]
  have hdc : Squarefree r.d.1 ∧ IsCoprime r.d.1 r.h.1 :=
    ⟨r.d_squarefree, r.coprime.symm⟩
  have hsplitRet : splitReflection R true (rowClass R r) r.h r.d Z R0 =
      ∑' p, if cut p then term p else 0 := by
    unfold splitReflection
    rw [if_pos hdc]
    apply tsum_congr
    intro p
    by_cases hp : cut p <;> simp [cut, hp, term]
  have hsplitTail : splitReflection R false (rowClass R r) r.h r.d Z R0 =
      ∑' p, if cut p then 0 else term p := by
    unfold splitReflection
    rw [if_pos hdc]
    apply tsum_congr
    intro p
    by_cases hp : cut p <;> simp [cut, hp, term]
  calc
    Bm D S A ϑ (cgen R) (r.m : F) Z = ∑' p, term p := by
      simpa [term] using hpair.2
    _ = (∑' p, if cut p then term p else 0) +
          (∑' p, if cut p then 0 else term p) := hparts.symm
    _ = _ := by rw [hsplitRet, hsplitTail]


end ReflectionAssemblyResults

end ArtinPrimitiveRoots.A2
